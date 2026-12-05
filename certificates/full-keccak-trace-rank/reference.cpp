#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstdio>

using Lane = std::uint64_t;
using State = std::array<Lane, 25>;

static int lane(int x, int y) { return x + 5 * y; }

static std::array<Lane, 24> round_constants() {
    std::array<Lane, 24> constants{};
    unsigned int lfsr = 1;
    for (Lane &rc : constants) {
        for (unsigned int j = 0; j != 7; ++j) {
            if (lfsr & 1) rc ^= UINT64_C(1) << ((1u << j) - 1);
            lfsr = ((lfsr << 1) ^ ((lfsr & 0x80) ? 0x71 : 0)) & 0xff;
        }
    }
    return constants;
}

static State step(State src, Lane constant) {
    std::array<Lane, 5> parity{};
    for (int y = 0; y != 5; ++y)
        for (int x = 0; x != 5; ++x) parity[x] ^= src[lane(x, y)];
    for (int x = 0; x != 5; ++x) {
        Lane delta = parity[(x + 4) % 5] ^ std::rotl(parity[(x + 1) % 5], 1);
        for (int y = 0; y != 5; ++y) src[lane(x, y)] ^= delta;
    }

    // Traverse the nonzero lanes in pi order, deriving each rho shift.
    State b{};
    b[0] = src[0];
    int x = 1, y = 0;
    for (int t = 1; t <= 24; ++t) {
        const int nx = y, ny = (2 * x + 3 * y) % 5;
        b[lane(nx, ny)] = std::rotl(src[lane(x, y)], t * (t + 1) / 2 % 64);
        x = nx;
        y = ny;
    }

    State result{};
    for (int y = 0; y != 5; ++y)
        for (int x = 0; x != 5; ++x)
            result[lane(x, y)] = b[lane(x, y)] ^ (b[lane((x + 2) % 5, y)] & ~b[lane((x + 1) % 5, y)]);
    result[0] ^= constant;
    return result;
}

// Random access in the specified deterministic sample stream.
static Lane sample(Lane i) {
    Lane word = UINT64_C(0x683264594bc30885) + (i + 1) * UINT64_C(0x9e3779b97f4a7c15);
    word = (word ^ (word >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    word = (word ^ (word >> 27)) * UINT64_C(0x94d049bb133111eb);
    return word ^ (word >> 31);
}

int main() {
    const auto rc = round_constants();
    std::array<State, 25> centered{};
    for (std::size_t r = 0; r != rc.size(); ++r)
        centered[r + 1] = step(centered[r], rc[r]);
    if (centered.back().at(0) != UINT64_C(0xf1258f7940e1dde7) ||
        centered.back().at(24) != UINT64_C(0xeaf1ff7b5ceca249)) return 1;

    for (Lane sample_row = 0; sample_row != 40064; ++sample_row) {
        State state{};
        for (std::size_t j = 0; j != state.size(); ++j)
            state[j] = sample(sample_row * state.size() + j);

        std::array<unsigned char, 5000> bytes{};
        std::size_t next = 0;
        for (std::size_t boundary = 0; boundary != centered.size(); ++boundary) {
            for (std::size_t j = 0; j != state.size(); ++j) {
                const Lane word = state[j] ^ centered[boundary][j];
                for (int shift = 0; shift != 64; shift += 8)
                    bytes[next++] = static_cast<unsigned char>(word >> shift);
            }
            if (boundary != rc.size()) state = step(state, rc[boundary]);
        }
        if (std::fwrite(bytes.data(), 1, bytes.size(), stdout) != bytes.size()) return 2;
    }
    return 0;
}
