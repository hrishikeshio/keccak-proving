# Independent replay of the full Keccak trace rank

This is the M4RI reproduction for Hrishikesh Huilgolkar's research note *The full Keccak round trace has exact multiplicative complexity 38,400*. It rebuilds the finite matrix with a separate Keccak implementation and computes exact rank over GF(2) with M4RI PLUQ elimination. [Receipt](receipt.json)

## Witness and conclusion

Each of the 40,064 samples uses 25 consecutive SplitMix64 outputs, starting from pre-increment state `0x683264594bc30885`. The generator computes the input and then the states after iota in each of the 24 rounds. It XORs each boundary with the corresponding boundary for the zero input. In matrix order, rows are samples and columns are successive round boundaries, lanes `x+5y`, then bits within the little-endian lane. Each row is 5,000 bytes.

The 200,320,000-byte matrix has SHA-256 `91ef52b3ea8f8bf656781fea944d2987a9292a66b33d77d33a8dd0ae30bc9651`. M4RI returned **rank 40,000**, equal to its column count. Each centered affine readout of a circuit using `m` binary AND gates lies in the span of the 1,600 input columns and the `m` gate columns. Full rank therefore gives `m ≥ 38,400`. The standard 24 chi layers use 1,600 ANDs each, achieving the bound. This is the interface exposing all 24 complete round states for arbitrary 1,600-bit inputs. The result does not give that bound for a final-state-only or digest interface.

## Replay

Use Linux with a C++20 compiler, a C11 compiler, Bash, GNU coreutils and GNU time, and a 64-bit M4RI installation. The recorded run used conda-forge's Linux x86-64 build `m4ri=20140914=hae5d5c5_1006`. The receipt records the package and shared-library digests.

```sh
conda create -p /path/to/m4ri-prefix -c conda-forge m4ri=20140914=hae5d5c5_1006
export M4RI_PREFIX=/path/to/m4ri-prefix
bash certificates/full-keccak-trace-rank/replay.sh
```

If the pinned M4RI build is already installed, use its prefix and omit package installation. The driver builds in a temporary directory, verifies the generated matrix's length and digest, and calls `mzd_echelonize_pluq` with the full-echelon flag disabled. It removes the generated matrix and executables on exit. The replay uses a 630,000 KiB virtual address-space limit. The recorded rank stage took 6.23 seconds and peaked at 262,632 KiB RSS on one logical CPU.

## Credits

Keccak was designed by Guido Bertoni, Joan Daemen, Michaël Peeters, and Gilles Van Assche. This independent generator follows NIST FIPS 202 and derives its rho rotations from the pi cycle and its iota constants from the LFSR. The research note's separate boundary checks used pinned XKCP intermediate-state vectors. [FIPS 202](https://csrc.nist.gov/pubs/fips/202/final) · [XKCP vector provenance](https://github.com/XKCP/XKCP/blob/d789b57c26dd7d5f628f7527c2bd006bc33b6a93/tests/TestVectors/KeccakF-1600-IntermediateValues.txt)

The rank driver uses the M4RI library by Martin Albrecht, Gregory Bard, and its contributors. The standard circuit count is also documented in the upstream baseline circuit by @MuncleUscles. The independent matrix generator and reproducibility package are contributed by Hrishikesh Huilgolkar. [M4RI project](https://github.com/malb/m4ri) · [Upstream baseline circuit, PR #10](https://github.com/MuncleUscles/keccak-proving/pull/10)
