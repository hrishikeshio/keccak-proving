#include <m4ri/m4ri.h>
#include <stdint.h>
#include <stdio.h>
#include <inttypes.h>

enum { rows = 40064, columns = 40000, words_per_row = columns / 64 };

int main(void) {
    if (sizeof(word) != sizeof(uint64_t) || m4ri_radix != 64) {
        fputs("Unexpected library word size\n", stderr);
        return 2;
    }
    mzd_t *matrix = mzd_init(rows, columns);
    if (matrix == NULL) return 2;
    for (rci_t i = 0; i < rows; ++i) {
        word *target = mzd_row(matrix, i);
        for (int j = 0; j < words_per_row; ++j) {
            unsigned char bytes[8];
            if (fread(bytes, 1, sizeof(bytes), stdin) != sizeof(bytes)) {
                fprintf(stderr, "Truncated matrix, row %d word %d\n", (int)i, j);
                mzd_free(matrix);
                return 2;
            }
            uint64_t decoded = 0;
            for (int k = 0; k < 8; ++k) decoded |= (uint64_t)bytes[k] << (8 * k);
            target[j] = decoded;
        }
    }
    if (fgetc(stdin) != EOF || ferror(stdin)) {
        fputs("Matrix has unexpected trailing bytes or a read error\n", stderr);
        mzd_free(matrix);
        return 2;
    }

    const rci_t rank = mzd_echelonize_pluq(matrix, 0);
    printf("mzd_echelonize_pluq rows=%d columns=%d rank=%d\n", rows, columns, (int)rank);
    mzd_free(matrix);
    return rank == columns ? 0 : 1;
}
