"""An exact rank calculation for the 23-site example in Paper V.

A zero determinant in this test rules out a basis formed entirely from
the velocities at the unperturbed *quadratic* phases. It does not rule
out regular readout laws or other flat phases.
"""

from flint import fmpz_mat, fmpz_poly


def determinant(A, size, modulus):
    """Leibniz expansion by column subsets in Z[X]/(modulus)."""
    one = fmpz_poly([1])
    zero = fmpz_poly([])
    values = {0: one}
    for i in range(size):
        new = {}
        for mask, value in values.items():
            for j, entry in enumerate(A[i][:size]):
                if (mask >> j) & 1 or not entry:
                    continue
                # New inversions are exactly the earlier columns larger than j.
                sign = (-1) ** ((mask >> (j + 1)).bit_count())
                key = mask | (1 << j)
                new[key] = (new.get(key, zero) + sign * entry * value) % modulus
        values = new
    return values.get((1 << size) - 1, zero)


def check():
    n = 23
    keys = {1, 3, 4, -1 % n, -3 % n, -4 % n}
    h = n // 2
    B = [
        [int((2 * r * a) % n in keys) for a in range(1, h + 1)] for r in range(1, h + 1)
    ]
    X = fmpz_poly([0, 1])
    Phi = fmpz_poly([1] * n)
    A = [
        [
            B[r - 1][a - 1] * (X ** (a * r * r % n) - X ** ((-a * r * r) % n))
            for a in range(1, h + 1)
        ]
        for r in range(1, h + 1)
    ]
    d = fmpz_mat(B).det()
    sub = determinant(A, 10, Phi)
    if d != -69 or determinant(A, 11, Phi) != 0 or sub[0] != -12:
        raise ArithmeticError("23-site rank test")
    print(
        "Order 23, jumps 1, 3, 4. Mask determinant",
        d,
        "and velocity rank 10. Leading 10-minor residue constant",
        sub[0],
    )


if __name__ == "__main__":
    check()
