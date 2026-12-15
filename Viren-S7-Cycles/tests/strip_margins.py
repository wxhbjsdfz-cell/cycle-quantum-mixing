"""Independent Arb evaluation of scalar inequalities in Paper III, Sections 4, 6–8.

All decimal strings denote exact rationals enclosed by Arb. These comparisons
only check numerical margins. The complex-variable reductions and the uses
of the bounds are proved in the paper. Run with python3 tests/strip_margins.py.
"""

from flint import arb, ctx

ctx.prec = 160
q = arb
pi = arb.pi()


def check(condition, name):
    if not condition:
        raise ArithmeticError(name)


def smoothing():
    x = q(8)
    check(x / x.tanh() - 1 - (x.sinh() / x).log() > q("1.7"), "smoothing loss")
    check(q("1.46") / q("1.25") > q("1.16"), "secant slope")
    check(q("1.25") ** 2 - q("1.46") < q("0.11"), "interpolation margin")


def periodic():
    B = q("1.1465")
    K, D = (B / 3).sin_cos()
    b = q(1) / 125
    x0 = 3 * pi / 16
    ratio = q("0.015")
    check(b / (B - x0) < ratio, "distance to added support")
    check((1 - ratio**2) / (1 + ratio**2) ** 2 > q("0.99"), "inverse squares")
    z2 = q("0.36")
    check(x0**2 + b**2 < z2, "central disk")
    check(b * (1 + 2 * z2) / ((1 - z2) ** 5).sqrt() < q("0.06"), "central curvature")
    check((-2 * b / 3).exp() * 6 > q("5.9"), "top chord")
    check(q("0.7") * b**2 / 8 < q("5.9e-6"), "chord error")
    check(x0**2 / 5 > q("5.9e-6"), "vertical edges")

    # u to s = sin u and w = tan(s/3). Use the double angle
    # expressions with denominator cos(2 Re(s/3)) + cosh(2 Im(s/3)).
    a = q(1) / 64
    x, y = q("1.001"), q("0.016")
    check(a.cosh() < x and a.sinh() < y, "sine narrow")
    X, Y = q("0.348"), q("0.006")
    check(
        (x / 3).tan() < X and (2 * y / 3).sinh() < 2 * (x / 3).cos() ** 2 * Y, "tangent"
    )
    check((x / 3).cos() > q("0.9"), "cos and sinc")
    check(K**2 - D**2 * X**2 > q("0.03"), "positive real part of t squared")
    sq = (K**2 + D**2 * Y**2) ** 2 + (2 * D**2 * X * Y) ** 2
    check(sq < (K**2 + q("0.001")) ** 2, "modulus of t squared")
    vy = ((q(1) / 15).cosh() / D).acosh()
    check(vy.tanh() ** 2 > K**2 + q("0.003"), "axis")
    check((K**2 + q("0.001")) < q("0.995") ** 2 * (K**2 + q("0.003")), "log ratio")
    # In the wider strip, c_s^2 - D^2 = K^2 - sin^2(s/3).
    a, x, y = q(1) / 16, q("1.002"), q("0.063")
    check(a.cosh() < x and a.sinh() < y, "sine wide")
    dx = (x / 3).sin() ** 2
    dy = (y / 3).sinh() ** 2
    check(K**2 - dx * (1 + dy) > q("0.02"), "analytic square root")
    check((1 + dy) * (K**2 + dx + dy) < 1, "Fourier numerator")


def disk():
    K = q("0.9292")
    coef = [
        (2 * i + 1, q(n) / 10000) for i, n in enumerate((277, 716, 194, 223, 19, 76))
    ]
    a = q(1) / 200
    x, y = q("1.001"), q("0.0051")
    check(a.cosh() < x and a.sinh() < y, "disk sine")
    X, Y = q("1.1"), q("0.006")
    T = q("0.62")
    check((X / 2).sin() ** 2 + (Y / 2).sinh() ** 2 < T**2 * (X / 2).cos() ** 2, "tan")
    size = sum(c * T**j for j, c in coef)
    deriv = sum(j * c * T ** (j - 1) for j, c in coef) * (1 + T**2) / 2
    check(size < q("0.037") and deriv < q("0.094"), "contraction")
    check(x + size < X and y + deriv * Y < Y, "invariance")
    check(
        X.sin() * Y.cosh() < q("0.892") and Y.sinh() < q("0.0061"), "inverse sine image"
    )
    check(K**2 - q("0.892") ** 2 > q("0.06"), "square root")
    check(1 + sum(j * c for j, c in coef) / 2 < q("1.3"), "inverse derivative")
    check((1 / (120 * q("1.3"))) ** 2 - q("0.0061") ** 2 > q("3e-6"), "Green logarithm")

    # Positive real part in the strips. For t=u+iv use
    # Re cosh^2 t >= cosh^2 u cos(2v), |cosh t| >= cosh u cos v.
    check((q(1) / 8).cos() - K**2 > q("0.12"), "first strip")
    check(q("0.5").cos() * q("2.55").cosh() ** 2 > K**2, "tail strip")
    for u, v, S, Y, bound in [
        (q(0), q(1) / 16, q("1.003"), q("0.063"), 10),
        (q("2.55"), q(1) / 4, q("0.2"), q("0.05"), 20),
    ]:
        check(
            1 / (u.cosh() * v.cos()) < S and v / (u.cosh() * v.cos()) < Y,
            "angle derivative",
        )
        check(
            2 * (1 + S * sum(j * c * (j * Y).cosh() for j, c in coef)) < bound, "panel"
        )
    check(
        2 / pi * 13 * q("1.6") * 2 / (1 - 4 * K**2 * (-q(84)).exp()).sqrt() < 80, "tail"
    )


if __name__ == "__main__":
    smoothing()
    periodic()
    disk()
    print(
        "Scalar margins for smoothing, the periodic witness and the disk map verified."
    )
