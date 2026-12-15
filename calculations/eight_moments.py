"""Compare two three-site motors using exact rational arithmetic.

Run python calculations/eight_moments.py from the repository root. No dependencies.
Section 4 describes the bare motor and Section 14 constructs the second clock.
"""

from fractions import Fraction as F
from math import factorial, isqrt

from certify import exact_clock


def multiply(left, right, degree):
    """Multiply coefficient lists, retaining powers 0 through degree."""
    out = [F(0)] * (degree + 1)
    for i, a in enumerate(left[:degree + 1]):
        for j, b in enumerate(right[:degree + 1 - i]):
            out[i + j] += a * b
    return out


def moments(odds, numerator, denominator, degree=9):
    """Solve D y² − (1+r) U y + r D = 0 at y(0)=1, then cube y.

    U/D is the normalized reciprocal waiting transform H(-t) and r is
    the forward/reverse rate ratio. Each turn consists of three passages.
    """
    assert odds > 1 and numerator[0] == denominator[0] == 1
    den = list(denominator) + [F(0)] * degree
    y = [F(1)]
    for k in range(1, degree + 1):
        # Before y[k] is appended, its missing contribution is (1-r) y[k].
        square = multiply(y, y, k)
        residual = (multiply(den, square, k)[k]
                    - (1 + odds) * multiply(numerator, y, k)[k] + odds * den[k])
        y.append(residual / (odds - 1))
    turn = multiply(multiply(y, y, degree), y, degree)
    return [factorial(k) * c for k, c in enumerate(turn)]


def at_four(odds, numerator, denominator):
    """Verify the double root at t=4. See Eight.lean for positivity below 4."""
    u, d = (sum(c * 4**k for k, c in enumerate(poly))
            for poly in (numerator, denominator))
    root = isqrt(odds)
    assert d > 0 and root**2 == odds and (1 + odds) * u == 2 * root * d
    return root**3


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions to run the checks.")
    bare = (9, [F(1), -F(1, 10)], [F(1)])
    delayed = (81, *exact_clock(4))
    a, b = moments(*bare), moments(*delayed)
    assert a[0] == b[0] == 1 and a[1] == F(3, 8) and a[2] - a[1]**2 == F(15, 256)
    assert a[:9] == b[:9] and a[9] != b[9]
    assert delayed[0] == bare[0]**2
    edge = at_four(*bare), at_four(*delayed)
    assert edge == (27, 729)

    print("Raw moment                 Bare ring            Four leaves per site")
    for k in range(1, 10):
        print(f"{k:>4} {str(a[k]):>32} {str(b[k]):>32}")
    print("First difference at order 9. Delayed minus bare =", b[9] - a[9])
    print(f"Critical values M(4) = {edge[0]} and {edge[1]}.")
    print("Entropy per net turn in units of k_B = 6 log(3) and 12 log(3).")


if __name__ == "__main__":
    main()
