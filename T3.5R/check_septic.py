#!/usr/bin/env python3
"""Check the septic drift calculation in Section 7.1 with rational arithmetic.

Run with Python 3.8 or later. All identities are in the polynomial ring
Q[p,q,x,y,eta]. In the averaged equation x stands for the squared peak z.
All subsequent occurrences of x refer to the displacement.
"""

from fractions import Fraction as F
from math import comb


def require(condition, message):
    if not condition:
        raise ValueError(message)


# A monomial key gives the exponents of p, q, x, y, eta in that order.
ZERO = (0, 0, 0, 0, 0)
P, Q, X, Y, ETA = range(5)


def replace(key, index, value):
    return key[:index] + (value,) + key[index + 1:]


class Poly:
    def __init__(self, terms):
        self.terms = {k: F(v) for k, v in terms.items() if v}

    @staticmethod
    def make(value):
        return value if isinstance(value, Poly) else Poly({ZERO: value})

    def __add__(self, other):
        out = self.terms.copy()
        for k, v in Poly.make(other).terms.items():
            out[k] = out.get(k, 0) + v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        out = {}
        for i, u in self.terms.items():
            for j, v in Poly.make(other).terms.items():
                k = tuple(a + b for a, b in zip(i, j))
                out[k] = out.get(k, 0) + u * v
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        require(n >= 0, "negative exponent")
        out = Poly.make(1)
        for _ in range(n):
            out = out * self
        return out

    def diff(self, i=X):
        return Poly({replace(k, i, k[i] - 1): k[i] * v
                     for k, v in self.terms.items() if k[i]})

    def integral_x(self):
        return Poly({replace(k, X, k[X] + 1): v / (k[X] + 1)
                     for k, v in self.terms.items()})

    def apply_x(self, weight):
        out = {}
        for k, v in self.terms.items():
            j = replace(k, X, 0)
            out[j] = out.get(j, 0) + weight(k[X]) * v
        return Poly(out)

    def at_one(self):
        return self.apply_x(lambda _: 1)

    def coeff(self, i, n):
        return Poly({replace(k, i, 0): v
                     for k, v in self.terms.items() if k[i] == n})


def equal(lhs, rhs, name):
    delta = (Poly.make(lhs) - Poly.make(rhs)).terms
    require(not delta, name + " failed with residual " + repr(delta))


p, q, x, y, eta = [Poly({replace(ZERO, i, 1): 1}) for i in range(5)]


def weight(n):
    """Normalized arcsine moment of x**n on [-1,1]."""
    if n % 2:
        return F(0)
    return F(comb(n, n // 2), 2**n)


def mean(h):
    return h.apply_x(weight)


def operator(h):
    return (1 - x**2) * h.diff() - x * h


def solve_odd(rhs):
    """Solve Lh = rhs by removing the highest even power of x first."""
    require(all(k[X] % 2 == 0 for k in rhs.terms), "expected even input")
    out = Poly.make(0)
    rest = rhs
    for n in range(max((k[X] for k in rhs.terms), default=0), 0, -2):
        term = F(-1, n) * rest.coeff(X, n) * x**(n - 1)
        out += term
        rest -= operator(term)
    equal(rest, 0, "constant compatibility condition")
    return out


def row(h, expected, name):
    # Reconstruct the full polynomial to exclude extraneous terms.
    target = sum(c * p**(3 - j) * q**j for j, c in enumerate(expected))
    equal(h, target, name)
    print(name, *(str(h.terms.get((3 - j, j, 0, 0, 0), 0)) for j in range(4)))


def main():
    require(weight(0) == 1, "normalization")
    for j in range(1, 11):
        require(2*j*weight(2*j) == (2*j - 1)*weight(2*j - 2), "weight recurrence")
    A = -F(7, 8) * (2*p + q)
    B = F(35, 48) * (p + 2*q)
    G = -F(35, 64) * q
    f = p*x**7 + A*x**5 + B*x**3 + G*x
    W = sum(2*weight(2*j + 2)*c*x**j for j, c in enumerate([G, B, A, p]))
    equal(W, F(35, 64)*(x - 1)**2*(p*x - q), "averaged coordinates")
    equal(W.at_one(), 0, "averaged zero")
    equal(W.diff().at_one(), 0, "stationarity")
    equal(W.diff().diff().at_one(), F(35, 32)*(p - q), "curvature")
    equal(mean(2*x*f), 0, "compatibility of P")

    first = solve_odd(2*x*f)
    equal(96*first, -35*q*x**3 + 28*(p + q)*x**5 - 24*p*x**7, "displayed P")
    equal(operator(first), 2*x*f, "equation for P")
    primitive = (first.diff() * (f + first)).integral_x()
    second = primitive - primitive.at_one() - f.at_one()*(f + first).at_one()
    equal(second.diff(), first.diff()*(f + first), "equation for Q")
    equal(second.at_one(), -f.at_one()*(f + first).at_one(), "peak value of Q")
    require(all(k[X] % 2 == 0 for k in second.terms), "parity of Q")

    kappa = F(343, 301989888)
    h1, h2 = f * second.diff(), first.diff() * second
    print("Columns          p^3  p^2*q  p*q^2  q^3")
    row((-7/kappa)*mean(h1), (-628, 3140, -6380, 5600), "-7/kappa <f Q'> ")
    row((-7/kappa)*mean(h2), (341, -1705, 3055, -2100), "-7/kappa <P' Q> ")
    drift = -mean(h1 + h2)
    row((1/kappa)*drift, (-41, 205, -475, 500), "D / kappa       ")
    third = solve_odd(h1 + h2 + drift)
    equal(operator(third), h1 + h2 + drift, "equation for S")

    # Differentiate the actual trial function along x' = y - eta f, y' = -x.
    U = x**2 + y**2 - 1 + eta*y*first + eta**2*second + eta**3*y*third
    lhs = U.diff(X)*(y - eta*f) - U.diff(Y)*x
    rhs = (eta*first.diff() + eta**3*third.diff())*U + eta**3*drift
    for j in range(4):
        equal((lhs - rhs).coeff(ETA, j), 0, "drift identity at order " + str(j))
    peak = Poly.make(0)
    for j in range(3):
        peak += U.coeff(Y, j).at_one() * (eta*f.at_one())**j
    for j in range(4):
        equal(peak.coeff(ETA, j), 0, "peak cancellation at order " + str(j))
    print("Exact polynomial checks passed.")


if __name__ == "__main__":
    main()
