"""Exact checks for The cost of calibrating a coarse clock.

Run python -I -B verify_clock.py with SymPy installed.
No data files or external services are needed.
"""

from fractions import Fraction as Q
from itertools import product, combinations
from math import factorial
import sympy as s


def zero(expr):
    simplified = s.cancel(expr)
    assert simplified == 0, simplified


def coefficient_check():
    a, t, k, r, x, y = s.symbols("a t k r x y", positive=True)
    h = 1 - r*t
    B = 1 + r*a*h
    q = a*h**2/(t + a*h)
    mu = 1/(k*B)
    u = 1/(mu*t*(1-q))
    # Base-rate folded passage identity with K=1/(1+tau*y).
    K = 1/(1+t*y)
    X = u*(1/K-1) + u*q*(K-1)
    z = a*h*y/(1+t*y)
    zero(X - k*y*(1 + a*h*(r+y)/(1+t*y)))
    zero((k*r + X) / (k*(r+y)) - (1+z))
    zero(z*(B+h*z) - (a*h-t*z)*X/k)
    zero(1/k - mu - r*a*h/(k*B))

    # Verify the discriminant and the affine constant of the signed measure.
    center = k*(t*B+2*a*h**2)/t**2
    width2 = (2*k*h/t**2)**2 * a*(t*B+a*h**2)
    zero((B+t*x/k)**2 + 4*a*h**2*x/k - (t/k)**2*((x+center)**2-width2))
    zero((t*center/k - B)/(2*h) - a*h/t)
    assert s.expand(center**2 - width2 - k**2*B**2/t**2).cancel() == 0

    # At r=0 expand z(1+z)=(a-t*z)x at k=1 by recursion.
    Z = [s.Integer(0), a]
    for n in range(2,5):
        Z.append(s.expand(-t*Z[-1] - sum(Z[j]*Z[n-j] for j in range(1,n))))
    # Extract log(1+z) from its formal derivative.
    logc = [s.Integer(0)]
    for n in range(1,5):
        logc.append(s.expand(Z[n] - sum(j*logc[j]*Z[n-j]
                                       for j in range(1,n))/n))
    P = [(-1)**(i-1)*logc[i] for i in range(1,5)]
    explicit = [a, 3*a**2/2+a*t, 10*a**3/3+4*a**2*t+a*t**2,
                35*a**4/4+15*a**3*t+15*a**2*t**2/2+a*t**3]
    for first, second in zip(P, explicit):
        zero(first-second)
    determinants = [
        1, 2*(2*a+t), 3*(5*a**2+5*a*t+t**2), 2*a**2+2*a*t+t**2,
        (2*a+t)*(5*a**2+5*a*t+2*t**2),
        10*a**4+20*a**3*t+15*a**2*t**2+5*a*t**3+t**4
    ]
    for (P1,P2), target in zip(combinations(P,2), determinants):
        actual = P1.diff(a)*P2.diff(t)-P2.diff(a)*P1.diff(t)
        zero(actual-a*target)
        assert all(c > 0 for c in s.Poly(actual,a,t).coeffs())
    return len(P), len(determinants)


def cancellation_check():
    # At arbitrary coefficients d1,...,d4, independently form the
    # moments from H, then test D on every monomial of degree < J.
    ds = [s.Integer(0)] + list(s.symbols("d1:5"))
    vs = [s.Integer(0)] + list(s.symbols("v1:5"))
    H = [s.Integer(1)]
    for n in range(1,5):
        H.append(s.expand(sum(j*(-1)**(j-1)*ds[j]*H[n-j]
                              for j in range(1,n+1))/n))
    moments = [(-1)**n*factorial(n)*value for n,value in enumerate(H)]
    count = 0
    for J in range(1,5):
        for c1,c2 in product((False,True), repeat=2):
            adjustable = {1:c1, 2:c2, 3:False, 4:False}
            direction = [0]+[vs[i] if (i >= J or adjustable[i]) else 0
                              for i in range(1,5)]
            c_1 = direction[1] if J > 1 else 0
            c_2 = direction[2] if J > 2 else 0
            for ell in range(J):
                deriv = sum(moments[ell].diff(ds[i])*direction[i] for i in range(1,5))
                if ell >= 1:
                    deriv += c_1 * ell * moments[ell-1]
                if ell >= 2:
                    deriv += c_2 * ell * (ell-1) * moments[ell-2]
                zero(deriv)
                count += 1
    return count


def linear_design_check():
    # Difference quotient at coincident kappa. The general segment proof
    # averages its first column against a uniform measure.
    z, C, k = s.symbols("z C k", positive=True)
    first = 1/(k*(z+C*k))
    zero(s.diff(first,z,4) - 24/(k*(z+C*k)**5))
    count = 0
    for T,kappa in product([0,s.Rational(1,17),1],[s.Rational(1,2),1,2]):
        nodes = [s.Rational(i,6) for i in range(1,6)]
        column = [w/(kappa*(w+T*kappa)) for w in nodes]
        V = s.Matrix([[column[i]]+[w**j for j in range(1,5)] for i,w in enumerate(nodes)])
        assert V.det() != 0
        count += 1
    return count

def table_index(r, delta, frac, known_tau, known_mu, known_b, known_w):
    T = max(r,delta)
    rho = r/T
    scales = {j:T*rho**(2*j) for j in range(1,5)}
    I = dict(scales)
    if not known_b:
        I[1] *= frac
        if known_mu:
            I[1] = max(I[1],r*r)
    if not known_w:
        I[2] *= frac
    value = sorted(I.values(),reverse=True)[0 if known_tau else 1]
    return scales, I, value


def no_reference(r, scales, known_tau, known_mu, known_b, known_w):
    if known_b:
        if known_tau:
            return scales[1]
        return scales[2 if known_w else 3]
    j = 2 if known_w else 3
    if known_tau:
        return max(r*r,scales[j]) if known_mu else scales[j]
    return (max(scales[j+1],min(r*r,scales[j]))
            if known_mu else scales[j+1])


def reference_curve(rho, frac, scales):
    if frac <= rho**6:
        return scales[4]
    if frac <= rho**4:
        return frac*scales[1]
    if frac <= rho**2:
        return scales[3]
    return frac*scales[2]


def allocation_checks():
    labels = ties = pricechecks = 0
    for r in (Q(1,16),Q(1,37),Q(1,128)):
        for delta in (Q(0),r/2,r,2*r,5*r,Q(1,2),Q(1)):
            rho = r/max(r,delta)
            samples = sorted(set([Q(0), Q(1), Q(1,2), Q(1,7)]
                                  + [rho**ell for ell in range(1,9)]))
            for frac, tau, mu, b, w in product(samples,*([(False,True)]*4)):
                S,I,value = table_index(r,delta,frac,tau,mu,b,w)
                assert value >= S[4]
                if frac == 0:
                    assert value == no_reference(r,S,tau,mu,b,w)
                if not any([tau,mu,b,w]):
                    assert value == reference_curve(rho,frac,S)
                if delta <= r:
                    assert value == r
                else:
                    adjustable = set()
                    if frac < 1:
                        if not b:
                            adjustable.add(1)
                        if not w:
                            adjustable.add(2)
                    possible = [None] if tau else [i for i in I if I[i] == max(I.values())]
                    for chosen in possible:
                        free = set(range(1,5))-adjustable-{chosen}
                        J = min(free)
                        assert S[J] <= I[J] <= value
                        for i in adjustable-{chosen}:
                            if i < J:
                                assert frac*S[i] <= I[i] <= value
                        if mu and chosen != 1:
                            assert r*r <= value
                        ties += 1
                labels += 1

            if delta >= r:
                for cost in (Q(1,7),Q(1),Q(100),Q(10**6)):
                    real_best = max(S[4], S[3]/(1+cost*delta*rho**4),
                                    S[2]/(1+cost*delta))
                    ratios = []
                    for frac in samples:
                        costadj = reference_curve(rho,frac,S)/(1+cost*delta*frac)
                        assert costadj <= real_best
                        ratios.append(costadj)
                        pricechecks += 1
                    assert max(ratios) == real_best
    return labels,ties,pricechecks


def main():
    coeffs,dets = coefficient_check()
    print("Passage factor, discriminant and signed mass: PASS")
    print("Log coefficients =",coeffs,"positive Jacobians =",dets)
    print("Vanishing-moment identities =",cancellation_check())
    print("Five-node determinant checks =",linear_design_check())
    labels,ties,cost = allocation_checks()
    print("Exact rate scenarios =",labels)
    print("Coarse lower-bound path choices including ties =",ties)
    print("Cost-adjusted calibration comparisons =",cost)
    print("PASS. Symbolic identities and finite rational cases only.")


if __name__ == "__main__":
    main()
