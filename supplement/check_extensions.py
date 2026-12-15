"""Independent checks for the companion note. Python 3.12, standard library.

python -B check_extensions.py
python -B check_extensions.py --csv
This script runs independently of the main paper's ancillary programs.
"""
import argparse
import csv
from fractions import Fraction as Q
from math import pi, sqrt
from pathlib import Path


def convolve(a, b, n):
    return [sum((a[i]*b[j-i] for i in range(j+1)
                 if i < len(a) and j-i < len(b)), Q(0)) for j in range(n)]


def invert(a, n):
    g = [1/a[0]]
    for j in range(1, n):
        g.append(-sum(a[i]*g[j-i] for i in range(1, min(j+1, len(a))))/a[0])
    return g


def rank(rows):
    a = [r[:] for r in rows]
    r = 0
    for j in range(len(a[0])):
        i = next((i for i in range(r, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[r], a[i] = a[i], a[r]
        for i in range(r+1, len(a)):
            q = a[i][j]/a[r][j]
            if q:
                a[i] = [x-q*y for x, y in zip(a[i], a[r])]
        r += 1
    return r


def one_leaf(m=5):
    """Rational unit-clock jets of an m-site ring with a single leaf.

    Ring rates 2 and 1. The attachment returns at rate 1. Choose its
    outward rate so that the one-period transform at 1 is exactly 2^(1-m)
    for m=5, or a smaller dyadic for longer cycles.
    """
    k = m+2
    p = min(2*k, m+7)
    rho = Q(1, 2**m)
    x = [Q(4), Q(-1)]  # s=1-z, x=3+s
    def recurrence(t0):
        a, b = [Q(t0)] + [Q(0)]*(p-1), x+[Q(0)]*(p-2)
        ans = [a,b]
        for j in range(2, m+1):
            a,b = b,[v-2*w for v,w in zip(convolve(x,b,p),a)]
            ans.append(b)
        return ans
    bare = recurrence(2)[m]
    minor = recurrence(1)[m-1]
    y = Q(1, 2**(m-1))
    while 1/y+rho*y <= bare[0]*rho:
        y /= 2
    b = 2*((1/y+rho*y)/rho-bare[0])/minor[0]
    assert b > 0 and sum(v*2**j for j,v in enumerate(minor)) != 0
    if m == 5:
        assert (b,y)==(Q(769,1312),Q(1,16))
    D = [Q(2),Q(-1)]
    s = [Q(1),Q(-1)]
    P = [rho*(u+b*v) for u,v in zip(convolve(D,bare,p),convolve(s,minor,p))]
    R = convolve(P,invert(D,p),p)
    f = [y]
    for j in range(1,p):
        f.append((sum(R[i]*f[j-i] for i in range(1,j+1))
                  -rho*sum(f[i]*f[j-i] for i in range(1,j)))/(2*rho*y-R[0]))
    assert min(f)>0 and sum(f)<1
    assert convolve(R,f,p)==[Q(j==0)+rho*c for j,c in enumerate(convolve(f,f,p))]
    # Free jet at s=0 followed by all p coefficients at s=1-z.
    def column(j, base):
        c = base
        for _ in range(j):
            c = convolve(c,s,p)
        return [Q(j==0)]+c
    cols = [column(j,[Q(1)]+[Q(0)]*(p-1)) for j in range(k+1)]
    cols += [column(j,convolve(D,f,p)) for j in range(2)]
    assert rank([list(t) for t in zip(*cols)]) == len(cols)
    return p,len(cols),b


def stall_coefficients(n):
    """Three sites, forward and reverse rates both 2. Exact Taylor recursion."""
    q = [Q(1,8),Q(1,8)]
    for j in range(n-2):
        q.append(((j+1)*(10*j+5)*q[j+1]+(9-j*j)*q[j])/(9*(j+2)*(j+1)))
    # Check the small-root quadratic directly, independently of the ODE.
    p = min(48,n)
    t = [Q(5),Q(-1)]
    r = convolve(convolve(t,t,p),t,p)
    r[0] -= 60
    r[1] += 12
    assert convolve(r,q,p)==[8*(Q(j==0)+v) for j,v in enumerate(convolve(q,q,p))]
    assert all(v>0 for v in q) and sum(q)<1
    return q


def fisher(rows):
    q = stall_coefficients(max(rows))
    t = Q(1)
    mean = Q(0)
    c0 = Q(9,2)
    vals = []
    for j,prob in enumerate(q,1):
        t -= prob
        mean += t
        if j in rows:
            info = (1/t-1)/4
            direct = sum(q[:j])/4 + ((1-t)/2)**2/t
            assert info == direct
            vals.append((j,float(t),float(mean),float(info),float(info)/sqrt(j)))
    limit = sqrt(pi)/(4*sqrt(float(c0)))
    assert abs(vals[-1][-1]/limit - 1)<0.04
    assert abs(vals[-1][1]*sqrt(vals[-1][0])*sqrt(pi/float(c0))-1)<0.002
    return vals,limit


def check_mean_tail():
    # On a 3-site bare ring with rates (9,1), lambda=4 and mu=3/8.
    # The new threshold has exp(-A) = ((1-x)/(1+x))^(2N).
    x=Q(4)*Q(3,8)/3
    assert x==Q(1,2) and ((1-x)/(1+x))**6 == Q(1,729)
    print("Fixed length and tail: exp(-A_min) = 1/729 (attained).")
    variance = Q(15,256)
    u = 4*variance/(2*Q(3,8))
    assert u == (1+x*x)/4 == Q(5,16)
    a = Q(3,4)  # tanh(B/(4N)) at a higher cost
    t = 1-x/a
    v2 = t-(1-t)*(u-x*(a+1/a)/4)
    prob, node = t*t/v2, v2/t
    assert (t,v2,prob,node)==(Q(1,3),Q(43,144),Q(16,43),Q(43,48))
    # Build the normalized star waiting transform independently.
    h = (1-a*a)/(1+a*a)
    scale = (1-h)/4
    drift = scale*(1-prob)
    leaf = scale*prob*(1-node)
    z = node/4
    assert drift>0 and leaf>0 and 4*z<1
    assert 1-4*(drift+leaf/(1-4*z))==h
    bias = 2*a/(1+a*a)
    mu = 3*(drift+leaf)/bias
    assert mu==Q(3,8)
    assert 2*mu*leaf*z/(drift+leaf)+mu*mu/(3*bias)==variance
    print(f"Matched higher cost: exp(-B) = {((1-a)/(1+a))**6}, variance = {variance}.")


def check_inhomogeneous_edge():
    """A nonrational bare ring and a positive two-node Radau rule at its true edge."""
    rates = (2, 4, 8)
    d = [u+1 for u in rates]
    def det(s):
        return ((s+d[0])*(s+d[1])*(s+d[2])
                -sum(u*(s+d[(i+2)%3]) for i,u in enumerate(rates)))
    # The two cubics are identical by interpolation. The putative affine g
    # has the correct constant and leading terms but a different quadratic.
    for s in (0, 1, 2, 3):
        assert det(s) == s**3 + 17*s*s + 73*s + 65
    g0, slope = Q(5, 4), Q(1, 4)
    assert 4*g0**3-3*g0 == Q(65,16) and 4*slope**3 == Q(1,16)
    assert 12*g0*slope**2 == Q(15,16) != Q(17,16)
    # det(-lambda) = 16. Its derivative in lambda is negative on [0,1].
    lo, hi = Q(0), Q(1)
    assert det(-lo)>16>det(-hi) and 34<73
    for _ in range(80):
        mid = (lo+hi)/2
        if det(-mid)>16:
            lo = mid
        else:
            hi = mid
    # First two coefficients of g, hence b = H'(0), c = -H''(0)/2.
    linear = 12*g0**2-3
    g1 = Q(73,16)/linear
    g2 = (Q(17,16)-12*g0*g1*g1)/linear
    b, c = g1/g0, -g2/g0
    # Outward bounds for the moments m_j of sigma in Proposition E.
    low, high = Q(1,5)/hi, Q(1,5)/lo
    l1, h1 = (low-b)/hi, (high-b)/lo
    l2, h2 = (l1-c)/hi, (h1-c)/lo
    assert b>0 and c>0 and low>b and l1>c and l2>0
    assert low*l2>h1**2 and hi*h2<l1
    # Hence the weights m_1^2/m_2 and m_0-m_1^2/m_2 are positive,
    # with the nonzero node m_2/m_1 strictly below 1/lambda.
    print("Inhomogeneous three-site ring: nonrational H, interior node and positive weights verified.")


def main():
    if not __debug__:
        raise RuntimeError("Python assertions must be enabled.")
    parser=argparse.ArgumentParser()
    parser.add_argument("--csv",action="store_true",help="write the displayed table")
    args=parser.parse_args()
    for m in (5,9,11):
        p,r,b=one_leaf(m)
        print(f"m={m}, d=1, p={p}, exact jet rank={r}/{m+5}, leaf rate={b}")
    check_mean_tail()
    check_inhomogeneous_edge()
    vals,limit=fisher([4,16,64,256,1024,4096])
    print("cap   tail        clipped_mean     Fisher       Fisher/sqrt(cap)")
    for j,t,mean,i,ratio in vals:
        print(f"{j:4}  {t:10.7f}  {mean:12.7f}  {i:12.7f}   {ratio:.8f}")
    print(f"Predicted limiting ratio: {limit:.8f}")
    if args.csv:
        with Path(__file__).with_name("stall_information.csv").open("w",encoding="utf-8",newline="") as out:
            w=csv.writer(out)
            w.writerow(["cap","overflow_probability","clipped_mean","information_at_stall","information_over_sqrt_cap"])
            w.writerows(vals)


if __name__=="__main__":
    main()
