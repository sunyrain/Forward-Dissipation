"""Independent numerical check in physical coordinates. Requires mpmath.

Solve the matrix quadratic directly using nonnegative passage iteration.
Coefficients are estimated by finite differences. The exact certificate
is in verify_jumps.py.
"""
import mpmath as mp

mp.mp.dps = 78
m = mp.mpf
I = mp.eye(2)
one = mp.matrix([1, 1])
root = mp.sqrt(17)
rotation = mp.matrix([[10, -1], [1, 10]])/mp.sqrt(101)


def network(i, t):
    t = m(t)
    if i == 1:
        kappa = (root-3)/2
        u = 1-t*(503+121*root)/4
        c = 2-t*(4777+1135*root)/8
        d = t*(2761+671*root)/8
        ell = m(2)/9+t*(28961+7031*root)/72
        v, tau = 9+72*t, 1+t
    else:
        kappa = m(3)/4
        u = 1-t*(225+55*root)/2
        c = m(4)/3+t*(1575+385*root)
        d = t*(225+55*root)/2
        ell = m(4)/9-t*(975+715*root/3)
        v, tau = m(9), m(1)
    A = rotation*mp.diag([1, mp.sqrt(kappa)])
    w = A*one
    S = mp.diag([1/w[0], 1/w[1]])*A
    P = mp.diag([w[0]**2, w[1]**2])/(w[0]**2+w[1]**2)
    U = S*mp.matrix([[u, 0], [c, d]])*(S**-1)
    D = (P**-1)*U.T*P/v
    O = S*mp.matrix([[-u*(1+1/v)-kappa*(ell+c/v), kappa*ell],
                     [ell, -d*(1+1/v)-ell-c]])*(S**-1)
    O[0, 0] = O[1, 1] = 0
    Q = O-mp.diag((U+D+O)*one)
    G = U+D+Q
    pi = mp.matrix([[G[1,0], G[0,1]]])/(G[0,1]+G[1,0])
    g = (m(8)/9)/(tau*(pi*(U-D)*one)[0])
    assert min(list(U)+list(D)+[O[0,1], O[1,0]]) > 0 and g > 0
    assert mp.norm(P*Q-Q.T*P) < m("1e-70")
    assert mp.norm(G*one) < m("1e-70")
    assert abs(tau*(pi*(U-D)*one)[0]*g-m(8)/9) < m("1e-70")
    if t > 0:
        assert mp.det(U) > 0
    return g*U, g*D, g*Q, tau


def kernel(net, s):
    U, D, Q, tau = net
    K = mp.zeros(2)
    for _ in range(200):
        nxt = (s*I-Q-D*K)**-1*U
        if mp.norm(nxt-K) < m("1e-72"):
            assert mp.norm(U+(Q-s*I)*nxt+D*nxt*nxt) < m("1e-70")
            return nxt
        K = nxt
    raise ArithmeticError("passage iteration")


def observe(i, t):
    net = network(i, t)
    tau = net[-1]
    K0 = kernel(net, m(0))
    alpha = mp.matrix([[K0[1,0], K0[0,1]]])/(K0[0,1]+K0[1,0])
    assert mp.norm(K0*one-one) < m("1e-69")
    assert mp.norm(alpha*K0-alpha) < m("1e-69")
    out = mp.zeros(3, 2)
    for n in (2, 3, 4):
        z = 1/m(n)
        s = (1-z)*(9-z)/(9*z)
        K = kernel(net, s)
        H = tau*K*(I-K)**-1
        out[n-2,0], out[n-2,1] = (alpha*H*one)[0], (alpha*H*H*one)[0]
    return out


if __name__ == "__main__":
    # Both signs are physical near 0. Only the positive side enters the class.
    dt = m("1e-16")
    base = [observe(i, 0) for i in (1, 2)]
    pos = [observe(i, dt) for i in (1, 2)]
    neg = [observe(i, -dt) for i in (1, 2)]
    slope = [(x-y)/(2*dt) for x, y in zip(pos, neg)]
    quad = [(x+y-2*z)/(2*dt*dt) for x, y, z in zip(pos, neg, base)]
    assert mp.norm(base[0]-base[1]) < m("1e-65")
    assert mp.norm(slope[0][:,0]-slope[1][:,0]) < m("1e-19")
    coeff = mp.zeros(3)
    for i in range(3):
        z = 1/m(i+2)
        tangent = (45+11*root)/8*z*(z-9)*(3*z-19)/((z*z-9)*(z+1))
        assert abs(tangent-slope[0][i,0]) < m("1e-19")
        coeff[i,0] = slope[0][i,0]
        coeff[i,1] = quad[0][i,0]-quad[1][i,0]
        coeff[i,2] = slope[1][i,1]-slope[0][i,1]
    exact = -(m("27189886268186473260408872636218241977851")*root
              + m("112106774508359495195350758094250513826445")) \
              / m("19132048841583066658545862659161088000")
    assert abs(mp.det(coeff)-exact) < m("1e-12")
    print("PASS positive physical rates, current, rank and passage iteration")
    print("PASS coincident one-gap slopes and three frequency coefficients")
    print(mp.nstr(coeff, 13))
    print("determinant", mp.nstr(mp.det(coeff), 14))
    print("absolute determinant error", mp.nstr(abs(mp.det(coeff)-exact), 4))
