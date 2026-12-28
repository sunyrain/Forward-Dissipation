"""Numerical checks of the passage continuation (NumPy only).

A Newton follower on the original quadratic tracks the loop in s. No
inversion formula or prescribed choice of reciprocal roots selects a branch.
"""
import numpy as np

tau = 1.2


def positive(U, p, v, zero=None):
    U = np.asarray(U, float)
    p = np.asarray(p, float)
    D = U.T*p[None, :]/p[:, None]/v
    if zero is None:
        O = 0.*U
    else:
        O = np.asarray(zero, float)/p[:, None]
    Q = O - np.diag((U+D+O).sum(axis=1))
    np.testing.assert_allclose(np.diag(p) @ U, v*D.T @ np.diag(p))
    np.testing.assert_allclose(np.diag(p) @ Q, Q.T @ np.diag(p))
    return U, D, Q, v


def row(G):
    m = len(G)
    return np.linalg.lstsq(np.vstack((G.T, np.ones(m))),
                           np.r_[np.zeros(m), 1.], rcond=None)[0]


def physical(U, D, Q, s=0):
    K = np.zeros_like(U, complex)
    for _ in range(3000):
        Knew = np.linalg.solve(s*np.eye(len(U))-Q-D@K, U)
        if np.linalg.norm(Knew-K) < 3e-15:
            return Knew
        K = Knew
    raise ValueError("passage iteration")


def follow(U, D, Q, s, K):
    m, I = len(U), np.eye(len(U))
    K = K.copy()
    for _ in range(15):
        residual = U+(Q-s*I+D@K)@K
        A = np.kron(Q-s*I+D@K, I)+np.kron(D, K.T)
        step = np.linalg.solve(A, residual.ravel()).reshape(m, m)
        K -= step
        if np.linalg.norm(step) < 2e-13:
            assert np.linalg.norm(U+(Q-s*I+D@K)@K) < 5e-11
            return K
    raise ValueError("Newton continuation")


def test(name, model, full=False, radius=None):
    U, D, Q, v = model
    K0 = physical(U, D, Q)
    m, one, I = len(U), np.ones(len(U)), np.eye(len(U))
    pi = row(U+D+Q)
    alpha = row(K0-I)
    j = pi@(U-D)@one
    assert j > 0 and min(pi) > 0
    np.testing.assert_allclose(K0@one, one, atol=2e-12)
    edge = np.max(np.linalg.eigvals(U/np.sqrt(v)+Q+np.sqrt(v)*D).real)
    if radius is None:
        radius = -.075*edge
    start = edge+radius
    path = np.r_[np.linspace(0, start, 201)[1:],
                 edge+radius*np.exp(2j*np.pi*np.arange(1, 257)/256),
                 np.linspace(start, 0, 201)[1:]]
    Kr = K0
    for s in path:
        Kr = follow(U, D, Q, s, Kr)
    ev = np.linalg.eigvals(Kr)
    assert min(abs(ev-v)) < 2e-10
    if full:
        assert m == 2 and min(abs(ev)) > 1
        J = physical(D, U, Q)
        np.testing.assert_allclose(Kr@J, I, atol=1e-10)
    else:
        assert np.sum(abs(ev) > 1+1e-7) == 1
        np.testing.assert_allclose(alpha@Kr, v*alpha, atol=2e-10)

    worst = 0.
    for r in (0., 1e-5, .035):
        h = 1-r*tau
        def data(s):
            a, N = [], []
            for k, K in enumerate((K0, Kr)):
                if k == 0 and r == 0 and s == 0:
                    a.append(0.)
                    N.append(np.outer(one, alpha))
                    continue
                K = follow(U, D, Q, s, K)
                H = tau*K @ np.linalg.inv(I-h*K)
                A = alpha@H@one
                a.append(1/A)
                N.append(H/A)
            if full:
                return np.array(a)
            g = np.array([[alpha@R@S@one for S in N] for R in N])
            return np.array(a)*(a[1]-a[0])/(a[1]*g[0]-a[0]*g[1])

        f0 = data(0.)
        dx = 2e-5j
        df = (8*(data(dx/2)-data(-dx/2))-data(dx)+data(-dx))/(6*dx)
        fref = np.array([r, r-(1-1/v)/tau])
        dfref = np.array([1/(tau*j), -1/(v*tau*j)])
        # For a full switch the second diagonal need not be an eigenvalue.
        cap = 1 if full else 2
        worst = max(worst, max(abs(f0-fref)[:cap]), max(abs(df-dfref)[:cap]))
        assert worst < 1e-7
        if full:
            assert np.real(f0[1]) < 0

        # Removing the physical pole recovers p/r from the value at (0,0).
        p = max(np.linalg.eigvals(h*U+Q+D/h).real) if r else 0.
        if r:
            H = tau*K0@np.linalg.inv(I-h*K0)
            g00 = p**2*(alpha@H@H@one)
            np.testing.assert_allclose(g00, (p/r)**2, rtol=5e-9)
        else:
            s = 1e-5
            K = physical(U, D, Q, s)
            H = tau*K@np.linalg.inv(I-K)
            gss = s**2*(alpha@H@H@one)
            np.testing.assert_allclose(gss, (tau*j)**2, rtol=2e-4)
    tag = "both" if full else "first"
    print(f"PASS {name:30s} switch={tag:5s} edge={edge:.8f} "
          f"radius={radius:.3g} max error={worst:.2e}")

if __name__ == "__main__":
    test("one state", positive([[1.2]], [1], 2.5))
    test("two states, generic",
         positive([[.4, 1.1], [.83, .25]], [.4, .6], 3., [[0, .1], [.1, 0]]))
    test("singular, transient entrance",
         positive([[0, 1], [0, 0]], [.4, .6], 3., [[0, .2], [.2, 0]]))
    test("three states, rank one",
         positive(np.outer([1, 1.3, 1.5], [.2, .35, .45]), [.3, .3, .4], 3.))
    test("three states, generic",
         positive([[.5, .2, .43], [.3, .5, .8], [.77, .06, .5]],
                  [.3, .35, .35], 3., [[0, .2, 0], [.2, 0, .1], [0, .1, 0]]))
    test("alternating heterogeneous",
         positive([[0, 2], [1, 0]], [.4, .6], 4.), True)
    test("alternating homogeneous",
         positive([[0, 1], [1, 0]], [.5, .5], 4.), True)
    near = positive([[.001, 2], [1, .002]], [.4, .6], 4.)
    test("period one near alternation", near, True)
    test("same model, smaller circuit", near, False, .00035)
