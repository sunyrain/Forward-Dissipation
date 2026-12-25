"""Local noise amplification at one directed witness. This is a numerical illustration."""
from mpmath import mp

PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]


def law(params, nodes):
    u, b, c, w, r, v, eta = params
    U = mp.matrix([[u,b],[c,w]])
    D = U.T / v
    one = mp.matrix([1,1])
    I = mp.eye(2)
    Q = mp.matrix([[-r,r],[r,-r]]) - mp.diag(list((U+D)*one))

    def kernel(s):
        # Fold the determinant using its leading coefficient, root sum and value at z=1.
        A = s*I-Q
        T = sum((D**-1*A)[i,i] for i in range(2))
        prod = mp.det(A-U-D)/mp.det(D) + (1+v)*(T-1-v)
        gap = mp.sqrt(T*T-4*prod)
        X = [(T-gap)/2, (T+gap)/2]
        z = [2*v/(x+mp.sqrt(x*x-4*v)) for x in X]
        V = mp.matrix(2)
        for i, t in enumerate(z):
            H = U - A*t + D*t*t
            V[0,i] = H[0,1]
            V[1,i] = -H[0,0]
        return V*mp.diag(z)*V**-1

    K0 = kernel(mp.mpf(0))
    alpha = mp.matrix([[K0[1,0], K0[0,1]]]) / (K0[1,0]+K0[0,1])
    out = []
    for s in nodes:
        K = kernel(s)
        out.append((alpha * eta * K * mp.lu_solve(I-(1-eta)*K, one))[0])
    return out


def measure(dps, spread):
    with mp.workdps(dps):
        params = [mp.mpf(x) for x in [3,2,3,8,mp.mpf(25)/128,4,mp.mpf(1)/2]]
        nodes = [mp.exp(mp.sqrt(p)/10) * (mp.mpf(2)**(j-6) if spread else 1)
                 for j,p in enumerate(PRIMES, 1)]
        base = law(params, nodes)
        assert all(0<x<1 for x in base)
        assert all(x>y for x,y in zip(base,base[1:]))
        # Centered differences in log coordinates. Verify convergence at two precisions.
        step = mp.mpf(10)**(-(dps//3))
        J = mp.matrix(len(nodes),7)
        for j in range(7):
            plus, minus = list(params), list(params)
            plus[j] *= mp.exp(step)
            minus[j] *= mp.exp(-step)
            for i,(a,b) in enumerate(zip(law(plus,nodes),law(minus,nodes))):
                J[i,j] = mp.log(a/b)/(2*step)
        left, vals, right = mp.svd_r(J)
        pinv = right.T * mp.diag([1/x for x in vals]) * left.T
        assert mp.norm(pinv*J-mp.eye(7)) < mp.mpf('1e-28')
        return [nodes[0],nodes[-1], vals[0], vals[6],vals[0]/vals[6],
                mp.norm(pinv[5,:]),mp.norm(pinv[6,:])]


if __name__ == "__main__":
    mp.dps = 55
    for spread in (False,True):
        a,b = measure(72,spread), measure(108,spread)
        assert all(abs(u/v-1)<mp.mpf('1e-20') for u,v in zip(a,b))
        print("spread" if spread else "compact", "15 nodes")
        for key,v in zip(["min s","max s","max singular","min singular","condition",
                          "affinity amplification","log retention amplification"],b):
            print(key, mp.nstr(v,10))
    print("Precision cross-check passed.")
