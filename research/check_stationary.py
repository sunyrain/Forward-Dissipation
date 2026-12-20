"""Finite checks for Stationary-Turns.tex with Python 3.12 and SymPy 1.14.

All computations here are exact. The contour experiment in
continue_stationary.py is a separate numerical check.
"""
from collections import deque
from itertools import product
from math import gcd

import sympy as sp

Q = sp.Rational
mat = sp.Matrix


def require(test, name):
    if not test:
        raise ArithmeticError(name)


def zero(matrix, name):
    require(all(q == 0 for q in matrix), name)


def words(p, r):
    """The common sequence starts at 0 and also differs at -1."""
    g = gcd(p, r)
    u, v = p // g, r // g
    graph = [set() for _ in range(u+v)]
    for j in range(u+v-2):
        a, b = j % u, u + j % v
        graph[a].add(b)
        graph[b].add(a)

    def component(i):
        seen = set()
        todo = [i]
        while todo:
            x = todo.pop()
            if x not in seen:
                todo.extend(graph[x]-seen)
                seen.add(x)
        return seen

    red, blue = component(u-1), component(u+v-1)
    require(len(red | blue) == u+v and not red & blue, "two components")
    require(((u+v-2) % u in red) != ((u+(u+v-2) % v) in red), "last edge")
    def code(first, last):
        return "".join("P"*(g-1) + ("S" if i in blue else "P")
                       for i in range(first, last))
    return code(0, u), code(u, u+v)


def prefix(word, start, end):
    return "".join(word[j % len(word)] for j in range(start, end))


def threshold(u, v):
    return max((p+r-gcd(p, r)+min(u-p, v-r)+int(u-p != v-r), p, r)
               for p in range(1, u+1) for r in range(1, v+1))


def combinatorics(n=64):
    table = [[0]*(n+1) for _ in range(n+1)]
    base = [[0]*(n+1) for _ in range(n+1)]
    for u, v in product(range(1, n+1), repeat=2):
        a, b = words(u, v)
        f = u+v-gcd(u, v)
        left, right = prefix(a, 0, f), prefix(b, 0, f)
        require(a[-1] == "P" and b[-1] == "S", "split side")
        require(len(a) == u and len(b) == v, "periods")
        require(a.count("S")*v != b.count("S")*u, "cost contrast")
        require(left[:-1] == right[:-1] and left[-1] != right[-1], "prefix")
        require(prefix(a, -1, f-1) == "P"+prefix(b, 0, f-1), "one split")
        # Recursion from the upper proof, independent of the closed maximum.
        base[u][v] = max(f, base[u-1][v], base[u][v-1])
        table[u][v] = max(f, 1+base[u-1][v], 1+base[u][v-1],
                           1+table[u-1][v-1])
        value, p, r = threshold(u, v)
        require(value == table[u][v], "full maximum")
        adj = min(gcd(u, v), gcd(u-1, v), gcd(u, v-1)) == 1
        require((value == u+v-1) == adj, "when is recurrence sharp?")
        k, l = u-p, v-r
        require(p+min(k, l)+(k > l) <= u and r+min(k, l)+(l > k) <= v,
                "landing budgets")
    for u, v, ans in [(4, 3, 6), (6, 10, 14), (6, 15, 19), (10, 15, 23), (12, 88, 98)]:
        require(threshold(u, v)[0] == ans, "printed threshold")
    print(f"PASS  {n*n} residue pairs, split prefixes and independent depth recursions")


def path_kernel(word, split, x):
    """All states, all directed channels, and the proposed passage transform."""
    p = len(word)
    require(not split or word[0] == "S", "split prescription")
    # Pairs of terminals, then the optional internal vertices.
    l = list(range(p))
    r = list(range(p, 2*p))
    h = {j: 2*p+word[:j].count("S") for j in range(p) if word[j] == "S"}
    size = 2*p+len(h)
    edges = []
    s = x+2/x-3
    y = 3*x*(x+1)/(2*(x+2))
    K = sp.zeros(size)
    for i, symbol in enumerate(word):
        j = (i+1) % p
        for a, b, special, count in [(l[i], r[i], split and i == 0, 1),
                                     (r[i], l[j], symbol == "S" and not (split and i == 0), 0)]:
            if special:
                edges.extend([(a, b, Q(3, 2), Q(2, 3), count),
                              (a, h[i], Q(1, 2), Q(2), count),
                              (h[i], b, Q(3), Q(1, 3), 0)])
            else:
                edges.append((a, b, Q(2), Q(1), count))
        body = y if symbol == "S" and not (split and i == 0) else x
        for row, dest, z in [(l[i], i, x), (r[i], j, body*x)]:
            if split and dest == 0:
                K[row, r[dest]], K[row, h[dest]] = 3*z/4, z/4
            else:
                K[row, r[dest]] = z
    for i, index in h.items():
        K[index, :] = ((2*y+3)*K[r[i], :] if split and i == 0 else
                       2*K[r[i], :] + 3*K[l[(i+1) % p], :])/(s+5)
    return K, edges, r[0]


def pendant(word, split, l, x):
    """Each old state gets the same chain. Only the chosen root counts it."""
    K, edges, root = path_kernel(word, split, x)
    size = K.rows
    if l == 0:
        return K, edges, root, x+2/x-3
    # At zero the unit-rate construction in the paper is tested on both sheets.
    # For a positive discount use a common rational launch rate that maps the
    # chosen s to x+2/x-3; this keeps all entries in the rational field.
    s = Q(0) if x in (Q(1), Q(2)) else Q(1, 2)
    ret = [1/(1+s)]
    for _ in range(l):
        ret.append(1/(s+2-ret[-1]))
    ret.reverse()
    launch = Q(1) if s == 0 else (x+2/x-3-s)/(1-ret[0])
    require(launch > 0 and s+launch*(1-ret[0]) == x+2/x-3, "common clock")
    out = sp.zeros(size*(l+2))
    out[:size, :size] = K
    for i in range(size):
        value = Q(1)
        for j, factor in enumerate(ret, 1):
            a, b = i+size*j, i+size*(j-1)
            count = int(i == root)
            edges.append((a, b, Q(1), launch if j == 1 else Q(1), count))
            value *= factor
            if count:
                out[a, b] = factor
            else:
                out[a, :size] = value*K[i, :]
    return out, edges, root+size*l, s


def backward(K, edges, s, p, growth):
    """Check first-step equations and recover a potential from raw rates."""
    n = K.rows
    adj = [[] for _ in range(n)]
    rows = {d: sp.zeros(n) for d in (-1, 0, 1)}
    for i, j, f, b, c in edges:
        for src, dst, u, v, d in [(i, j, f, b, c), (j, i, b, f, -c)]:
            rows[d][src, dst] += u
            # Store exp(p * potential) to avoid taking algebraic roots.
            adj[src].append((dst, (v/u)**p * growth**d))
    U, Z, D = (rows[d] for d in (1, 0, -1))
    H = sp.diag(*[s+t for t in (U+Z+D)*sp.ones(n, 1)])-Z-D*K
    zero(H*K-U, "raw backward equation")
    todo, weights = deque([0]), {0: Q(1)}
    while todo:
        i = todo.popleft()
        for j, ratio in adj[i]:
            val = weights[i]*ratio
            if j not in weights:
                weights[j] = val
                todo.append(j)
            require(weights[j] == val, "cycle affinity")
    require(len(weights) == n, "connected")
    for i, j in product(range(n), repeat=2):
        if H[i, j] or H[j, i]:
            require(H[i, j]*H[j, i] > 0 and
                    H[i, j]**p * weights[j] == H[j, i]**p * weights[i],
                    "weighted transpose")
    landings = sorted({j for i, j, f, b, d in edges if d == 1})
    return landings


def passage_checks():
    equations, products = 0, 0
    for word, split in [("P", False), ("S", True), ("PS", False),
                        ("SP", True), ("SPPS", True), ("PPSPS", False)]:
        p = len(word)
        growth = Q(4)**p * Q(9, 8)**word.count("S")
        for length in range(4):
            values = {}
            for x in (Q(1), Q(2), Q(1, 2)):
                K, edges, origin, s = pendant(word, split, length, x)
                chosen = backward(K, edges, s, p, growth)
                equations += K.rows**2
                require(len(chosen) == p+split+length, "raw landing count")
                values[x] = K.extract(chosen, chosen)
                start = chosen.index(origin)
            P, W = values[Q(1)], values[Q(2)]
            n = P.rows
            e = sp.ones(n, 1)
            zero(P*e-e, "record law")
            delta = W-P
            require(delta.rank() == p and min(delta) >= 0, "rank and sign")
            # Check the loss of exactly one reachable start per silent step.
            a = sp.eye(n)[start, :]
            for _ in range(length):
                require((a*delta*e)[0] == 0, "silent pendant prefix")
                a = a*P
            require((a*delta*e)[0] > 0, "first nonrational record")
            row = a*delta
            stationary = (P.T-sp.eye(n)).nullspace()
            require(len(stationary) == 1, "one closed class")
            pi = stationary[0].T/sum(stationary[0])
            require((pi*(W**p)*e)[0] == growth, "period recovery")
            for j in range(1, 2*p+1):
                require((pi*(W**j)*e)[0]**p >= growth**j, "stationary upper bound")
                require((row*W**p*e)[0] == growth*(row*e)[0], "difference recurrence")
                row = row*W
                products += 1
    print(f"PASS  {equations} raw first-step entries, {products} stationary and shifted totals")


def segment_kernel(word, x, b, c):
    """Build counted channels, and the first-passage matrix to segment ends."""
    route = "".join(word)
    terminals = len(route)
    total = terminals+route.count("S")
    edges, K = [], sp.zeros(total)
    s = x+b/x-b-1
    y = c*x*(x+1)/(x+b)
    h, offset = terminals, 0
    for segment in word:
        end = (offset+len(segment)) % terminals
        z = Q(1)
        for i in reversed(range(offset, offset+len(segment))):
            j = (i+1) % terminals
            d = int(j == end)
            if route[i] == "P":
                edges.append((i, j, b, Q(1), d))
                z *= x
            else:
                edges.extend([(i, j, c, 1/c, d), (i, h, c-1, Q(2), 0),
                              (h, j, 2*c, (c-1)/c, d)])
                K[h, end] = (2*y+2*c)*z/(s+b+3)
                h += 1
                z *= y
            K[i, end] = z
        offset += len(segment)
    growth = b**route.count("P")*c**(2*route.count("S"))
    require(len(backward(K, edges, s, len(word), growth)) == len(word), "segment landings")
    return total**2


def windows():
    m, x = sp.symbols("m x", positive=True)
    b, c = (m+1)/m, (2*m+1)/(2*m)
    y = c*x*(x+1)/(x+b)
    sj = x+b/x+2
    require(sp.cancel(y/c+(c-1)*(2*y+2*c)/sj/c-x) == 0, "left identity")
    require(sp.cancel(c/y+(c-1)*(2+2*c/y)/sj-b/x) == 0, "right identity")
    for e in (0, 1):
        f, g = x**e*y, x**(1-e)*y
        require(sp.cancel((g-f)/(2*m+1)-(x+x**2-2*f)/(2*m+2*e)) == 0,
                "both parity corrections")

    entries = 0
    for q in range(3, 35):
        L, m = q//2, (q-1)//2
        p, n, e = 2*m+1, 2*L, L-m
        b, c = Q(m+1, m), Q(p, 2*m)
        base, rare = "P"*e+"S", "P"*(1-e)+"S"
        odd, even = [base]*p, [base]*n
        odd[0], even[0], even[L] = rare, "P", "PP"
        for word in (even, odd):
            if q <= 14:
                for x in (Q(1, 2), Q(1), b):
                    entries += segment_kernel(word, x, b, c)

        def affinity_power(word):
            return sp.prod(b**t.count("P")*c**(2*t.count("S")) for t in word)

        cost = affinity_power(even)**p/affinity_power(odd)**n
        require(cost == b**(4*m+3)/c**(4*p) and cost != 1, "stationary contrast")

        def window(word, args):
            vals = []
            for x in args:
                y = c*x*(x+1)/(x+b)
                vals.append([x**s.count("P")*y**s.count("S") for s in word])
            return sum(sp.prod(row[(i+j) % len(word)] for j, row in enumerate(vals))
                       for i in range(len(word)))/len(word)

        args = [Q(k, k+1) for k in range(1, L+1)]
        require(window(odd, args) == window(even, args), "stationary joint law")
        x = Q(1, 2)
        f = x**e*c*x*(x+1)/(x+b)
        args = [x]*(L+1)
        diff = window(even, args)-window(odd, args)
        require(diff == f**(L-1)*(x-f)*(x*x-f)/L and diff != 0, "next total")
    print(f"PASS  both parity identities, 32 stationary windows, {entries} first-step entries")


def mixing_example(p):
    """Two genuinely mixing landing states per residue, with invertible P."""
    n, rho = 2*p, Q(1, 16)
    P, H = sp.zeros(n), sp.zeros(n)
    for i in range(p):
        j = (i+1) % p
        a, b = Q(2, 3)+Q(i, 12*p), Q(1, 3)-Q(i, 14*p)
        P[2*i:2*i+2, 2*j:2*j+2] = mat([[a, 1-a], [b, 1-b]])
        H[2*i:2*i+2, 2*i:2*i+2] = (1+Q(i, 3*p))*mat([[1, -Q(1, 10)],
                                                        [-Q(1, 10), 1]])
    U = H*P
    D = rho*U.T
    B = H+D*P
    require(P.det() and min(U) >= 0 and B == B.T, "physical blocks")
    require(all(B[i, j] <= 0 for i in range(n) for j in range(n) if i != j),
            "nonnegative zero channels")
    e = sp.ones(n, 1)
    zero((B-U-D)*e, "escape rates")
    return P, H, U, D, B, rho


def other_branch(P, U, D, B, rho):
    """Reconstruct at zero using only invariant rows and the conjugate root."""
    p = P.rows//2
    e = sp.ones(2*p, 1)
    pi = (P.T-sp.eye(2*p)).nullspace()[0].T
    pi /= sum(pi)
    w = (B-rho*U-D/rho).nullspace()[0]
    w /= sum(w)
    require(min(w) > 0 and min(pi) > 0, "simple principal vectors")
    W = P.copy()
    for i in range(p):
        j = (i+1) % p
        r, c = slice(2*i, 2*i+2), slice(2*j, 2*j+2)
        row = pi[:, c]
        W[r, c] += ((w[r, :]/rho-P[r, c]*w[c, :])*row)/(row*w[c, :])[0]
    zero((B-D*W)*W-U, "second branch")
    zero(W*w-w/rho, "reciprocal eigenvalue")
    require((W-P).rank() == p and min(W-P) >= 0, "one rank per block")
    zero(pi*W**p-pi/rho**p, "stationary row after a full period")
    zero((W-P)*(W**p-sp.eye(2*p)/rho**p), "arbitrary initial difference")
    require((pi*W*e)[0] >= 1/rho, "one-turn bound")
    if p > 1:
        require((pi*W*e)[0] > 1/rho, "strict before a full period")
    return W


def mixed_checks():
    for p in range(1, 6):
        P, H, U, D, B, rho = mixing_example(p)
        W = other_branch(P, U, D, B, rho)
        for z in (Q(1, 3), Q(3, 5), Q(7, 4)):
            I = sp.eye(2*p)
            for K in (P, W):
                zero((I-rho*K.T/z)*(B-D*K)*(I-z*K)-(B-z*U-D/z), "factorization")
        zero((H.inv()*D)**3-H.inv()*(rho*P.T)**3*H, "similarity")
    print("PASS  5 full-rank mixing examples, both matrix factorizations and row formulas")


if __name__ == "__main__":
    combinatorics()
    passage_checks()
    mixed_checks()
    windows()
