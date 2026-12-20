"""Exact finite checks for Four-Laws.tex. No external packages are needed.

Test a modular reduction on actual words, including a primitive example
with a variable residue. Also check the binary thinning argument, the
compatibility of incomplete periods and the selected progression argument.
"""
from collections import Counter
from itertools import combinations, product
from math import gcd, prod


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


def primitive(w):
    return all(w != w[i:]+w[:i] for i in range(1, len(w)) if len(w) % i == 0)


def necklace(w):
    return all(w <= w[i:]+w[:i] for i in range(1, len(w)))


def zero_tensor(w, alphabet, ell):
    """Coordinates are (1, x, y). Compare every product in the window."""
    n = len(w)//2+1
    letters = [alphabet[j] for j in w+w]
    # By cyclicity a nonempty product can be started in slot zero.
    if len(w) % ell:
        return False
    for head in (1, 2):
        for tail in product(range(3), repeat=n-1):
            places = [(j, x) for j, x in enumerate((head, *tail)) if x]
            if sum(prod(letters[i+j][x] for j, x in places)
                   for i in range(len(w))) % ell:
                return False
    return True


def active_class(w, alphabet, ell):
    for h in range(2, len(w)):
        if len(w) % (h*ell):
            continue
        classes = [set(w[j::h]) for j in range(h)]
        active = [a for a in classes if len(a) != 1]
        if len(active) == 1 and len(active[0]) >= 3:
            a, b, *rest = [(alphabet[j][1], alphabet[j][2]) for j in active[0]]
            if all(((x-a[0])*(b[1]-a[1])-(y-a[1])*(b[0]-a[0])) % ell == 0
                   for x, y in rest):
                return True
    return False


def modular_words():
    square = ((1, 0, 0), (1, 1, 0), (1, 0, 1), (1, 1, 1))
    line = ((1, 0, 0), (1, 1, 0), (1, 0, 1), (1, 2, 0))
    checked = 0
    for p, ell in ((4, 2), (5, 5), (6, 2), (6, 3), (8, 2), (9, 3)):
        # Keep representatives with their first distinct symbol named zero.
        for tail in product(range(4), repeat=p-1):
            w = (0, *tail)
            if len(set(w)) < 4 or not (necklace(w) and primitive(w)):
                continue
            for alphabet in ((square,) if ell == 2 else (square, line)):
                checked += 1
                counts = Counter(w)
                if any(sum(counts[j]*alphabet[j][i] for j in counts) % ell
                       for i in (1, 2)):
                    continue
                if zero_tensor(w, alphabet, ell):
                    require(active_class(w, alphabet, ell), (w, alphabet, ell))
    # A nonvacuous example for the general variable-class reduction. Five
    # collinear points over F5 repeat in alternation with a fixed off-line one.
    alphabet = tuple((1, x, 0) for x in range(5)) + ((1, 0, 1),)
    w = tuple(j for i in range(5) for j in (i, 5))
    require(primitive(w) and zero_tensor(w, alphabet, 5), w)
    require(active_class(w, alphabet, 5), w)
    print(f"Prime fields. {checked} primitive quadrilateral tests and "
          "a separate five-point variable class.")


def merge_counts():
    seen = merged = 0
    for ell, v in ((2, 3), (3, 2), (5, 2), (7, 1)):
        power = ell**v
        for u in range(v):
            for x, y, z in product(range(-6, 7), repeat=3):
                w = -x-y-z
                if not w % ell:
                    continue
                seen += 1
                off = [ell**u*a*b*pow(w, -1, power) % power
                       for a, b in combinations((x, y, z), 2)]
                if not any(off):
                    require(sum(bool(a % ell) for a in (x, y, z, w)) == 2,
                            (ell, u, v, x, y, z, w))
                    merged += 1
    print(f"Prime powers. {merged} mergers among {seen} off-diagonal tests.")


def thinning():
    tested = closed = 0
    for p in range(2, 16):
        n = p//2+1
        for tail in product((0, 1), repeat=p-1):
            w = (0, *tail)
            if not necklace(w) or not any(w):
                continue
            tested += 1
            windows = {(w+w)[i:i+n] for i in range(p)}
            if all(v[:j]+(0,)+v[j+1:] in windows for v in windows
                   for j, a in enumerate(v) if a):
                require(sum(w) <= 2, w)
                closed += 1
    print(f"Independent deletions. {closed} closed languages among {tested} binary circles.")


def gaps():
    tests = filled = 0
    for h in range(2, 10):
        M = 3*h//2
        for u in range(1, 2*h+1):
            # Every condition (9) is forced either by direct overlap of
            # two copies of (7) or by intermediate steps of length h.
            if u < h:
                require(set(range(h)) <= {j % h for j in range(h-M+u, M+1)},
                        (h, u, M))
            else:
                for j in range(1, h):
                    if (u+j) % h:
                        chain = list(range((u+j) % h, u+j, h))
                        require(chain and all(0 < k < u for k in chain), (h, u, j))
        for word in product(range(3), repeat=h-1):
            if len(set(word)) == 1:
                continue
            a = (None, *word)
            compatible = []
            for d in range(1, h):
                tests += 1
                if all(a[j] == a[(j+d) % h] for j in range(1, h) if (j+d) % h):
                    compatible.append(d)
            if compatible:
                t = gcd(h, *compatible)
                whole = (a[compatible[0]], *word)
                require(t > 1 and whole[t:]+whole[:t] == whole, (h, compatible, whole))
                filled += 1
    print(f"Period filling. {tests} comparisons and {filled} nontrivial fillings.")


def progression():
    checked = retained = 0
    for r in range(3, 15):
        M = r//2
        for h in range(2, M+1):
            if not r % h:
                continue
            for tail in product((0, 1), repeat=r-1):
                marks = {0, *(j for j, a in enumerate(tail, 1) if a)}
                checked += 1
                if any(min(abs(a-b), r-abs(a-b)) % h for a, b in combinations(marks, 2)):
                    continue
                retained += 1
                k = M//h
                starts = [i for i in marks
                          if all((i+j*h) % r in marks for j in range(k+1))]
                require(len(starts) <= 1, (r, h, marks))
                if starts:
                    require(len(marks) == k+1, (r, h, marks, starts))
    print(f"Selected positions. {retained} restricted progressions among {checked} marked sets.")


def signed_counts():
    # At ordered real sites, choose interlacing poles and zeros of each
    # diagonal Stieltjes function. Their residues at poles are positive.
    sites = range(8)
    rows = []
    for size in (1, 3, 5, 7):
        for chosen in combinations(sites, size):
            poles, zeros = chosen[::2], chosen[1::2]
            for b in poles:
                require(prod(b-z for z in zeros)*prod(b-a for a in poles if a != b) > 0,
                        (b, poles, zeros))
            rows.append([int(j in zeros)-int(j in poles) for j in sites])
    double = 0
    for a, b in product(rows, repeat=2):
        orders = [x-y for x, y in zip(a, b)]
        double += any(abs(w) == 2 for w in orders)
        require(all(abs(sum(orders[j:])) <= 1 for j in range(len(orders)+1)), orders)
    print(f"Signed cuts. {len(rows)**2} rational ratios, "
          f"including {double} with a double zero or pole.")


if __name__ == "__main__":
    modular_words()
    merge_counts()
    thinning()
    gaps()
    progression()
    signed_counts()
