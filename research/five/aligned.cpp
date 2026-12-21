// Alignment of compressed words. Enumerate the short word up to renaming.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
using namespace std;
using I = int64_t;
using H = __int128_t;
constexpr int L = 20;
using Vec = array<I, 3>;
int p, r, m, x[L], y[L], countY[4];
I total, kept;
bool plane;

I corr(int *w, int n, int k, I *v) {
    I z = 0;
    for (int i = 0; i < n; i++)
        z += v[w[i]] * v[w[(i + k) % n]];
    return z;
}

// For a nonexceptional phase the choice of origin in y is free. For the
// exceptional phase y[0] is the common zero of Y at the two exceptions.
// The P aligned slots determine the entire long word in both cases.
bool check() {
    int counts[4]{};
    for (int i = 0; i < p; i++) {
        x[i] = y[(i - m + r) % r];
        counts[x[i]]++;
    }
    I d[3];
    int k = -1, ns = 0;
    for (int i = 0; i < 3; i++) {
        d[i] = r * counts[i] - p * countY[i];
        if (d[i]) {
            k = i;
            ns++;
        }
    }
    if (!plane) {
        if (ns != 3)
            return false;
        // Mean equality fixes the ternary coordinate up to affine change.
        I v[3] = {0, d[2], -d[1]};
        if (d[1] * v[1] * v[1] + d[2] * v[2] * v[2] >= 0)
            return false;
        // Its integral lag averages are multiples of 1/g, also at lag zero.
        if ((I(countY[1]) * v[1] * v[1] + I(countY[2]) * v[2] * v[2]) % (r / gcd(p, r)))
            return false;
        for (int a = 1; a <= m; a++) {
            if (r * corr(x, p, a, v) != p * corr(y, r, a, v))
                return false;
        }
        return true;
    }
    // The exceptional X direction and a negative Y discrepancy require
    // a rank-two discrepancy, hence at least four changing letters.
    if (ns < 2)
        return false;
    // At even P both endpoints of the aligned interval must agree.
    if (!(p % 2) && x[0] != y[m % r])
        return false;
    // Eliminate the mean. The fourth symbol has Y = 0.
    I u[4]{}, v[4]{};
    int i = (k + 1) % 3, j = (k + 2) % 3;
    u[i] = d[k];
    u[k] = -d[i];
    v[j] = d[k];
    v[k] = -d[j];
    Vec base{};
    H sol[3]{};
    for (int t = 1; t <= m; t++) {
        Vec f{};
        for (int l = 0; l < p + r; l++) {
            int a = l < p ? x[l] : y[l - p], b = l < p ? x[(l + t) % p] : y[(l - p + t) % r];
            I co = l < p ? r : -p;
            f[0] += co * u[a] * u[b];
            f[1] += co * (u[a] * v[b] + v[a] * u[b]);
            f[2] += co * v[a] * v[b];
        }
        if (f == Vec{})
            continue;
        if (sol[0] || sol[2]) {
            if (f[0] * sol[0] + f[1] * sol[1] + f[2] * sol[2])
                return false;
            continue;
        }
        if (base == Vec{}) {
            base = f;
            continue;
        }
        // The first independent pair fixes the ratio (s^2 : st : t^2).
        H q[3];
        for (int a = 0; a < 3; a++)
            q[a] =
                H(f[(a + 1) % 3]) * base[(a + 2) % 3] - H(f[(a + 2) % 3]) * base[(a + 1) % 3];
        if (q[0] || q[1] || q[2]) {
            if (q[0] * q[2] != q[1] * q[1])
                return false;
            H first = q[0], second = q[0] ? q[1] : 1;
            for (int a = 0; a < 3; a++)
                for (int b = 0; b < a; b++)
                    if (first * (u[a] - u[b]) + second * (v[a] - v[b]) == 0)
                        return false;
            // Evaluate linearly in q, correcting for the projective sign.
            H variance = 0;
            for (int a = 0; a < 3; a++) {
                variance +=
                    d[a] * (u[a] * u[a] * q[0] + 2 * u[a] * v[a] * q[1] + v[a] * v[a] * q[2]);
            }
            if ((q[0] ? q[0] : q[2]) > 0 ? variance >= 0 : variance <= 0)
                return false;
            copy(q, q + 3, sol);
        }
    }
    if (sol[0] || sol[2] || base == Vec{})
        return true;
    // Only one independent equation. Check the real roots for collisions.
    H disc = H(base[1]) * base[1] - 4 * H(base[0]) * base[2];
    if (disc < 0)
        return false;
    I s0 = 0, t0 = 0;
    for (int a = 0; a < 3; a++)
        for (int b = 0; b < a; b++) {
            I s = v[a] - v[b], t = u[b] - u[a];
            if (!s && !t)
                return false;
            if (base[0] * s * s + base[1] * s * t + base[2] * t * t == 0) {
                if (disc == 0 || s0 * t != s * t0)
                    return false;
                s0 = s;
                t0 = t;
            }
        }
    return true;
}

// Canonical labels by first appearance. All three ordinary labels occur.
void rec(int j, int top) {
    if (r - j < 3 - top)
        return;
    if (j == r) {
        total++;
        if (check()) {
            kept++;
            if (kept < 6) {
                cerr << p << " " << r << " " << plane << " ";
                for (int i = 0; i < r; i++)
                    cerr << y[i];
                cerr << "\n";
            }
        }
        return;
    }
    for (int i = 0; i <= top && i < 3; i++) {
        countY[i]++;
        y[j] = i;
        rec(j + 1, max(top, i + 1));
        countY[i]--;
    }
}

int main() {
    bool unresolved = false;
    for (p = 5; p <= L; p++) {
        m = p / 2;
        for (r = m + 2; r < p; r++) {
            cout << p << " " << r;
            for (int t = 0; t < 2; t++) {
                plane = (t == 1);
                total = kept = 0;
                y[0] = 3;
                rec(t, 0);
                if (kept)
                    unresolved = true;
                cout << " " << total << " " << kept;
            }
            cout << endl;
        }
    }
    return unresolved ? 1 : 0;
}
