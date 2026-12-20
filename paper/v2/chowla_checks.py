"""Numerical checks for "Chowla Correlations: the One-Half Bound,
T(2,3,4)-Quadrant Forms and a Barrier for Polynomials" (version 2).

Run:  python3 chowla_checks.py      (needs numpy; about one minute)

Checks
  1. Theorem tq4: c({0,1,2,3}) = 1/27 (exact Fourier sum and Monte Carlo),
     c({0,h}) = 0, dilation invariance c(2H) = c(H).
  2. Theorem tq4half: E Y0Y1Y2Y3 = 1/2, pair and triple correlations 0.
  3. Proposition trunc: local factors c_p = (p-5)/(p+1) (exact, mod p^K),
     and the triple correlation of lambda_{<=5} is 0.
  4. Theorem barrier: a random sign sequence altered to be 1 on n^2+1
     keeps small linear correlations while its average on n^2+1 is 1.
  5. Proposition norate: the block construction gives two-point averages
     >= eps(X) at the block ends.
Monte Carlo and finite-range checks illustrate the statements; the proofs
are in the paper.
"""
import math
import numpy as np

rng = np.random.default_rng(20261220)
ok = True


def check(name, cond, info=""):
    global ok
    ok &= bool(cond)
    print(("PASS " if cond else "FAIL ") + name + (" : " + info if info else ""))


# 1. Theorem tq4 -----------------------------------------------------------
# |s^(k)| = 2/(pi |k|) for odd k; c = (1/9) sum |s^(k)|^4
fourier = sum((2 / (math.pi * k)) ** 4 for k in range(1, 200001, 2)) * 2 / 9
check("tq4 exact Fourier value 1/27", abs(fourier - 1 / 27) < 1e-12, f"{fourier:.12f}")
M = 4_000_000
a, b, g = rng.random((3, M))
s = lambda x: np.sign(np.cos(2 * np.pi * x))
X = lambda n: s(a * n * n + b * n + g)
c4 = np.mean(X(0) * X(1) * X(2) * X(3))
c4d = np.mean(X(0) * X(2) * X(4) * X(6))
c2 = max(abs(np.mean(X(0) * X(h))) for h in range(1, 6))
tol = 5 / math.sqrt(M)
check("tq4 Monte Carlo c(0,1,2,3)", abs(c4 - 1 / 27) < tol, f"{c4:.5f}")
check("tq4 dilation c(0,2,4,6)", abs(c4d - 1 / 27) < tol, f"{c4d:.5f}")
check("tq4 pair correlations", c2 < tol, f"max {c2:.5f}")

# 2. Theorem tq4half -------------------------------------------------------
R, T = 200_000, 40
theta = rng.integers(0, 4, R)
pis = rng.choice([1, 3], (R, T // 4 + 4))
Z = np.ones((R, T + 16))
for j in range(T // 4 + 4):
    pos = 4 * j + theta + pis[:, j]
    m = pos < T + 16
    Z[np.where(m)[0], pos[m]] = -1
off = 8
Y = np.zeros((R, T))
Y[:, :3] = rng.choice([-1, 1], (R, 3))
for n in range(T - 3):
    Y[:, n + 3] = Z[:, n + off] * Y[:, n] * Y[:, n + 1] * Y[:, n + 2]
tol = 5 / math.sqrt(R)
for st in (0, 7, 20):
    e4 = np.mean(Y[:, st] * Y[:, st + 1] * Y[:, st + 2] * Y[:, st + 3])
    pr = max(abs(np.mean(Y[:, st] * Y[:, st + h])) for h in range(1, 12))
    tr = max(abs(np.mean(Y[:, st] * Y[:, st + h1] * Y[:, st + h2]))
             for h1 in range(1, 6) for h2 in range(h1 + 1, 8))
    check(f"tq4half start {st}: E Y0Y1Y2Y3 = 1/2", abs(e4 - 0.5) < tol, f"{e4:.4f}")
    check(f"tq4half start {st}: pairs and triples 0", max(pr, tr) < tol,
          f"max {max(pr, tr):.4f}")

# 3. Proposition trunc -----------------------------------------------------
def v(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


for p in (3, 5, 7, 11):
    K = 4 if p < 11 else 3
    q = p ** K
    tot = 0
    for n in range(q):
        e = sum(min(v(n + i, p) if (n + i) % q else K, K) for i in range(3))
        tot += (-1) ** e
    cpk = tot / q
    target = (p - 5) / (p + 1)
    check(f"trunc local factor p={p}", abs(cpk - target) <= 6 * p ** (-K) + 1e-12,
          f"{cpk:.6f} vs {target:.6f}")
N = 2_000_000
lam5 = np.ones(N + 3)
idx = np.arange(N + 3)
for p in (2, 3, 5):
    pk = p
    while pk < N + 3:
        lam5[(idx % pk == 0) & (idx > 0)] *= -1
        pk *= p
avg = np.mean(lam5[1:N + 1] * lam5[2:N + 2] * lam5[3:N + 3])
check("trunc triple correlation of lambda_<=5", abs(avg) < 2e-3, f"{avg:.5f}")

# 4. Theorem barrier ---------------------------------------------------------
N = 4_000_000
xi = rng.choice([-1, 1], 3 * N + 10)
x = xi.copy()
n = np.arange(1, int(math.isqrt(3 * N)) + 2)
vals = n * n + 1
x[vals[vals < len(x)]] = 1
nn = np.arange(1, N + 1)
forms = [[(1, 0), (1, 1)], [(1, 0), (1, 1), (1, 2)], [(1, 0), (2, 1)],
         [(2, 1), (3, 2), (1, 5)], [(1, 0), (1, 1), (1, 2), (1, 3)]]
worst = 0
for F in forms:
    prod = np.ones(N)
    for (aa, bb) in F:
        prod *= x[aa * nn + bb]
    for q, r in ((1, 0), (3, 1), (4, 2)):
        sel = (nn % q) == r
        worst = max(worst, abs(prod[sel].sum()) / N)
check("barrier: linear correlations small", worst < 3e-3, f"max {worst:.5f}")
pv = x[nn[: 1000] ** 2 + 1]
check("barrier: average on n^2+1 equals 1", pv.mean() == 1.0)

# 5. Proposition norate ----------------------------------------------------
Nmax = 3_000_000
eps = lambda X: max(1 / math.log(X), X ** -0.25)
xi = rng.choice([-1, 1], Nmax + 5)
x = xi.copy()
Ns, used = [], 0
Nj = 2000
while True:
    L = math.ceil(4 * eps(Nj) * Nj)
    if Nj + L + 2 > Nmax:
        break
    x[Nj + 1: Nj + L + 2] = 1
    Ns.append((Nj, L))
    used += L + 2
    Nj = max(10 * (Nj + L + 2), (len(Ns) + 1) * used)
cs = np.cumsum(x[1:Nmax] * x[2:Nmax + 1])
good = all(cs[Nj + L - 1] / (Nj + L) >= eps(Nj + L) for Nj, L in Ns)
check("norate: block ends exceed eps(X)", good and len(Ns) >= 2, f"{len(Ns)} blocks")

print("All checks passed." if ok else "Some checks FAILED.")
