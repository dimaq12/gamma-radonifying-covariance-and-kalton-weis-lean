"""Floating-point checks of the statements in the paper.

Second moments of Gaussian sums in l^1_N are computed from closed formulas: for standard Gaussian
variables a, b with E|a|^2 = E|b|^2 = 1 and correlation r,
  E|a||b| = (2/pi) (sqrt(1 - r^2) + r arcsin r)            (real scalars),
  E|a||b| = (pi/4) 2F1(-1/2, -1/2; 1; |r|^2)               (complex scalars).
Moments of other orders and norms in l^infinity_N are computed for sums of two terms by quadrature
over the unit sphere, since the norms are homogeneous and invariant under scalars of modulus one.
No check is part of a proof.
"""
import json
import os

import numpy as np
from scipy.special import gamma, hyp2f1

rng = np.random.default_rng(20261222)
out = {}


def rand(shape, cplx):
    a = rng.standard_normal(shape)
    return a + 1j * rng.standard_normal(shape) if cplx else a


def l1_second_moment(x, cplx):
    """E || sum_i g_i x_i ||^2 in l^1; the rows of x are the vectors x_i."""
    gram = x.T @ x.conj()
    d = np.sqrt(np.maximum(np.diag(gram).real, 0))
    s = np.outer(d, d)
    r = np.divide(np.abs(gram), s, out=np.zeros_like(s), where=s > 0).clip(0, 1)
    h = np.pi / 4 * hyp2f1(-0.5, -0.5, 1, r**2) if cplx else 2 / np.pi * (
        np.sqrt(1 - r**2) + r * np.arcsin(r))
    np.fill_diagonal(h, 1)
    return float((s * h).sum())


# closed formulas against simulation
dev = 0.0
for cplx in (False, True):
    for _ in range(4):
        x = rand((4, 5), cplx)
        g = rand((400000, 4), cplx) / np.sqrt(2 if cplx else 1)
        mc = np.mean(np.abs(g @ x).sum(axis=1) ** 2)
        dev = max(dev, abs(mc / l1_second_moment(x, cplx) - 1))
out["closed_formula_vs_simulation_max_relative_deviation"] = round(dev, 4)

# sums of two terms: points g on the unit sphere of K^2, one for each scalar orbit, with weights
def sphere(cplx):
    if not cplx:
        t = (np.arange(4000) + 0.5) * np.pi / 4000
        return np.stack([np.cos(t), np.sin(t)], 1), np.full(4000, 1 / 4000)
    u = (np.arange(400) + 0.5) / 400
    ph = (np.arange(400) + 0.5) * 2 * np.pi / 400
    u, ph = (a.ravel() for a in np.meshgrid(u, ph))
    return np.stack([np.sqrt(u), np.sqrt(1 - u) * np.exp(1j * ph)], 1), np.full(u.size, 1 / u.size)


NODES = {c: sphere(c) for c in (False, True)}


def moment(x, p, order, cplx):
    """(E || g_1 x_1 + g_2 x_2 ||^p)^(1/p) in l^order, order = 1 or infinity."""
    g, w = NODES[cplx]
    a = np.abs(g @ x)
    h = a.sum(axis=1) if order == 1 else a.max(axis=1)
    # E (|g_1|^2 + |g_2|^2)^(p/2)
    radial = gamma(2 + p / 2) if cplx else 2 ** (p / 2) * gamma(1 + p / 2)
    return float((radial * (w @ h**p)) ** (1 / p))


dev = 0.0
for cplx in (False, True):
    for _ in range(20):
        x = rand((2, 4), cplx)
        dev = max(dev, abs(moment(x, 2, 1, cplx) / np.sqrt(l1_second_moment(x, cplx)) - 1))
out["quadrature_vs_closed_formula_max_relative_deviation"] = float(f"{dev:.1e}")
best = 0.0
for cplx in (False, True):
    for _ in range(100):
        x = rand((2, rng.integers(1, 6)), cplx)
        w = rand((2, 2), cplx)
        w /= np.linalg.norm(w, 2)
        best = max(best, max(moment(w @ x, p, o, cplx) / moment(x, p, o, cplx)
                             for p in (1, 2, 4) for o in (1, np.inf)))
assert best <= 1 + 1e-3
out["covariance_domination_two_terms_exponents_1_2_4_max_ratio"] = round(best, 4)

# unitary invariance and covariance domination in l^1_N
inv, dom, tight = 0.0, 0.0, 0.0
for cplx in (False, True):
    for _ in range(300):
        n, N = rng.integers(1, 7), rng.integers(1, 7)
        x = rand((n, N), cplx)
        q, _ = np.linalg.qr(rand((n, n), cplx))
        inv = max(inv, abs(l1_second_moment(q @ x, cplx) / l1_second_moment(x, cplx) - 1))
        w = rand((rng.integers(1, 7), n), cplx)
        w /= np.linalg.norm(w, 2)
        # S = T V: the vectors S e_i are the rows of w x, and |S* phi| <= |T* phi|
        dom = max(dom, l1_second_moment(w @ x, cplx) / l1_second_moment(x, cplx))
        # T with a kernel: S factors through the range of T* only
        p = np.diag((rng.random(n) < 0.5).astype(float))
        y = p @ x
        if np.abs(y).max() > 0:
            tight = max(tight, l1_second_moment(w @ y, cplx) / l1_second_moment(y, cplx))
out["unitary_invariance_max_relative_deviation"] = float(f"{inv:.1e}")
out["covariance_domination_max_ratio_of_squares_should_be_at_most_1"] = round(max(dom, tight), 6)

# diagonal operators with entries of modulus at most one on l^1_N; the bound sqrt(pi/2) (real) or
# 2/sqrt(pi) (complex) for second moments does not depend on N, but the constant one is not enough
mult = {}
for cplx, bound in ((False, np.sqrt(np.pi / 2)), (True, 2 / np.sqrt(np.pi))):
    best = 0.0
    for _ in range(3000):
        n, N = rng.integers(1, 7), rng.integers(1, 9)
        x = np.sign(rng.standard_normal((n, N))) if rng.random() < 0.5 else rand((n, N), cplx)
        t = np.sign(rng.standard_normal((n, N))) if rng.random() < 0.5 else rand((n, N), cplx)
        t = t / np.abs(t).max()
        best = max(best, l1_second_moment(t * x, cplx) / l1_second_moment(x, cplx))
    assert best <= bound**2
    mult["complex" if cplx else "real"] = {"largest_ratio_found": round(np.sqrt(best), 4),
                                           "bound": round(float(bound), 4)}
out["diagonal_operators_on_l1"] = mult

# trace duality between l^1 and l^infinity for sums of two terms
tr = 0.0
for cplx in (False, True):
    for _ in range(200):
        N = rng.integers(1, 6)
        x, f = rand((2, N), cplx), rand((2, N), cplx)
        if rng.random() < 0.5:
            f = np.sign(x.real) + 0 * x
        tr = max(tr, abs((x * f).sum()) / moment(x, 2, 1, cplx) / moment(f, 2, np.inf, cplx))
assert tr <= 1 + 1e-3
out["trace_duality_two_terms_max_ratio_should_be_at_most_1"] = round(tr, 4)

# pairing on Hilbert space: correct and incorrect order of the factors
good, bad = 0.0, {}
for _ in range(300):
    n, m = rng.integers(1, 6), rng.integers(1, 6)
    Q, F, P = (rand((m, n, n), True) for _ in range(3))
    F = F / np.array([np.linalg.norm(f, 2) for f in F])[:, None, None]
    MQ = np.sqrt(np.linalg.norm(sum(q.conj().T @ q for q in Q), 2))
    MP = np.sqrt(np.linalg.norm(sum(p @ p.conj().T for p in P), 2))
    S = sum(p @ f @ q for p, f, q in zip(P, F, Q))
    good = max(good, np.linalg.norm(S, 2) / (MQ * MP))
for n in (1, 4, 9, 16, 25):
    e = np.eye(n)
    S = sum(np.outer(e[0], e[k]) @ np.outer(e[k], e[k]) @ np.outer(e[k], e[k]) for k in range(n))
    bad[str(n)] = round(float(np.linalg.norm(S, 2)), 6)
out["pairing_max_ratio_should_be_at_most_1"] = round(float(good), 6)
out["pairing_in_wrong_order_norm_for_dimension_n"] = bad

# the symbol
dv, sup = 0.0, {}
for _ in range(100):
    n = rng.integers(1, 6)
    B = rand((n, n), True)
    A = B @ B.conj().T + 0.1 * np.eye(n) + (lambda C: C - C.conj().T)(rand((n, n), True))
    M = lambda t: 1j * t * np.linalg.inv(1j * t * np.eye(n) + A)
    xi, h = rng.uniform(0.5, 3), 1e-5
    dv = max(dv, np.abs(xi * (M(xi + h) - M(xi - h)) / (2 * h) - M(xi) @ (np.eye(n) - M(xi))).max())
out["symbol_derivative_max_deviation"] = float(f"{dv:.1e}")
xi = np.concatenate([-np.logspace(-4, 4, 400001)[::-1], np.logspace(-4, 4, 400001)])
for K in (1.0, 1.5, 2.0, 5.0, 20.0):
    best = 0.0
    c = 1 / K
    for s in (np.sqrt(1 - c * c), -np.sqrt(1 - c * c)):
        m = 1j * xi / (1j * xi + c + 1j * s)
        assert np.abs(m).max() <= K + 1e-9
        best = max(best, np.abs(m * (1 - m)).max())
    sup[str(K)] = {"computed": round(best, 6),
                   "K^2(1+sqrt(1-1/K^2))/2": round(K * K * (1 + np.sqrt(1 - c * c)) / 2, 6),
                   "K(1+K)": K * (1 + K)}
out["scalar_symbol_supremum"] = sup

# the triangular example on l^1_N
tri = {}
for N in (2, 4, 8, 16, 32):
    T = np.triu(np.ones((N, N)))
    Ti = np.linalg.inv(T)
    a = 4.0 ** np.arange(N)
    mat = lambda t: Ti @ np.diag(1j * t / (1j * t + a)) @ T
    norm = max(np.abs(mat(t)).sum(axis=0).max() for t in np.logspace(-3, np.log10(a[-1]) + 3, 4000))
    ys = np.array([mat(2 * a[k])[:, -1] for k in range(N)])
    tri[str(N)] = {
        "sup_operator_norm": round(float(norm), 4),
        "lower_bound_of_gamma_constant": round(np.sqrt(l1_second_moment(ys, True) / N), 4),
        "(3/5)sqrt(2/pi)sqrt(N)": round(0.6 * np.sqrt(2 / np.pi) * np.sqrt(N), 4)}
out["triangular_example"] = tri

path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "gamma_kalton_weis_verification.json")
with open(path, "w") as fh:
    json.dump(out, fh, indent=2)
    fh.write("\n")
print(json.dumps(out, indent=2))
