# -*- coding: utf-8 -*-
"""Numerically evaluate the frozen P3 expression for concrete k.

P3:  -n/64 <= sum_j ( sum_{s,t<H} (a_js - a_jt)(b_js - b_jt) ) / (2H)
with n = 2^k, H = 2^(k - k/4), B = 2^(k/4 - 3), p_js = n/2 + jH + s,
a_js = w(p_js), b_js = w(n - p_js), w(p) = log p if p prime else 0.

Per cell the double sum equals sum_s a_s b_s - (sum a)(sum b)/H (covariance).
We stream cell by cell (a-window above n/2, mirrored b-window below n/2).
"""
import math
import sys

import numpy as np


def sieve_interval(lo, hi):
    """Boolean array of primality for [lo, hi)."""
    lo = int(lo)
    hi = int(hi)
    m = hi - lo
    if m <= 0:
        return np.zeros(0, dtype=bool)
    seg = np.ones(m, dtype=bool)
    if lo <= 1:
        seg[: min(m, 2 - lo)] = False
    r = int(math.isqrt(hi - 1)) + 1
    base = np.ones(r, dtype=bool)
    base[:2] = False
    for i in range(2, int(math.isqrt(r - 1)) + 1):
        if base[i]:
            base[i * i :: i] = False
    for p in np.nonzero(base)[0]:
        p = int(p)
        start = max(p * p, ((lo + p - 1) // p) * p)
        if start < hi:
            seg[start - lo :: p] = False
    return seg


def logw(lo, hi):
    seg = sieve_interval(lo, hi)
    w = np.zeros(seg.size, dtype=np.float64)
    if seg.any():
        idx = np.nonzero(seg)[0]
        w[idx] = np.log((lo + idx).astype(np.float64))
    return w


def run(k):
    n = 1 << k
    H = 1 << (k - k // 4)
    B = 1 << (k // 4 - 3)
    half = n // 2
    total = 0.0
    mass = 0.0
    cells = []
    for j in range(B):
        a_lo = half + j * H
        # b_j t = w(n/2 - jH - t) for t = 0..H-1: indices (half-jH-H, half-jH]
        b_hi = half - j * H + 1
        b_lo = b_hi - H
        wa = logw(a_lo, a_lo + H)
        wb = logw(b_lo, b_hi)
        # b_j t = w(n - (n/2 + jH + t)) = w(n/2 - jH - t): index reversed in wb
        wb_rev = wb[::-1]
        sa = wa.sum()
        sb = wb_rev.sum()
        sab = float(np.dot(wa, wb_rev))
        cell = sab - sa * sb / H
        cells.append((j, sa, sb, sab, cell))
        total += cell
        mass += sab
    lhs = total / (2.0 * H)
    bound = -n / 64.0
    print(f"k={k:2d} n=2^{k} H={H:.3e} B={B} "
          f"total/(2H)={lhs:.6e} bound={bound:.6e} "
          f"slack={lhs - bound:.6e} ratio={lhs / bound:.4f}")
    print(f"     mass={mass:.6e} (mass/n={(mass / n):.6f}), "
          f"mean cell covariance={total / B:.4e} (H={H:.3e})")
    for j, sa, sb, sab, cell in cells[:4]:
        print(f"     cell {j}: Sa={sa:.4e} Sb={sb:.4e} Sab={sab:.4e} cov={cell:.4e}")
    return dict(k=k, lhs=lhs, bound=bound, mass=mass, cells=cells)


if __name__ == "__main__":
    ks = [int(x) for x in sys.argv[1:]] or [12, 16, 20, 24, 28]
    out = []
    for k in ks:
        out.append(run(k))
        sys.stdout.flush()
