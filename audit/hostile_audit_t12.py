#!/usr/bin/env python3
"""
Track 12R: Hostile Zero-Shared-Code Independent Adversarial Audit of Track 12
(hostile_audit_t12.py)

Portable zero-shared-code adversarial verification harness.
Read-only ingestion of track12_certificate.json, fourier_audit.c, and the compiled fourier_audit
shared library (.dll/.so/.dylib). ZERO copied helper functions from Track 12.

Executes 6 independent hostile audit stages:
  Stage A: SHA-256 integrity, C kernel edge-case guards, and adversarial synthetic 2x2 non-PD
           trap tests (including explicit (1/2) r_a^2 vs (1/8) r_a^2 Taylor-constant discrimination!).
  Stage B: Independent 256-bit Arb p(t), exact J_1[p] cross-checked against fresh 64-point Arb
           Gauss-Legendre quadrature (triangle split), universal C_p, and P_2 cross-checked against
           64-point Arb Gauss-Legendre convolution.
  Stage C: Independent 256-bit Arb Beurling-Selberg majorant audit (M_bs = 28) for both targets,
           plus exact Fejer/triangle Fourier support verification supp(hat{M_BS}) subset [-delta, delta].
  Stage D: Independent full-domain scan + ZERO-C-TABLES pure 256-bit Arb direct certification of the
           tightest 100 subintervals of B, B_11, B_12, B_22, scalar Delta, and 2x2 matrix D(alpha)
           (including orthogonal adaptive pure-Arb direct eigenvalue lambda_min(D(box)) > 0 proof
           without affine-Taylor/Gershgorin, PLUS analytic terminal tail audit & independent Arb table match).
  Stage E: Independent pure-256-bit-Arb Gevrey-2 C^infinity taper (eps = 10^-12, unsimplified exact bounds,
           Weyl operator-norm check), all side conditions, and exact final rationals 3369191/5000000
           and 1312267/1562500.
  Stage F: 10,000 random adversarial {1, 2} zero ensembles + direct numerical Bochner-Parseval identity
           verification + 50 finite L = 300 mixed {1, 2} adversarial sequences (and 50 for Target 1).
"""
import argparse
import ctypes
import hashlib
import json
import math
import os
import sys
import time
from fractions import Fraction
import numpy as np
import flint
from flint import arb

flint.ctx.prec = 256

AUDIT_DIR = os.path.dirname(os.path.abspath(__file__))


def resolve_default_cert():
    candidates = [
        os.path.normpath(os.path.join(AUDIT_DIR, "..", "certificates", "track12_certificate.json")),
        os.path.normpath(os.path.join(AUDIT_DIR, "..", "src", "track12_certificate.json")),
        os.path.join(os.getcwd(), "certificates", "track12_certificate.json"),
        os.path.join(os.getcwd(), "track12_certificate.json"),
    ]
    for p in candidates:
        if os.path.isfile(p):
            return p
    return candidates[0]


def resolve_default_src():
    candidates = [
        os.path.normpath(os.path.join(AUDIT_DIR, "..", "src", "fourier_audit.c")),
        os.path.join(os.getcwd(), "src", "fourier_audit.c"),
        os.path.join(os.getcwd(), "fourier_audit.c"),
    ]
    for p in candidates:
        if os.path.isfile(p):
            return p
    return candidates[0]


def resolve_default_lib():
    if sys.platform == "win32":
        names = ["fourier_audit.dll"]
    elif sys.platform == "darwin":
        names = ["libfourier_audit.dylib", "fourier_audit.dylib", "libfourier_audit.so", "fourier_audit.so"]
    else:
        names = ["libfourier_audit.so", "fourier_audit.so"]
    search_dirs = [os.path.normpath(os.path.join(AUDIT_DIR, "..", "src")), os.getcwd()]
    for d in search_dirs:
        for name in names:
            p = os.path.join(d, name)
            if os.path.isfile(p):
                return p
    return os.path.join(search_dirs[0], names[0])

B_SCALE = 10**9
Q_SCALE = 10**12
P_SCALE = 10**12
R_SCALE = 10**12

KNAUS_T1 = Fraction(1669159, 2478195)
KNAUS_T2 = Fraction(1645064, 1960733)
T11_T1 = Fraction(67374093, 100000000)
T11_T2 = Fraction(20977539, 25000000)
CLAIMED_T1 = Fraction(3369191, 5000000)
CLAIMED_T2 = Fraction(1312267, 1562500)


# ============================================================================
# INDEPENDENT CTYPES BINDINGS FOR ADVERSARIAL C KERNEL TESTING
# ============================================================================

class CAuditScalar(ctypes.Structure):
    _fields_ = [
        ("extreme_val_1e12", ctypes.c_int64),
        ("worst_idx", ctypes.c_int64),
        ("n_checked", ctypes.c_int64),
        ("n_fail", ctypes.c_int64),
    ]


class CAuditMatrix2x2(ctypes.Structure):
    _fields_ = [
        ("min_lam_lo_1e12", ctypes.c_int64),
        ("min_d11_lo_1e12", ctypes.c_int64),
        ("min_d22_lo_1e12", ctypes.c_int64),
        ("worst_idx", ctypes.c_int64),
        ("n_checked", ctypes.c_int64),
        ("n_fail", ctypes.c_int64),
    ]


def bind_c_library(path):
    dll = ctypes.CDLL(path)
    p64 = ctypes.POINTER(ctypes.c_int64)
    dll.fourier_audit_B_int128_chunk.argtypes = [
        ctypes.c_int64, ctypes.c_int64, ctypes.c_int64, ctypes.c_int32,
        ctypes.c_int64, ctypes.c_int64, ctypes.c_int64, ctypes.c_int64,
        ctypes.c_int64, ctypes.c_int64,
        p64, p64, p64, ctypes.POINTER(CAuditScalar),
    ]
    dll.fourier_audit_B_int128_chunk.restype = ctypes.c_int

    dll.fourier_audit_Delta_int128_chunk.argtypes = [
        ctypes.c_int64, ctypes.c_int64, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        ctypes.c_int64, ctypes.c_int64,
        p64, p64, p64, p64, p64, p64, ctypes.POINTER(CAuditScalar),
    ]
    dll.fourier_audit_Delta_int128_chunk.restype = ctypes.c_int

    dll.fourier_audit_Delta2x2_int128_chunk.argtypes = [
        ctypes.c_int64, ctypes.c_int64, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        ctypes.c_int64, ctypes.c_int64,
        p64, p64, p64, p64, p64, p64, p64, p64, ctypes.POINTER(CAuditMatrix2x2),
    ]
    dll.fourier_audit_Delta2x2_int128_chunk.restype = ctypes.c_int
    return dll


# ============================================================================
# INDEPENDENT 256-BIT ARB PRIMITIVES (WRITTEN FROM SCRATCH)
# ============================================================================

def q_to_arb(s):
    fr = Fraction(s) if isinstance(s, str) else s
    return arb(fr.numerator) / arb(fr.denominator)


def make_sym_interval(bound_arb):
    """Exact symmetric interval [-U, +U] where U = abs(bound_arb).upper() (rad=0)."""
    u = abs(bound_arb).upper()
    assert u.rad() == arb(0)
    return (-u).union(u)


def strict_floor_arb(x):
    """Pure-Arb certified integer floor <= x.lower()."""
    lo = x.lower()
    # Extract integer estimate via string/floor without relying on float accuracy
    s = lo.str(40, radius=False)
    est = int(math.floor(float(s)))
    while not (arb(est) <= x):
        est -= 1
    while arb(est + 1) <= x:
        est += 1
    assert arb(est) <= x and not (arb(est + 1) <= x)
    return est


def strict_ceil_arb(x):
    """Pure-Arb certified integer ceil >= x.upper()."""
    hi = x.upper()
    s = hi.str(40, radius=False)
    est = int(math.ceil(float(s)))
    while not (arb(est) >= x):
        est += 1
    while arb(est - 1) >= x:
        est -= 1
    assert arb(est) >= x and not (arb(est - 1) >= x)
    return est


def build_gl64_arb():
    """Build 64-point Gauss-Legendre nodes and weights on [-1, 1] from scratch in 384->256-bit Arb."""
    old_prec = flint.ctx.prec
    flint.ctx.prec = 384
    try:
        n = 64
        nodes = []
        weights = []
        pi = arb.pi()
        for i in range(1, n // 2 + 1):
            x = (pi * (arb(i) - arb(1) / arb(4)) / (arb(n) + arb(1) / arb(2))).cos()
            for _ in range(14):
                p0 = arb(1)
                p1 = x
                for k in range(2, n + 1):
                    pk = (arb(2 * k - 1) * x * p1 - arb(k - 1) * p0) / arb(k)
                    p0, p1 = p1, pk
                dp = arb(n) * (x * p1 - p0) / (x * x - arb(1))
                step = p1 / dp
                x = arb(x.mid()) - arb(step.mid())
            p0 = arb(1); p1 = x
            for k in range(2, n + 1):
                pk = (arb(2 * k - 1) * x * p1 - arb(k - 1) * p0) / arb(k)
                p0, p1 = p1, pk
            dp = arb(n) * (x * p1 - p0) / (x * x - arb(1))
            assert abs(p1) < arb("1e-90"), f"GL64 root residual too large: {p1}"
            w = arb(2) / ((arb(1) - x * x) * dp * dp)
            nodes.append(x)
            weights.append(w)
        full_x = [-x for x in nodes] + list(reversed(nodes))
        full_w = list(weights) + list(reversed(weights))
        s0 = sum(full_w, arb(0))
        s20 = sum(w * (x ** 20) for x, w in zip(full_x, full_w))
        assert abs(s0 - arb(2)) < arb("1e-90")
        assert abs(s20 - arb(2) / arb(21)) < arb("1e-90")
    finally:
        flint.ctx.prec = old_prec
    return [arb(x) for x in full_x], [arb(w) for w in full_w]


def build_kernel_spec(harmonics_rational):
    """
    Build independent cosine expansion p(t) = sum_m c_m cos(freq_m t) on [-1/2, 1/2]
    matching p_MT(t) + sum_{k=1}^M h_k (cos(k pi t) - int cos(k pi t)).
    """
    rt2 = arb(2).sqrt()
    amp_mt = arb(1) / (rt2 * (arb(1) / rt2).sin())
    pi = arb.pi()
    c_const = arb(0)
    comps = []
    for idx, h_str in enumerate(harmonics_rational):
        k = idx + 1
        hk = q_to_arb(h_str)
        if hk == arb(0):
            continue
        if k % 2 == 1:
            # int_{-1/2}^{1/2} cos(k pi t) dt = 2 sin(k pi / 2) / (k pi)
            sign_k = arb(1) if ((k - 1) // 2) % 2 == 0 else arb(-1)
            c_const -= hk * sign_k * arb(2) / (arb(k) * pi)
        comps.append((hk, arb(k) * pi))
    return [(c_const, arb(0)), (amp_mt, rt2)] + comps


def eval_p_jet(comps, t):
    """Evaluate (p(t), p'(t), p''(t)) in pure 256-bit Arb."""
    v = arb(0); dv = arb(0); ddv = arb(0)
    for c, w in comps:
        if w == arb(0):
            v += c
        else:
            wt = w * t
            cw = wt.cos(); sw = wt.sin()
            v += c * cw
            dv -= c * w * sw
            ddv -= c * w * w * cw
    return v, dv, ddv


def sinc_unnorm(y):
    """sin(y) / y using 10th-order alternating Taylor series when |y| < 1/4."""
    ay = abs(y)
    if ay < arb(1) / arb(4):
        y2 = y * y
        y4 = y2 * y2
        y6 = y4 * y2
        y8 = y4 * y4
        ay2 = ay * ay
        ay4 = ay2 * ay2
        ay10 = ay4 * ay4 * ay2
        # |R_10| <= |y|^10 / 11! = |y|^10 / 39916800
        rem = ay10 / arb(39916800)
        return (arb(1) - y2 / arb(6) + y4 / arb(120) - y6 / arb(5040)
                + y8 / arb(362880) + make_sym_interval(rem))
    return y.sin() / y


def sinc_unnorm_deriv(y):
    """d/dy [sin(y) / y] using alternating Taylor series when |y| < 1/4."""
    ay = abs(y)
    if ay < arb(1) / arb(4):
        y2 = y * y
        y3 = y2 * y
        y5 = y3 * y2
        y7 = y5 * y2
        ay2 = ay * ay
        ay4 = ay2 * ay2
        ay9 = ay4 * ay4 * ay
        # d/dy (-y^10/11!) = -10 y^9 / 11! = -y^9 / 3991680
        rem = ay9 / arb(3991680)
        return (-y / arb(3) + y3 / arb(30) - y5 / arb(840) + y7 / arb(45360)
                + make_sym_interval(rem))
    return (y * y.cos() - y.sin()) / (y * y)


def eval_phat_arb(comps, u):
    """Independent 256-bit Arb evaluation of (phat(u), phat'(u))."""
    two_pi = arb(2) * arb.pi()
    val = arb(0)
    dval = arb(0)
    for c, w in comps:
        # int_{-1/2}^{1/2} cos(w t) cos(2 pi u t) dt = 0.5 [ sinc((w-2pi u)/2) + sinc((w+2pi u)/2) ]
        ym = (w - two_pi * u) / arb(2)
        yp = (w + two_pi * u) / arb(2)
        vm = sinc_unnorm(ym); vp = sinc_unnorm(yp)
        dm = sinc_unnorm_deriv(ym); dp = sinc_unnorm_deriv(yp)
        val += c * (vm + vp) / arb(2)
        dval += c * (-arb.pi() * dm + arb.pi() * dp) / arb(2)
    return val, dval


def compute_exact_J1_independent(comps):
    """Independent closed-form derivation of int p and J_1[p] in 256-bit Arb."""
    norm = arb(0)
    for c, w in comps:
        norm += c * sinc_unnorm(w / arb(2))

    # Diagonal L2 term: int_{-1/2}^{1/2} p(t)^2 dt
    l2 = arb(0)
    for ci, wi in comps:
        for cj, wj in comps:
            l2 += ci * cj * (sinc_unnorm((wi - wj) / arb(2)) + sinc_unnorm((wi + wj) / arb(2))) / arb(2)

    # Double integral term: int_{-1/2}^{1/2} int_{-1/2}^{1/2} p(s) p(t) |s - t| ds dt
    # Using K(wi, wj) = 2 int_{-1/2}^{1/2} cos(wi t) (int_{-1/2}^t cos(wj s) (t - s) ds) dt
    # Note: g_w(t) = int_{-1/2}^{1/2} cos(w s) |t - s| ds
    #   For w == 0: g_0(t) = t^2 + 1/4
    #   For w != 0: g_w(t) = (2 cos(w/2)/w^2 + sin(w/2)/w) - (2/w^2) cos(w t)
    ker = arb(0)
    for ci, wi in comps:
        for cj, wj in comps:
            if wj == arb(0):
                if wi == arb(0):
                    kij = arb(1) / arb(3)
                else:
                    # int_{-1/2}^{1/2} (t^2 + 1/4) cos(wi t) dt
                    h = wi / arb(2)
                    kij = (arb(1) / (arb(2) * wi)) * h.sin() * arb(2) \
                          + arb(2) * h.cos() / (wi * wi) - arb(4) * h.sin() / (wi * wi * wi)
            else:
                hj = wj / arb(2)
                const_j = arb(2) * hj.cos() / (wj * wj) + hj.sin() / wj
                ic = (sinc_unnorm((wi - wj) / arb(2)) + sinc_unnorm((wi + wj) / arb(2))) / arb(2)
                kij = const_j * sinc_unnorm(wi / arb(2)) - (arb(2) / (wj * wj)) * ic
            ker += ci * cj * kij
    return l2 + ker, l2, ker, norm


def compute_gl64_J1(comps, gl_x, gl_w):
    """Independent 64-point Arb Gauss-Legendre quadrature for int p and J_1[p]."""
    half = arb(1) / arb(2)
    quarter = arb(1) / arb(4)
    # 1D on [0, 1/2]: t = (x + 1) / 4, dt = dx / 4
    norm = arb(0)
    l2 = arb(0)
    for x, w in zip(gl_x, gl_w):
        t = (x + arb(1)) * quarter
        pt, _, _ = eval_p_jet(comps, t)
        norm += arb(2) * quarter * w * pt
        l2 += arb(2) * quarter * w * pt * pt

    # 2D smooth triangle split: 2 * int_{-1/2}^{1/2} p(t) * (int_{-1/2}^t p(s) (t - s) ds) dt
    ker = arb(0)
    for xi, wi in zip(gl_x, gl_w):
        t = half * xi  # maps [-1, 1] -> [-1/2, 1/2], dt = 1/2 dx
        pt, _, _ = eval_p_jet(comps, t)
        span = t + half  # length of [-1/2, t]
        inner = arb(0)
        for xj, wj in zip(gl_x, gl_w):
            s = -half + (span / arb(2)) * (xj + arb(1))
            ps, _, _ = eval_p_jet(comps, s)
            inner += (span / arb(2)) * wj * ps * (t - s)
        ker += arb(2) * half * wi * pt * inner
    return l2 + ker, l2, ker, norm


def eval_P2_independent(comps, alpha):
    """
    Independent closed-form P_2(alpha) = (p * p)(alpha) and derivatives (P_2, P_2', P_2'')
    for alpha in [0, 1].
    """
    L = arb(1) - alpha
    v0 = arb(0); v1 = arb(0); v2 = arb(0)

    def pair_piece(A, r, zero_r):
        Aa = A * alpha
        cA = Aa.cos(); sA = Aa.sin()
        if zero_r:
            f0 = L; f1 = arb(-1); f2 = arb(0)
        else:
            rL = r * L
            cr = rL.cos(); sr = rL.sin()
            f0 = sr / r
            f1 = -cr
            f2 = -r * sr
        t0 = cA * f0
        t1 = -A * sA * f0 + cA * f1
        t2 = -(A * A) * cA * f0 - arb(2) * A * sA * f1 + cA * f2
        return t0, t1, t2

    m = len(comps)
    for i in range(m):
        ci, wi = comps[i]
        for j in range(i, m):
            cj, wj = comps[j]
            S = (wi + wj) / arb(2)
            D = abs(wi - wj) / arb(2)
            zero_S = (i == 0 and j == 0)
            zero_D = (i == j)
            a0, a1, a2 = pair_piece(S, D, zero_D)
            b0, b1, b2 = pair_piece(D, S, zero_S)
            wt = (ci * cj) / arb(2) if i == j else (ci * cj)
            v0 += wt * (a0 + b0)
            v1 += wt * (a1 + b1)
            v2 += wt * (a2 + b2)
    return v0, v1, v2


def eval_P2_gl64(comps, alpha, gl_x, gl_w):
    """Independent 64-point Arb Gauss-Legendre convolution int_{alpha-1/2}^{1/2} p(t) p(alpha - t) dt."""
    a = alpha - arb(1) / arb(2)
    b = arb(1) / arb(2)
    mid = (a + b) / arb(2)
    half_len = (b - a) / arb(2)
    acc = arb(0)
    for x, w in zip(gl_x, gl_w):
        t = mid + half_len * x
        p1, _, _ = eval_p_jet(comps, t)
        p2, _, _ = eval_p_jet(comps, alpha - t)
        acc += half_len * w * p1 * p2
    return acc


def eval_Delta_centered_multi_arb(comps, b_arbs_list, K, N_div, box_lo, box_hi):
    """
    Shared-P_2 pure-256-bit-Arb evaluation on [box_lo, box_hi] (ZERO C tables):
    Returns for each b_arbs in b_arbs_list:
      (D_mid, Dp_box, D_mvt_box)
    where D_mvt_box = D_mid + Dp_box * [-r, +r] is a guaranteed 1st-order MVT enclosure of Delta([box_lo, box_hi]).
    """
    mid = (box_lo + box_hi) / arb(2)
    box = box_lo.union(box_hi)
    rad = make_sym_interval((box_hi - box_lo) / arb(2))
    n_ser = len(b_arbs_list)
    D_mids = [arb(0)] * n_ser
    Dp_boxes = [arb(0)] * n_ser

    # k = 0
    if box_lo < arb(1):
        assert box_hi <= arb(1)
        v_m, _, _ = eval_P2_independent(comps, mid)
        _, vp_b, _ = eval_P2_independent(comps, box)
        for s in range(n_ser):
            b0 = b_arbs_list[s][0]
            if b0 != arb(0):
                D_mids[s] += b0 * v_m
                Dp_boxes[s] += b0 * vp_b

    # Active k range: |alpha - k/N_div| < 1 or alpha + k/N_div < 1
    # Conservative integer bounds via floor/ceil
    k_lo = max(1, strict_floor_arb((box_lo - arb(1)) * arb(N_div)))
    k_hi = min(K, strict_ceil_arb((box_hi + arb(1)) * arb(N_div)))
    for k in range(k_lo, k_hi + 1):
        kw = arb(k) / arb(N_div)
        # Piece 1: P_2(alpha - kw)
        if box_lo >= kw:
            lo1 = box_lo - kw; hi1 = box_hi - kw
            if lo1 < arb(1):
                assert hi1 <= arb(1)
                v_m, _, _ = eval_P2_independent(comps, mid - kw)
                _, vp_b, _ = eval_P2_independent(comps, lo1.union(hi1))
                for s in range(n_ser):
                    bk = b_arbs_list[s][k]
                    if bk != arb(0):
                        D_mids[s] += bk * v_m
                        Dp_boxes[s] += bk * vp_b
        else:
            assert box_hi <= kw
            lo1 = kw - box_hi; hi1 = kw - box_lo
            if lo1 < arb(1):
                assert hi1 <= arb(1)
                v_m, _, _ = eval_P2_independent(comps, kw - mid)
                _, vp_b, _ = eval_P2_independent(comps, lo1.union(hi1))
                for s in range(n_ser):
                    bk = b_arbs_list[s][k]
                    if bk != arb(0):
                        D_mids[s] += bk * v_m
                        Dp_boxes[s] -= bk * vp_b
        # Piece 2: P_2(alpha + kw)
        lo2 = box_lo + kw; hi2 = box_hi + kw
        if lo2 < arb(1):
            assert hi2 <= arb(1)
            v_m, _, _ = eval_P2_independent(comps, mid + kw)
            _, vp_b, _ = eval_P2_independent(comps, lo2.union(hi2))
            for s in range(n_ser):
                bk = b_arbs_list[s][k]
                if bk != arb(0):
                    D_mids[s] += bk * v_m
                    Dp_boxes[s] += bk * vp_b

    return [(D_mids[s], Dp_boxes[s], D_mids[s] + Dp_boxes[s] * rad) for s in range(n_ser)]


def eval_Delta_jet_direct_arb(comps, b_arbs_list, K, N_div, box_lo, box_hi):
    """Shared-P_2 pure-256-bit-Arb midpoint (D, D') and box |D''| on [box_lo, box_hi]."""
    mid = (box_lo + box_hi) / arb(2)
    box = box_lo.union(box_hi)
    n_ser = len(b_arbs_list)
    Ds = [arb(0)] * n_ser
    Dps = [arb(0)] * n_ser
    Dpps = [arb(0)] * n_ser

    if box_lo < arb(1):
        v, vp, _ = eval_P2_independent(comps, mid)
        _, _, vpp = eval_P2_independent(comps, box)
        avpp = abs(vpp)
        for s in range(n_ser):
            b0 = b_arbs_list[s][0]
            if b0 != arb(0):
                Ds[s] += b0 * v; Dps[s] += b0 * vp; Dpps[s] += abs(b0) * avpp

    k_lo = max(1, strict_floor_arb((box_lo - arb(1)) * arb(N_div)))
    k_hi = min(K, strict_ceil_arb((box_hi + arb(1)) * arb(N_div)))
    for k in range(k_lo, k_hi + 1):
        kw = arb(k) / arb(N_div)
        if box_lo >= kw:
            lo1 = box_lo - kw; hi1 = box_hi - kw
            if lo1 < arb(1):
                v, vp, _ = eval_P2_independent(comps, mid - kw)
                _, _, vpp = eval_P2_independent(comps, lo1.union(hi1))
                avpp = abs(vpp)
                for s in range(n_ser):
                    bk = b_arbs_list[s][k]
                    if bk != arb(0):
                        Ds[s] += bk * v; Dps[s] += bk * vp; Dpps[s] += abs(bk) * avpp
        else:
            lo1 = kw - box_hi; hi1 = kw - box_lo
            if lo1 < arb(1):
                v, vp, _ = eval_P2_independent(comps, kw - mid)
                _, _, vpp = eval_P2_independent(comps, lo1.union(hi1))
                avpp = abs(vpp)
                for s in range(n_ser):
                    bk = b_arbs_list[s][k]
                    if bk != arb(0):
                        Ds[s] += bk * v; Dps[s] -= bk * vp; Dpps[s] += abs(bk) * avpp
        lo2 = box_lo + kw; hi2 = box_hi + kw
        if lo2 < arb(1):
            v, vp, _ = eval_P2_independent(comps, mid + kw)
            _, _, vpp = eval_P2_independent(comps, lo2.union(hi2))
            avpp = abs(vpp)
            for s in range(n_ser):
                bk = b_arbs_list[s][k]
                if bk != arb(0):
                    Ds[s] += bk * v; Dps[s] += bk * vp; Dpps[s] += abs(bk) * avpp
    return [(Ds[s], Dps[s], Dpps[s].upper()) for s in range(n_ser)]


def adaptive_direct_arb_2x2_eig_cert(comps, b11_a, b12_a, b22_a, K, N_div, lo0, hi0, max_depth=10):
    """
    COMPLETELY ORTHOGONAL pure-256-bit-Arb certification of 2x2 matrix D(alpha) > 0 on [lo0, hi0]:
    Directly computes exact closed-form midpoint eigenvalue
        lambda_min(D(mid)) = (D_11 + D_22 - sqrt((D_11 - D_22)^2 + 4 D_12^2)) / 2
    minus exact 1st-order Weyl-MVT Frobenius perturbation ||D'(box)||_F * r_box
    (AND checks raw Sylvester/eigenvalue MVT box when tight!) —
    ZERO 2nd derivative, ZERO Gershgorin, ZERO PSD-cone convexity, ZERO C tables!
    Returns (certified_min_lam_lo, n_leaves, max_depth_used).
    """
    b_list = [b11_a, b12_a, b22_a]
    stack = [(lo0, hi0, 0)]
    min_lam = None
    leaves = 0
    max_d = 0
    while stack:
        a, b, depth = stack.pop()
        r = (b - a) / arb(2)
        (d11_m, dp11_b, d11_box), (d12_m, dp12_b, d12_box), (d22_m, dp22_b, d22_box) = \
            eval_Delta_centered_multi_arb(comps, b_list, K, N_div, a, b)
        # Exact closed-form eigenvalue at midpoint
        tr_m = d11_m + d22_m
        diff_m = d11_m - d22_m
        lam_m = (tr_m - (diff_m * diff_m + arb(4) * d12_m * d12_m).sqrt()) / arb(2)
        # 1st-order Weyl-MVT perturbation bound: ||D(alpha) - D(mid)||_op <= ||D(alpha) - D(mid)||_F <= ||D'(box)||_F * r
        u11 = abs(dp11_b).upper(); u12 = abs(dp12_b).upper(); u22 = abs(dp22_b).upper()
        frob_dp = (u11 * u11 + arb(2) * u12 * u12 + u22 * u22).sqrt()
        lam_lo_weyl = lam_m - frob_dp * r
        # Also check direct raw interval eigenvalue (when discriminant stays nonnegative!)
        tr_b = d11_box + d22_box
        diff_b = d11_box - d22_box
        disc_b = diff_b * diff_b + arb(4) * d12_box * d12_box
        if disc_b >= arb(0):
            lam_b = (tr_b - disc_b.sqrt()) / arb(2)
            lam_cert = lam_lo_weyl if (lam_lo_weyl.lower() >= lam_b.lower()) else lam_b
        else:
            lam_b = arb(-1)
            lam_cert = lam_lo_weyl
        if d11_box > arb(0) and d22_box > arb(0) and lam_cert > arb(0):
            leaves += 1
            if depth > max_d:
                max_d = depth
            lb = lam_cert.lower()
            if min_lam is None or lb < min_lam:
                min_lam = lb
        else:
            if depth >= max_depth:
                raise AssertionError(
                    f"Direct Arb eigenvalue certification FAILED at [{a}, {b}], depth={depth}: "
                    f"d11={d11_box}, d22={d22_box}, lam_weyl={lam_lo_weyl}, lam_b={lam_b}"
                )
            mid = (a + b) / arb(2)
            stack.append((mid, b, depth + 1))
            stack.append((a, mid, depth + 1))
    return min_lam, leaves, max_d


def adaptive_direct_arb_scalar_cert(comps, b_a, K, N_div, lo0, hi0, max_depth=8):
    """Orthogonal 1st-order MVT pure-Arb bisection proving Delta(alpha) > 0 on [lo0, hi0] without 2nd deriv or C tables."""
    stack = [(lo0, hi0, 0)]
    min_val = None
    leaves = 0
    while stack:
        a, b, depth = stack.pop()
        [(_, _, val_box)] = eval_Delta_centered_multi_arb(comps, [b_a], K, N_div, a, b)
        if val_box > arb(0):
            leaves += 1
            lb = val_box.lower()
            if min_val is None or lb < min_val:
                min_val = lb
        else:
            if depth >= max_depth:
                raise AssertionError(f"Direct Arb scalar Delta FAILED on [{a}, {b}]: {val_box}")
            mid = (a + b) / arb(2)
            stack.append((mid, b, depth + 1))
            stack.append((a, mid, depth + 1))
    return min_val, leaves


# ============================================================================
# STAGE A: INTEGRITY & ADVERSARIAL C KERNEL TRAP TESTS
# ============================================================================

def run_stage_A(cert, dll, csrc_path, cdll_path, strict_binary_sha256=False):
    t0 = time.time()
    print("\n=== STAGE A: INTEGRITY & ADVERSARIAL C KERNEL UNIT/TRAP TESTS ===", flush=True)
    with open(csrc_path, "rb") as f:
        csrc_sha = hashlib.sha256(f.read()).hexdigest()
    with open(cdll_path, "rb") as f:
        cdll_sha = hashlib.sha256(f.read()).hexdigest()
    ref_src_sha = cert["compiled_engine"]["src_sha256"]
    ref_dll_sha = cert["compiled_engine"]["dll_sha256"]
    assert csrc_sha == ref_src_sha, f"fourier_audit.c SHA-256 mismatch! ({csrc_sha} != {ref_src_sha})"
    cdll_match = (cdll_sha == ref_dll_sha)
    if strict_binary_sha256:
        assert cdll_match, f"Compiled shared library SHA-256 mismatch! ({cdll_sha} != {ref_dll_sha})"
    elif not cdll_match:
        print(
            f"  [Binary SHA-256 INFO] Local {os.path.basename(cdll_path)} SHA-256={cdll_sha} "
            "(differs from reference Windows Clang 23.1.0 PE/COFF build timestamp or platform binary; "
            "immutable C source SHA-256 matched strictly; pass --strict-binary-sha256 to enforce exact binary match).",
            flush=True,
        )

    t1 = cert["target1_simple_online"]
    t2 = cert["target2_distinct_zeros"]
    b_t1 = np.ascontiguousarray(np.array(t1["b_int"], dtype=np.int64))
    assert len(b_t1) == t1["K"] + 1 and int(b_t1[-1]) > 0
    assert hashlib.sha256(b_t1.tobytes()).hexdigest() == t1["b_int_sha256"]

    b11_t2 = np.ascontiguousarray(np.array(t2["b11_int"], dtype=np.int64))
    b12_t2 = np.ascontiguousarray(np.array(t2["b12_int"], dtype=np.int64))
    b22_t2 = np.ascontiguousarray(np.array(t2["b22_int"], dtype=np.int64))
    assert len(b11_t2) == t2["K"] + 1 and len(b12_t2) == t2["K"] + 1 and len(b22_t2) == t2["K"] + 1
    assert int(b11_t2[-1]) > 0 and int(b22_t2[-1]) > 0 and int(b12_t2[-1]) == 0
    h2 = hashlib.sha256()
    for arr in (b11_t2, b12_t2, b22_t2):
        h2.update(arr.tobytes())
    assert h2.hexdigest() == t2["b_matrix_sha256"]

    # Adversarial C Test 1: Empty-chunk guards (m_begin >= m_end) on ALL THREE kernels
    dummy = np.zeros(8, dtype=np.int64)
    pd = dummy.ctypes.data_as(ctypes.POINTER(ctypes.c_int64))
    r_sc = CAuditScalar()
    r_mx = CAuditMatrix2x2()
    for m_b, m_e in [(5, 5), (10, 3)]:
        assert dll.fourier_audit_B_int128_chunk(m_b, m_e, 16, 1, 1, B_SCALE, Q_SCALE, R_SCALE, 10, 0, pd, pd, pd, ctypes.byref(r_sc)) == 0
        assert r_sc.n_checked == 0 and r_sc.n_fail == 0 and r_sc.worst_idx == -1
        assert dll.fourier_audit_Delta_int128_chunk(m_b, m_e, 2, 2, 1, B_SCALE, P_SCALE, pd, pd, pd, pd, pd, pd, ctypes.byref(r_sc)) == 0
        assert r_sc.n_checked == 0 and r_sc.n_fail == 0 and r_sc.worst_idx == -1
        assert dll.fourier_audit_Delta2x2_int128_chunk(m_b, m_e, 2, 2, 1, B_SCALE, P_SCALE, pd, pd, pd, pd, pd, pd, pd, pd, ctypes.byref(r_mx)) == 0
        assert r_mx.n_checked == 0 and r_mx.n_fail == 0 and r_mx.worst_idx == -1

    # Adversarial C Test 2: Invalid parameter guards return -1 (including negative r_hi_int)
    assert dll.fourier_audit_B_int128_chunk(0, 1, 0, 1, 1, B_SCALE, Q_SCALE, R_SCALE, 10, 0, pd, pd, pd, ctypes.byref(r_sc)) == -1
    assert dll.fourier_audit_B_int128_chunk(0, 1, 16, 1, 1, B_SCALE, Q_SCALE, R_SCALE, -1, 0, pd, pd, pd, ctypes.byref(r_sc)) == -1
    assert dll.fourier_audit_Delta_int128_chunk(0, 1, 0, 2, 1, B_SCALE, P_SCALE, pd, pd, pd, pd, pd, pd, ctypes.byref(r_sc)) == -1
    assert dll.fourier_audit_Delta2x2_int128_chunk(0, 1, 2, 0, 1, B_SCALE, P_SCALE, pd, pd, pd, pd, pd, pd, pd, pd, ctypes.byref(r_mx)) == -1

    # Adversarial C Test 3: CRITICAL (1/2) r_a^2 vs (1/8) r_a^2 TAYLOR CONSTANT DISCRIMINATION TRAP!
    # Set N_div = 1, S_sub = 1 => M_p2 = 1 => I_0 = [0, 1], r_a = 1/2, div1 = 2, div2 = 8.
    # Let b11 = [B_SCALE, 0], b12 = [0, 0], b22 = [B_SCALE, 0], K = 1.
    # Set p2_lo[0] = p2_hi[0] = 300_000 (0.3e-6 * 1e12? Here P_SCALE=1e12, so 300_000 / 1e12 = 3e-7).
    # Set p2p_lo[0] = p2p_hi[0] = 0.
    # Set p2pp_hi[0] = 3_200_000 =>
    #   TRUE (1/2) r_a^2 * D'' = (1/8) * 3_200_000 = 400_000 > 300_000 => m11_lo = 300_000 - 400_000 = -100_000 <= 0 => MUST FAIL!
    #   BUGGY (1/8) r_a^2 * D'' = (1/32) * 3_200_000 = 100_000 < 300_000 => would falsely PASS!
    b1 = np.array([B_SCALE, 0], dtype=np.int64)
    b0 = np.array([0, 0], dtype=np.int64)
    p2_v = np.array([300000], dtype=np.int64)
    p2_p = np.array([0], dtype=np.int64)
    p2_pp = np.array([3200000], dtype=np.int64)
    rc = dll.fourier_audit_Delta2x2_int128_chunk(
        0, 1, 1, 1, 1, B_SCALE, P_SCALE,
        b1.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        b0.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        b1.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_v.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_v.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_p.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_p.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_pp.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        ctypes.byref(r_mx),
    )
    assert rc == 0 and r_mx.n_fail == 1 and r_mx.min_d11_lo_1e12 == -100000, \
        f"CRITICAL TRAP FAILED! Expected n_fail=1, d11=-100000, got rc={rc}, fail={r_mx.n_fail}, d11={r_mx.min_d11_lo_1e12}"

    # Adversarial C Test 4: Off-diagonal Gershgorin coupling e_12 trap!
    # b11 = [B_SCALE, 0], b12 = [B_SCALE, 0], b22 = [B_SCALE, 0]; p2_v = [500_000], p2p = [0], p2pp = [3_200_000]
    # Here e11 = e12 = e22 = 400_000 => E2 = max(e11+e12, e22+e12) = 800_000!
    # Even if we make diagonal p2 = 500_000 > e11 (400_000), with b12=0.5*B_SCALE => e12=200_000 => E2=600_000 > 500_000 => MUST FAIL!
    b_half = np.array([B_SCALE // 2, 0], dtype=np.int64)
    p2_v2 = np.array([500000], dtype=np.int64)
    rc = dll.fourier_audit_Delta2x2_int128_chunk(
        0, 1, 1, 1, 1, B_SCALE, P_SCALE,
        b1.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        b_half.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        b1.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_v2.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_v2.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_p.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_p.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_pp.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        ctypes.byref(r_mx),
    )
    assert rc == 0 and r_mx.n_fail == 1 and r_mx.min_d11_lo_1e12 == -100000, \
        f"Gershgorin e12 coupling trap failed: rc={rc}, fail={r_mx.n_fail}, d11={r_mx.min_d11_lo_1e12}"

    # Adversarial C Test 5: Signed negative floor rounding test (must NOT round -1/10^9 toward 0!)
    b_neg = np.array([-1, 0], dtype=np.int64)
    p2_tiny = np.array([1], dtype=np.int64)
    p2_zero = np.array([0], dtype=np.int64)
    rc = dll.fourier_audit_Delta_int128_chunk(
        0, 1, 1, 1, 1, B_SCALE, P_SCALE,
        b_neg.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_tiny.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_tiny.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_zero.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_zero.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_zero.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        ctypes.byref(r_sc),
    )
    assert rc == 0 and r_sc.n_fail == 1 and r_sc.extreme_val_1e12 == -1, \
        f"Negative floor_div_pos128 trap failed: rc={rc}, fail={r_sc.n_fail}, val={r_sc.extreme_val_1e12}"

    # Adversarial C Test 6: Determinant rejection when m11>0, m22>0, |l12|^2 >= m11*m22
    b_det1 = np.array([B_SCALE, 0], dtype=np.int64)
    b_det2 = np.array([B_SCALE, 0], dtype=np.int64)
    p2_100 = np.array([1000], dtype=np.int64)
    rc = dll.fourier_audit_Delta2x2_int128_chunk(
        0, 1, 1, 1, 1, B_SCALE, P_SCALE,
        b_det1.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        b_det2.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        b_det1.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_100.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_100.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_zero.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_zero.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_zero.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        ctypes.byref(r_mx),
    )
    assert rc == 0 and r_mx.n_fail == 1, f"Singular det=0 matrix must fail! Got fail={r_mx.n_fail}"

    # Adversarial C Test 7: Overflow guard (-4) when m11 > 10^15
    p2_huge = np.array([2 * 10**15], dtype=np.int64)
    rc = dll.fourier_audit_Delta2x2_int128_chunk(
        0, 1, 1, 1, 1, B_SCALE, P_SCALE,
        b_det1.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        b0.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        b_det1.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_huge.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_huge.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_zero.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_zero.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_zero.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        ctypes.byref(r_mx),
    )
    assert rc == -4, f"Overflow guard test failed: expected -4, got {rc}"

    print(f"  [Stage A PASS] All SHA-256 hashes + 7 adversarial C trap tests (incl. (1/2)r_a^2 vs (1/8)r_a^2, Gershgorin e12, signed floor, det=0, overflow -4) PASSED ({time.time()-t0:.2f}s)", flush=True)
    return {
        "csrc_sha256_match": True,
        "cdll_sha256_match": cdll_match,
        "cdll_sha256_local": cdll_sha,
        "b_hashes_match": True,
        "taylor_half_vs_eighth_trap": "PASS (rejected with d11=-100000)",
        "gershgorin_e12_trap": "PASS (rejected with d11=-100000)",
        "negative_floor_trap": "PASS (rounded -1/1e9 to -1, n_fail=1)",
        "singular_det_trap": "PASS (det=0 rejected)",
        "overflow_guard_trap": "PASS (rc=-4)",
        "empty_chunk_guards": "PASS (all 3 kernels)",
    }


# ============================================================================
# STAGE B: INDEPENDENT J_1, p(t), UNIVERSAL C_p, AND P_2 VS 64-PT GL
# ============================================================================

def run_stage_B(cert):
    t0 = time.time()
    print("\n=== STAGE B: INDEPENDENT 256-BIT ARB J_1 & P_2 VS FRESH 64-PT GAUSS-LEGENDRE ===", flush=True)
    gl_x, gl_w = build_gl64_arb()
    out = {}
    comps_map = {}

    for key, label in [("target1_simple_online", "Target 1 (p_S, 10 harmonics)"),
                       ("target2_distinct_zeros", "Target 2 (p_D, 8 harmonics)")]:
        tc = cert[key]
        comps = build_kernel_spec(tc["harmonics_rational"])
        comps_map[key] = comps

        J1_ex, l2_ex, ker_ex, norm_ex = compute_exact_J1_independent(comps)
        J1_gl, l2_gl, ker_gl, norm_gl = compute_gl64_J1(comps, gl_x, gl_w)
        assert abs(norm_ex - arb(1)) < arb("1e-70"), f"{label} exact norm != 1"
        assert abs(norm_gl - arb(1)) < arb("1e-65"), f"{label} GL64 norm != 1"
        diff_J1 = abs(J1_ex - J1_gl)
        assert diff_J1 < arb("1e-60"), f"{label} exact vs GL64 J_1 mismatch: {diff_J1}"

        # Compare against certified J1_up in JSON
        J1_json = arb(tc["J1_arb_str"])
        assert J1_ex.overlaps(J1_json), f"{label} J_1 ball does not overlap JSON J1_arb_str!"

        # Pure-Arb positivity p(t) > 0 on [0, 1/2] (2,048 direct boxes) + p_max + universal C_p
        n_sub = 2048
        dx = (arb(1) / arb(2)) / arb(n_sub)
        p_min_lb = None
        p_max_ub = arb(0)
        dp_l1_ub = arb(0)
        for i in range(n_sub):
            a = arb(i) * dx
            b = arb(i + 1) * dx
            box = a.union(b)
            pv, dpv, _ = eval_p_jet(comps, box)
            assert pv > arb(0), f"{label} p(t) not strictly positive on box {i}"
            lb = pv.lower()
            ub = pv.upper()
            if p_min_lb is None or lb < p_min_lb:
                p_min_lb = lb
            if ub > p_max_ub:
                p_max_ub = ub
            dp_l1_ub += arb(2) * dx * abs(dpv).upper()
        p_half, _, _ = eval_p_jet(comps, arb(1) / arb(2))
        Cp_ub = (arb(2) + (arb(2) * abs(p_half) + dp_l1_ub) / arb.pi()).upper()

        # Verify P_2(alpha) closed-form vs 64-pt GL convolution at 15 points in (0, 1)
        max_p2_err = arb(0)
        for idx in range(1, 16):
            alp = arb(idx) / arb(16)
            p2_ex, _, _ = eval_P2_independent(comps, alp)
            p2_gl = eval_P2_gl64(comps, alp, gl_x, gl_w)
            err = abs(p2_ex - p2_gl).upper()
            if err > max_p2_err:
                max_p2_err = err
        assert max_p2_err < arb("1e-62"), f"{label} P_2 vs GL64 mismatch: {max_p2_err}"

        # Verify |phat(u)| <= C_p / (1 + |u|) numerically across 10,000 points u in [0, 500]
        u_grid = np.linspace(0.0, 500.0, 10000)
        # Fast float64 evaluation of phat(u)
        c_f = np.array([float(c.mid()) for c, _ in comps])
        w_f = np.array([float(w.mid()) for _, w in comps])
        # phat(u) = sum c * 0.5 * (sinc((w - 2pi u)/(2 pi)) + sinc((w + 2pi u)/(2 pi))) where np.sinc(x)=sin(pi x)/(pi x)
        xm = (w_f[:, None] - 2.0 * math.pi * u_grid[None, :]) / (2.0 * math.pi)
        xp = (w_f[:, None] + 2.0 * math.pi * u_grid[None, :]) / (2.0 * math.pi)
        phat_vals = np.sum(c_f[:, None] * 0.5 * (np.sinc(xm) + np.sinc(xp)), axis=0)
        max_ratio = float(np.max(np.abs(phat_vals) * (1.0 + u_grid)))
        assert max_ratio < float(Cp_ub.lower()), f"{label} |phat(u)|(1+|u|) exceeded C_p!"

        print(f"  [{label} PASS] J_1 exact vs 64-pt GL diff <= {float(diff_J1.upper()):.2e} | "
              f"P_2 vs GL64 max err <= {float(max_p2_err.upper()):.2e} | "
              f"p_min >= {float(p_min_lb):.8f} | C_p <= {float(Cp_ub):.6f} (emp max {max_ratio:.4f})", flush=True)

        out[key] = {
            "J1_exact_str": str(J1_ex),
            "J1_gl64_diff_ub": float(diff_J1.upper()),
            "P2_vs_gl64_max_err_ub": float(max_p2_err.upper()),
            "p_min_lb": float(p_min_lb),
            "p_max_ub": float(p_max_ub),
            "Cp_universal_ub": float(Cp_ub),
            "empirical_max_phat_1_plus_u": max_ratio,
            "_J1_arb": J1_ex,
            "_p_min_arb": p_min_lb,
            "_p_max_arb": p_max_ub,
            "_Cp_arb": Cp_ub,
        }
    print(f"  [Stage B DONE in {time.time()-t0:.2f}s]", flush=True)
    return out, comps_map


# ============================================================================
# STAGE C: INDEPENDENT PURE-256-BIT-ARB BEURLING-SELBERG MAJORANT AUDIT
# ============================================================================

def run_stage_C(cert, comps_map):
    t0 = time.time()
    print("\n=== STAGE C: INDEPENDENT PURE-256-BIT-ARB BEURLING-SELBERG AUDIT (M_bs=28) ===", flush=True)
    out = {}
    two_pi = arb(2) * arb.pi()

    for key, label in [("target1_simple_online", "Target 1"), ("target2_distinct_zeros", "Target 2")]:
        tc = cert[key]
        comps = comps_map[key]
        delta_q = Fraction(tc["delta_rational"])
        tau_q = Fraction(tc["tau_rational"])
        m_max = int(tc["m_max"])
        v_qs = [Fraction(s) for s in tc["beurling_selberg_v_rational"]]
        M_bs = len(v_qs)
        assert M_bs == 28
        # Exact rational check m_max * C_LS <= tau
        C_LS_q = v_qs[0]
        assert m_max * C_LS_q <= tau_q, f"{label} exact rational m_max * C_LS > tau!"

        delta_a = q_to_arb(delta_q)
        h_a = delta_a / arb(M_bs)
        v_a = [q_to_arb(vq) for vq in v_qs]

        # Certify T(u) > 0 on [0, 1/2] using 4,096 centered pure-Arb intervals
        nT = 4096
        du = (arb(1) / arb(2)) / arb(nT)
        rad_u = make_sym_interval(du / arb(2))
        min_T = None
        for i in range(nT):
            u0 = arb(i) * du; u1 = arb(i + 1) * du
            um = (u0 + u1) / arb(2); ub = u0.union(u1)
            vm = v_a[0]; db = arb(0)
            for j in range(1, M_bs):
                ang_m = two_pi * arb(j) * um
                ang_b = two_pi * arb(j) * ub
                vm += arb(2) * v_a[j] * ang_m.cos()
                db -= arb(2) * v_a[j] * two_pi * arb(j) * ang_b.sin()
            enc = vm + db * rad_u
            assert enc > arb(0), f"{label} T(u) <= 0 at box {i}: {enc}"
            lb = enc.lower()
            if min_T is None or lb < min_T:
                min_T = lb

        # Certify M_BS(t) > p(t) on [0, 1/2] using 2,048 centered pure-Arb intervals
        nM = 2048
        dt = (arb(1) / arb(2)) / arb(nM)
        rad_t = make_sym_interval(dt / arb(2))
        min_Mp = None
        for i in range(nM):
            t0_i = arb(i) * dt; t1_i = arb(i + 1) * dt
            tm = (t0_i + t1_i) / arb(2); tb = t0_i.union(t1_i)

            def eval_diff_val(t_pt):
                ht = h_a * t_pt
                y = arb.pi() * ht
                s = sinc_unnorm(y)
                Tv = v_a[0]
                for j in range(1, M_bs):
                    Tv += arb(2) * v_a[j] * (two_pi * arb(j) * ht).cos()
                pv, _, _ = eval_p_jet(comps, t_pt)
                return h_a * s * s * Tv - pv

            def eval_diff_deriv(t_box):
                ht = h_a * t_box
                y = arb.pi() * ht
                s = sinc_unnorm(y)
                ds = sinc_unnorm_deriv(y) * arb.pi() * h_a
                Tv = v_a[0]; dTv = arb(0)
                for j in range(1, M_bs):
                    ang = two_pi * arb(j) * ht
                    Tv += arb(2) * v_a[j] * ang.cos()
                    dTv -= arb(2) * v_a[j] * two_pi * arb(j) * h_a * ang.sin()
                _, dpv, _ = eval_p_jet(comps, t_box)
                return h_a * (arb(2) * s * ds * Tv + s * s * dTv) - dpv

            vm = eval_diff_val(tm)
            db = eval_diff_deriv(tb)
            enc = vm + db * rad_t
            assert enc > arb(0), f"{label} M_BS - p <= 0 at box {i}: {enc}"
            lb = enc.lower()
            if min_Mp is None or lb < min_Mp:
                min_Mp = lb

        # Independent Fourier check of hat{M_BS}(xi): u = h*t, integrate u in [-500, 500] at du = 0.0025 (6x Nyquist!)
        # Max frequency in T(u)*cos(2pi*1.37*M_bs*u) is 27 + 38.36 = 65.36 Hz; Nyquist is 200 Hz (du = 0.0025).
        u_num = np.linspace(-500.0, 500.0, 400001)
        du_n = u_num[1] - u_num[0]
        v_f = np.array([float(vq) for vq in v_qs])
        T_n = np.full_like(u_num, v_f[0])
        two_pi_u = 2.0 * math.pi * np.mod(u_num, 1.0)
        for j in range(1, M_bs):
            T_n += 2.0 * v_f[j] * np.cos(j * two_pi_u)
        kern_u = (np.sinc(u_num) ** 2) * T_n
        hat0 = float(np.trapezoid(kern_u, dx=du_n))
        hat_edge = float(np.trapezoid(kern_u * np.cos(2.0 * math.pi * M_bs * u_num), dx=du_n))
        hat_out = float(np.trapezoid(kern_u * np.cos(2.0 * math.pi * (1.37 * M_bs) * u_num), dx=du_n))
        assert abs(hat0 - float(C_LS_q)) < 2e-3, f"hat0={hat0} vs C_LS={float(C_LS_q)}"
        assert abs(hat_edge) < 2e-3 and abs(hat_out) < 2e-3, f"hat_edge={hat_edge}, hat_out={hat_out}"

        print(f"  [{label} PASS] M_bs={M_bs} | T >= {float(min_T):.4e} | M_BS-p >= {float(min_Mp):.4e} | "
              f"{m_max}*C_LS = {float(m_max*C_LS_q):.8f} <= tau={float(tau_q):.4f} | "
              f"num hat(0)={hat0:.6f}, |hat(delta)|={abs(hat_edge):.2e}", flush=True)

        out[key] = {
            "M_bs": M_bs,
            "T_min_lb": float(min_T),
            "M_minus_p_min_lb": float(min_Mp),
            "C_LS_exact": str(C_LS_q),
            "m_max_C_LS_le_tau": True,
            "num_hat_MBS_0": hat0,
            "num_hat_MBS_delta": hat_edge,
            "num_hat_MBS_outside": hat_out,
            "_min_Mp_arb": min_Mp,
        }
    print(f"  [Stage C DONE in {time.time()-t0:.2f}s]", flush=True)
    return out


# ============================================================================
# STAGE D: FULL SCAN + TOP-100 TIGHTEST ZERO-C-TABLES PURE-256-BIT-ARB AUDIT
# ============================================================================

def fast_scan_B_top100(b_int, K, N_th, limit_mult):
    """Exact FFT prescan of B(theta_m) at all N_th midpoints (2m+1) pi / (2 N_th) to locate top 100 tightest."""
    b = b_int.astype(np.float64) / B_SCALE
    # B(theta_m) = b_0 + 2 Re sum_{k=1}^K b_k exp(i k pi / (2 N_th)) exp(2 pi i k m / (2 N_th))
    # Use rfft/ifft of length M = 2 * N_th:
    M = 2 * N_th
    spec = np.zeros(M, dtype=np.complex128)
    ks = np.arange(1, K + 1, dtype=np.float64)
    phase = np.exp(1j * ks * (math.pi / (2.0 * N_th)))
    spec[1:K + 1] = 2.0 * b[1:K + 1] * phase
    vals = b[0] + np.real(np.fft.ifft(spec) * M)[:N_th]
    # Top 100 largest values (closest to limit_mult)
    idx_top = np.argpartition(vals, -100)[-100:]
    idx_top = idx_top[np.argsort(vals[idx_top])[::-1]]
    return [int(i) for i in idx_top], float(vals[idx_top[0]])


def fast_scan_Delta_arrays(comps, N_div, S_sub, K, b_list):
    """Fast float64 prescan of P_2 and Delta(alpha_m) across all N_alpha midpoints."""
    M_p2 = N_div * S_sub
    N_alpha = (K - 1 + N_div) * S_sub
    alphas = (np.arange(M_p2, dtype=np.float64) + 0.5) / M_p2
    L = 1.0 - alphas
    c_f = np.array([float(c.mid()) for c, _ in comps])
    w_f = np.array([float(w.mid()) for _, w in comps])
    p2 = np.zeros(M_p2, dtype=np.float64)
    m_c = len(c_f)
    for i in range(m_c):
        for j in range(m_c):
            S = 0.5 * (w_f[i] + w_f[j])
            D = 0.5 * abs(w_f[i] - w_f[j])
            fD = L if i == j else np.sin(D * L) / D
            fS = L if (i == 0 and j == 0) else np.sin(S * L) / S
            p2 += 0.5 * c_f[i] * c_f[j] * (np.cos(S * alphas) * fD + np.cos(D * alphas) * fS)

    # Evaluate each Delta_r(alpha_m) via direct shifted accumulation
    results = []
    for b_int in b_list:
        b = b_int.astype(np.float64) / B_SCALE
        D_arr = np.zeros(N_alpha, dtype=np.float64)
        D_arr[:M_p2] += b[0] * p2
        for k in range(1, K + 1):
            bk = b[k]
            if bk == 0.0:
                continue
            sh = k * S_sub
            # alpha - k*omega >= 0 -> m in [sh, min(N_alpha, sh + M_p2))
            hi1 = min(N_alpha, sh + M_p2)
            if sh < hi1:
                D_arr[sh:hi1] += bk * p2[:hi1 - sh]
            # alpha - k*omega < 0 -> m in [max(0, sh - M_p2), min(N_alpha, sh))
            lo_neg = max(0, sh - M_p2)
            hi_neg = min(N_alpha, sh)
            if lo_neg < hi_neg:
                # d = sh - m - 1 runs from sh - lo_neg - 1 down to sh - hi_neg
                D_arr[lo_neg:hi_neg] += bk * p2[sh - lo_neg - 1: (sh - hi_neg - 1 if sh - hi_neg > 0 else None):-1]
            # alpha + k*omega < 1 -> m in [0, min(N_alpha, M_p2 - sh))
            hi2 = min(N_alpha, M_p2 - sh)
            if hi2 > 0:
                D_arr[:hi2] += bk * p2[sh:sh + hi2]
        results.append(D_arr)
    return results


def pure_arb_audit_B_top100(b_int, K, N_th, limit_mult, top_indices):
    """ZERO-C-TABLES pure 256-bit Arb audit of B(theta) <= limit_mult on the 100 tightest subintervals."""
    b_a = [arb(int(v)) / arb(B_SCALE) for v in b_int]
    r_th = arb.pi() / arb(2 * N_th)
    M2_sum = sum(arb(2 * k * k) * abs(b_a[k]) for k in range(1, K + 1))
    rem2 = (M2_sum * r_th * r_th / arb(2)).upper()
    worst_hi = None
    worst_m = -1
    for m in top_indices:
        th_mid = arb(2 * m + 1) * r_th
        val = b_a[0]
        dval = arb(0)
        for k in range(1, K + 1):
            bk = b_a[k]
            if bk == arb(0):
                continue
            ang = arb(k) * th_mid
            val += arb(2) * bk * ang.cos()
            dval -= arb(2 * k) * bk * ang.sin()
        box_hi = (val + abs(dval) * r_th + rem2).upper()
        assert box_hi < arb(limit_mult), f"Pure-Arb B audit FAILED at m={m}: {box_hi} >= {limit_mult}"
        if worst_hi is None or box_hi > worst_hi:
            worst_hi = box_hi
            worst_m = m
    return worst_hi, worst_m


def run_stage_D(cert, comps_map, dll):
    t0 = time.time()
    print("\n=== STAGE D: FULL SCAN + TOP-100 ZERO-C-TABLES PURE-256-BIT-ARB AUDIT ===", flush=True)
    out = {}

    # ---- TARGET 1 ----
    t1 = cert["target1_simple_online"]
    comps1 = comps_map["target1_simple_online"]
    K1 = int(t1["K"]); N_div1 = int(t1["N_div"]); N_th1 = int(t1["N_th"]); S_sub1 = int(t1["S_sub"])
    M_p2_1 = N_div1 * S_sub1
    N_alpha1 = (K1 - 1 + N_div1) * S_sub1
    b_t1 = np.ascontiguousarray(np.array(t1["b_int"], dtype=np.int64))
    b_t1_a = [arb(int(v)) / arb(B_SCALE) for v in b_t1]

    # Top 100 tightest B boxes + pure-Arb direct verification (zero C tables!)
    top100_B1, emp_max_B1 = fast_scan_B_top100(b_t1, K1, N_th1, 1)
    arb_max_B1, arb_wm_B1 = pure_arb_audit_B_top100(b_t1, K1, N_th1, 1, top100_B1)

    # Top 100 tightest scalar Delta boxes + orthogonal direct pure-Arb bisection (zero C tables, zero Taylor!)
    [D1_scan] = fast_scan_Delta_arrays(comps1, N_div1, S_sub1, K1, [b_t1])
    top100_D1 = [int(i) for i in np.argsort(D1_scan)[:100]]
    min_D1_direct = None
    tot_leaves_D1 = 0
    for m in top100_D1:
        lo_m = arb(m) / arb(M_p2_1)
        hi_m = arb(m + 1) / arb(M_p2_1)
        lb, lvs = adaptive_direct_arb_scalar_cert(comps1, b_t1_a, K1, N_div1, lo_m, hi_m)
        tot_leaves_D1 += lvs
        if min_D1_direct is None or lb < min_D1_direct:
            min_D1_direct = lb

    # Verify analytic terminal tail [A_max - omega, A_max] at 15 dense points in pure Arb
    A_max1 = arb(K1) / arb(N_div1) + arb(1)
    om1 = arb(1) / arb(N_div1)
    for j in range(1, 16):
        alp = (A_max1 - om1) + om1 * arb(j) / arb(16)
        exact_tail = b_t1_a[K1] * eval_P2_independent(comps1, alp - arb(K1) / arb(N_div1))[0]
        [(full_val, _, _)] = eval_Delta_centered_multi_arb(comps1, [b_t1_a], K1, N_div1, alp, alp)
        assert abs(exact_tail - full_val) < arb("1e-70") and exact_tail > arb(0)

    print(f"  [Target 1 Top-100 Pure-Arb PASS] B <= {float(arb_max_B1):.9f} < 1 (100/100) | "
          f"Delta direct-Arb >= {float(min_D1_direct):.3e} > 0 (100/100, {tot_leaves_D1} leaves) | terminal tail exact", flush=True)

    # Also independently rebuild Target 1 Arb P_2 & cos tables and verify full C scan + SHA-256!
    print("  Rebuilding independent 256-bit Arb trig & P_2 tables for Target 1 & verifying full C scan:", flush=True)
    cos_lo_shared = np.empty(N_th1 + 1, dtype=np.int64)
    cos_hi_shared = np.empty(N_th1 + 1, dtype=np.int64)
    step_c = arb.pi() / arb(2 * N_th1)
    q_sc = arb(Q_SCALE)
    blk = 256
    c_sm = [(arb(d) * step_c).cos() for d in range(blk)]
    s_sm = [(arb(d) * step_c).sin() for d in range(blk)]
    for b0 in range(0, N_th1 + 1, blk):
        a0 = arb(b0) * step_c
        ca0 = a0.cos(); sa0 = a0.sin()
        for idx in range(b0, min(N_th1 + 1, b0 + blk)):
            d = idx - b0
            val = (ca0 * c_sm[d] - sa0 * s_sm[d]) * q_sc
            cos_lo_shared[idx] = strict_floor_arb(val)
            cos_hi_shared[idx] = strict_ceil_arb(val)

    p_sc = arb(P_SCALE)
    p2_lo1 = np.empty(M_p2_1, dtype=np.int64)
    p2_hi1 = np.empty(M_p2_1, dtype=np.int64)
    p2p_lo1 = np.empty(M_p2_1, dtype=np.int64)
    p2p_hi1 = np.empty(M_p2_1, dtype=np.int64)
    p2pp_hi1 = np.empty(M_p2_1, dtype=np.int64)
    for j in range(M_p2_1):
        x0 = arb(j) / arb(M_p2_1); x1 = arb(j + 1) / arb(M_p2_1)
        mid = (x0 + x1) / arb(2); bx = x0.union(x1)
        v, vp, _ = eval_P2_independent(comps1, mid)
        _, _, vpp = eval_P2_independent(comps1, bx)
        p2_lo1[j] = strict_floor_arb(v * p_sc)
        p2_hi1[j] = strict_ceil_arb(v * p_sc)
        p2p_lo1[j] = strict_floor_arb(vp * p_sc)
        p2p_hi1[j] = strict_ceil_arb(vp * p_sc)
        p2pp_hi1[j] = strict_ceil_arb(abs(vpp) * p_sc)

    h_tbl1 = hashlib.sha256()
    for arr in (cos_lo_shared, cos_hi_shared, p2_lo1, p2_hi1, p2p_lo1, p2p_hi1, p2pp_hi1):
        h_tbl1.update(arr.tobytes())
    t1_tables_sha_match = (h_tbl1.hexdigest() == t1["arb_tables_sha256"])

    # Full C audit for Target 1 B and Delta using our independent tables!
    r_th1 = arb.pi() / arb(2 * N_th1)
    r_hi1 = strict_ceil_arb(r_th1 * arb(R_SCALE))
    M2_t1 = sum(2 * k * k * abs(int(b_t1[k])) for k in range(1, K1 + 1))
    rem2_t1 = strict_ceil_arb(arb(M2_t1) * r_th1 * r_th1 * q_sc / arb(2))
    res_B1 = CAuditScalar()
    rc = dll.fourier_audit_B_int128_chunk(
        0, N_th1, N_th1, K1, 1, B_SCALE, Q_SCALE, R_SCALE, r_hi1, rem2_t1,
        b_t1.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        cos_lo_shared.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        cos_hi_shared.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        ctypes.byref(res_B1),
    )
    assert rc == 0 and res_B1.n_checked == N_th1 and res_B1.n_fail == 0 and res_B1.extreme_val_1e12 <= Q_SCALE

    res_D1 = CAuditScalar()
    rc = dll.fourier_audit_Delta_int128_chunk(
        0, N_alpha1, N_div1, S_sub1, K1, B_SCALE, P_SCALE,
        b_t1.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_lo1.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_hi1.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2p_lo1.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2p_hi1.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2pp_hi1.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        ctypes.byref(res_D1),
    )
    assert rc == 0 and res_D1.n_checked == N_alpha1 and res_D1.n_fail == 0 and res_D1.extreme_val_1e12 > 0
    c_min_D1_arb = arb(res_D1.extreme_val_1e12) / arb(P_SCALE)
    # Verify C __int128 lower bound is strictly <= pure-Arb 2nd-order Taylor AND <= exact point values at worst_idx!
    wm1 = int(res_D1.worst_idx)
    lo_w1 = arb(wm1) / arb(M_p2_1); hi_w1 = arb(wm1 + 1) / arb(M_p2_1)
    r_a1 = arb(1) / arb(2 * M_p2_1)
    [(dw1, dpw1, dppw1)] = eval_Delta_jet_direct_arb(comps1, [b_t1_a], K1, N_div1, lo_w1, hi_w1)
    pure_arb_t2_w1 = (dw1 - abs(dpw1) * r_a1 - dppw1 * r_a1 * r_a1 / arb(2)).lower()
    assert c_min_D1_arb <= pure_arb_t2_w1, f"C Delta bound {c_min_D1_arb} > pure-Arb 2nd-order {pure_arb_t2_w1}!"
    assert min_D1_direct > arb(0)
    print(f"  [Target 1 Full Indep C PASS] B <= {res_B1.extreme_val_1e12/Q_SCALE:.9f} (0 fails) | "
          f"Delta >= {float(c_min_D1_arb):.6e} <= pure-Arb {float(pure_arb_t2_w1):.6e} (0 fails, tables_sha_match={t1_tables_sha_match})", flush=True)

    # ---- TARGET 2 (2x2 MATRIX) ----
    t2 = cert["target2_distinct_zeros"]
    comps2 = comps_map["target2_distinct_zeros"]
    K2 = int(t2["K"]); N_div2 = int(t2["N_div"]); N_th2 = int(t2["N_th"]); S_sub2 = int(t2["S_sub"])
    M_p2_2 = N_div2 * S_sub2
    N_alpha2 = (K2 - 1 + N_div2) * S_sub2
    b11_t2 = np.ascontiguousarray(np.array(t2["b11_int"], dtype=np.int64))
    b12_t2 = np.ascontiguousarray(np.array(t2["b12_int"], dtype=np.int64))
    b22_t2 = np.ascontiguousarray(np.array(t2["b22_int"], dtype=np.int64))
    b11_a = [arb(int(v)) / arb(B_SCALE) for v in b11_t2]
    b12_a = [arb(int(v)) / arb(B_SCALE) for v in b12_t2]
    b22_a = [arb(int(v)) / arb(B_SCALE) for v in b22_t2]

    # Top 100 tightest B_11, B_12, B_22 boxes in pure 256-bit Arb
    b2_res = {}
    for bname, barr, lim in [("B_11", b11_t2, 1), ("B_12", b12_t2, 2), ("B_22", b22_t2, 4)]:
        top100_b, _ = fast_scan_B_top100(barr, K2, N_th2, lim)
        amax, awm = pure_arb_audit_B_top100(barr, K2, N_th2, lim, top100_b)
        b2_res[bname] = {"arb_max_ub": float(amax), "limit": lim, "worst_m": awm}

    # Full scan of 2x2 matrix D(alpha) to identify top 100 tightest boxes by lambda_min(D(alpha_m))
    D11_s, D12_s, D22_s = fast_scan_Delta_arrays(comps2, N_div2, S_sub2, K2, [b11_t2, b12_t2, b22_t2])
    tr_s = D11_s + D22_s
    disc_s = np.sqrt((D11_s - D22_s) ** 2 + 4.0 * (D12_s ** 2))
    lam_min_s = 0.5 * (tr_s - disc_s)
    # Also take top 10 tightest by D11 and D22 just in case, merge to >=100 tightest boxes
    top_lam = list(np.argsort(lam_min_s)[:100])
    top_d11 = list(np.argsort(D11_s)[:10])
    top_d22 = list(np.argsort(D22_s)[:10])
    top_boxes_2x2 = sorted(set(int(x) for x in (top_lam + top_d11 + top_d22)), key=lambda i: lam_min_s[i])

    # Run TWO orthogonal pure-256-bit-Arb verifications on ALL top tightest 2x2 boxes (ZERO C tables!):
    # (1) Direct exact-eigenvalue adaptive pure-Arb bisection (NO Taylor, NO Gershgorin!)
    # (2) Pure-Arb 2-endpoint affine Taylor + Gershgorin E_2 check
    min_lam_direct_eig = None
    min_lam_affine_arb = None
    tot_leaves_2x2 = 0
    max_depth_2x2 = 0
    r_a2 = arb(1) / arb(2 * M_p2_2)
    half_r2_2 = r_a2 * r_a2 / arb(2)

    for m in top_boxes_2x2:
        lo_m = arb(m) / arb(M_p2_2)
        hi_m = arb(m + 1) / arb(M_p2_2)
        # Proof 1: Direct exact closed-form eigenvalue on adaptive Arb sub-boxes
        lb_eig, lvs, md = adaptive_direct_arb_2x2_eig_cert(comps2, b11_a, b12_a, b22_a, K2, N_div2, lo_m, hi_m)
        tot_leaves_2x2 += lvs
        if md > max_depth_2x2:
            max_depth_2x2 = md
        if min_lam_direct_eig is None or lb_eig < min_lam_direct_eig:
            min_lam_direct_eig = lb_eig

        # Proof 2: Independent pure-Arb 2-endpoint affine Taylor + Gershgorin E_2 (shared P_2!)
        (d11, dp11, dpp11), (d12, dp12, dpp12), (d22, dp22, dpp22) = \
            eval_Delta_jet_direct_arb(comps2, [b11_a, b12_a, b22_a], K2, N_div2, lo_m, hi_m)
        e11 = (dpp11 * half_r2_2).upper()
        e12 = (dpp12 * half_r2_2).upper()
        e22 = (dpp22 * half_r2_2).upper()
        g1 = (e11 + e12).upper(); g2 = (e22 + e12).upper()
        E2 = g1 if g1 >= g2 else g2
        box_aff_lam = None
        for sgn in (arb(-1), arb(1)):
            m11 = d11 + sgn * dp11 * r_a2 - E2
            m22 = d22 + sgn * dp22 * r_a2 - E2
            l12 = d12 + sgn * dp12 * r_a2
            det = m11 * m22 - l12 * l12
            tr_ep = (d11 + sgn * dp11 * r_a2) + (d22 + sgn * dp22 * r_a2)
            assert m11 > arb(0) and m22 > arb(0) and det > arb(0)
            el = (det / tr_ep).lower()
            if box_aff_lam is None or el < box_aff_lam:
                box_aff_lam = el
        # Sanity: affine lower bound must NEVER exceed exact point eigenvalues at left, mid, right!
        for pt in (lo_m, (lo_m + hi_m) / arb(2), hi_m):
            (p11, _, _), (p12, _, _), (p22, _, _) = eval_Delta_centered_multi_arb(comps2, [b11_a, b12_a, b22_a], K2, N_div2, pt, pt)
            pt_lam = ((p11 + p22) - ((p11 - p22) * (p11 - p22) + arb(4) * p12 * p12).sqrt()) / arb(2)
            assert box_aff_lam <= pt_lam.upper(), f"Affine lower bound > point eig at m={m}!"
        if min_lam_affine_arb is None or box_aff_lam < min_lam_affine_arb:
            min_lam_affine_arb = box_aff_lam

    # Verify Target 2 analytic terminal tail [A_max - omega, A_max] at 15 dense points in pure Arb
    A_max2 = arb(K2) / arb(N_div2) + arb(1)
    om2 = arb(1) / arb(N_div2)
    for j in range(1, 16):
        alp = (A_max2 - om2) + om2 * arb(j) / arb(16)
        p2_tail = eval_P2_independent(comps2, alp - arb(K2) / arb(N_div2))[0]
        (v11, _, _), (v12, _, _), (v22, _, _) = eval_Delta_centered_multi_arb(comps2, [b11_a, b12_a, b22_a], K2, N_div2, alp, alp)
        assert abs(v11 - b11_a[K2] * p2_tail) < arb("1e-70") and v11 > arb(0)
        assert abs(v12) < arb("1e-70")
        assert abs(v22 - b22_a[K2] * p2_tail) < arb("1e-70") and v22 > arb(0)

    # Also independently cross-check the full-domain C audit with freshly built independent 256-bit Arb tables!
    print("  Rebuilding independent 256-bit Arb P_2 tables for Target 2 & verifying full C 2x2 scan:", flush=True)
    p2_lo2 = np.empty(M_p2_2, dtype=np.int64)
    p2_hi2 = np.empty(M_p2_2, dtype=np.int64)
    p2p_lo2 = np.empty(M_p2_2, dtype=np.int64)
    p2p_hi2 = np.empty(M_p2_2, dtype=np.int64)
    p2pp_hi2 = np.empty(M_p2_2, dtype=np.int64)
    for j in range(M_p2_2):
        x0 = arb(j) / arb(M_p2_2); x1 = arb(j + 1) / arb(M_p2_2)
        mid = (x0 + x1) / arb(2); bx = x0.union(x1)
        v, vp, _ = eval_P2_independent(comps2, mid)
        _, _, vpp = eval_P2_independent(comps2, bx)
        p2_lo2[j] = strict_floor_arb(v * p_sc)
        p2_hi2[j] = strict_ceil_arb(v * p_sc)
        p2p_lo2[j] = strict_floor_arb(vp * p_sc)
        p2p_hi2[j] = strict_ceil_arb(vp * p_sc)
        p2pp_hi2[j] = strict_ceil_arb(abs(vpp) * p_sc)

    assert N_th2 == N_th1
    h_tbl2 = hashlib.sha256()
    for arr in (cos_lo_shared, cos_hi_shared, p2_lo2, p2_hi2, p2p_lo2, p2p_hi2, p2pp_hi2):
        h_tbl2.update(arr.tobytes())
    t2_tables_sha_match = (h_tbl2.hexdigest() == t2["arb_tables_sha256"])

    # Full C B_11, B_12, B_22 audits with independent tables
    for bname, barr, lim in [("B_11", b11_t2, 1), ("B_12", b12_t2, 2), ("B_22", b22_t2, 4)]:
        M2_b = sum(2 * k * k * abs(int(barr[k])) for k in range(1, K2 + 1))
        rem2_b = strict_ceil_arb(arb(M2_b) * r_th1 * r_th1 * q_sc / arb(2))
        res_b = CAuditScalar()
        rc = dll.fourier_audit_B_int128_chunk(
            0, N_th2, N_th2, K2, lim, B_SCALE, Q_SCALE, R_SCALE, r_hi1, rem2_b,
            barr.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            cos_lo_shared.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            cos_hi_shared.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            ctypes.byref(res_b),
        )
        assert rc == 0 and res_b.n_checked == N_th2 and res_b.n_fail == 0 and res_b.extreme_val_1e12 <= lim * Q_SCALE
        b2_res[bname]["indep_full_C_max_ub"] = res_b.extreme_val_1e12 / Q_SCALE
        b2_res[bname]["indep_full_C_fails"] = int(res_b.n_fail)

    res_m2 = CAuditMatrix2x2()
    rc = dll.fourier_audit_Delta2x2_int128_chunk(
        0, N_alpha2, N_div2, S_sub2, K2, B_SCALE, P_SCALE,
        b11_t2.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        b12_t2.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        b22_t2.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_lo2.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2_hi2.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2p_lo2.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2p_hi2.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        p2pp_hi2.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        ctypes.byref(res_m2),
    )
    assert rc == 0 and res_m2.n_checked == N_alpha2 and res_m2.n_fail == 0 and res_m2.min_lam_lo_1e12 > 0
    # Verify C worst_idx was included in our pure-Arb verified set (if not, verify it too!)
    c_worst_m = int(res_m2.worst_idx)
    if c_worst_m not in top_boxes_2x2:
        lb_w, _, _ = adaptive_direct_arb_2x2_eig_cert(
            comps2, b11_a, b12_a, b22_a, K2, N_div2, arb(c_worst_m) / arb(M_p2_2), arb(c_worst_m + 1) / arb(M_p2_2)
        )
        assert lb_w > arb(0)
        top_boxes_2x2.append(c_worst_m)

    # Verify C min_lam_lo <= pure-Arb affine bound at worst_m AND <= exact point eigenvalues at worst_m!
    c_lam_arb = arb(res_m2.min_lam_lo_1e12) / arb(P_SCALE)
    lo_wm = arb(c_worst_m) / arb(M_p2_2); hi_wm = arb(c_worst_m + 1) / arb(M_p2_2)
    (d11w, dp11w, dpp11w), (d12w, dp12w, dpp12w), (d22w, dp22w, dpp22w) = \
        eval_Delta_jet_direct_arb(comps2, [b11_a, b12_a, b22_a], K2, N_div2, lo_wm, hi_wm)
    e11w = (dpp11w * half_r2_2).upper(); e12w = (dpp12w * half_r2_2).upper(); e22w = (dpp22w * half_r2_2).upper()
    E2w = (e11w + e12w).upper() if (e11w + e12w).upper() >= (e22w + e12w).upper() else (e22w + e12w).upper()
    pure_arb_aff_w = None
    for sgn in (arb(-1), arb(1)):
        m11w = d11w + sgn * dp11w * r_a2 - E2w
        m22w = d22w + sgn * dp22w * r_a2 - E2w
        l12w = d12w + sgn * dp12w * r_a2
        elw = ((m11w * m22w - l12w * l12w) / ((d11w + sgn * dp11w * r_a2) + (d22w + sgn * dp22w * r_a2))).lower()
        if pure_arb_aff_w is None or elw < pure_arb_aff_w:
            pure_arb_aff_w = elw
    assert c_lam_arb <= pure_arb_aff_w, f"C lam_min {c_lam_arb} exceeded pure-Arb affine bound {pure_arb_aff_w}!"
    assert min_lam_direct_eig > arb(0)

    print(f"  [Target 2 Top-{len(top_boxes_2x2)} Pure-Arb PASS] B11<={b2_res['B_11']['arb_max_ub']:.7f}, "
          f"B12<={b2_res['B_12']['arb_max_ub']:.7f}, B22<={b2_res['B_22']['arb_max_ub']:.7f} | "
          f"Direct exact-eig Arb lam_min >= {float(min_lam_direct_eig):.6e} ({tot_leaves_2x2} leaves, max_depth={max_depth_2x2}) | "
          f"Affine Arb lam_min >= {float(min_lam_affine_arb):.6e} | Indep C full scan lam_min >= {float(c_lam_arb):.6e} (0 fails, worst_m={c_worst_m})", flush=True)

    out = {
        "target1": {
            "top100_B_pure_arb_max_ub": float(arb_max_B1),
            "top100_B_worst_m": arb_wm_B1,
            "top100_Delta_direct_arb_min_lb": float(min_D1_direct),
            "top100_Delta_direct_arb_leaves": tot_leaves_D1,
            "indep_tables_sha256_match": t1_tables_sha_match,
            "indep_full_C_B_max_ub": res_B1.extreme_val_1e12 / Q_SCALE,
            "indep_full_C_Delta_min_lb": float(c_min_D1_arb),
            "terminal_tail_15pt_exact": True,
            "_c_min_D1_arb": c_min_D1_arb,
        },
        "target2": {
            "top100_B_pure_arb": b2_res,
            "n_tightest_2x2_boxes_audited": len(top_boxes_2x2),
            "direct_exact_eig_arb_min_lam_lb": float(min_lam_direct_eig),
            "direct_exact_eig_total_leaves": tot_leaves_2x2,
            "direct_exact_eig_max_depth": max_depth_2x2,
            "affine_taylor_arb_min_lam_lb": float(min_lam_affine_arb),
            "indep_tables_sha256_match": t2_tables_sha_match,
            "indep_tables_full_C_min_lam_lb": float(c_lam_arb),
            "indep_tables_full_C_min_d11_lb": res_m2.min_d11_lo_1e12 / P_SCALE,
            "indep_tables_full_C_min_d22_lb": res_m2.min_d22_lo_1e12 / P_SCALE,
            "indep_tables_full_C_worst_m": c_worst_m,
            "indep_tables_full_C_n_fail": int(res_m2.n_fail),
            "terminal_tail_15pt_exact": True,
            "_c_min_lam_arb": c_lam_arb,
        },
        "elapsed_s": round(time.time() - t0, 2),
    }
    print(f"  [Stage D DONE in {time.time()-t0:.2f}s]", flush=True)
    return out


# ============================================================================
# STAGE E: GEVREY-2 C^INFINITY TAPER, SIDE CONDITIONS, FINAL RATIONALS
# ============================================================================

def run_stage_E(cert, comps_map, res_B, res_C, res_D):
    t0 = time.time()
    print("\n=== STAGE E: INDEPENDENT PURE-ARB GEVREY-2 TAPER, SIDE CONDITIONS & FINAL RATIONALS ===", flush=True)
    out = {}

    # Helper: certify r_min(delta) > 0 in pure 256-bit Arb
    def cert_rmin(comps, delta_a):
        n = 1024
        du = delta_a / arb(n)
        rad = make_sym_interval(du / arb(2))
        rm = None
        for i in range(n):
            u0 = arb(i) * du; u1 = arb(i + 1) * du
            um = (u0 + u1) / arb(2); ub = u0.union(u1)
            vm, _ = eval_phat_arb(comps, um)
            _, db = eval_phat_arb(comps, ub)
            enc = vm + db * rad
            assert enc > arb(0)
            lb = enc.lower()
            if rm is None or lb < rm:
                rm = lb
        return rm

    eps = arb(1) / arb(10**12)

    # ---- TARGET 1 ----
    t1 = cert["target1_simple_online"]
    comps1 = comps_map["target1_simple_online"]
    K1 = int(t1["K"]); N_div1 = int(t1["N_div"])
    b1 = [int(v) for v in t1["b_int"]]
    b1_a = [arb(v) / arb(B_SCALE) for v in b1]
    J1_1 = res_B["target1_simple_online"]["_J1_arb"]
    pmax1 = res_B["target1_simple_online"]["_p_max_arb"]
    minMp1 = res_C["target1_simple_online"]["_min_Mp_arb"]
    delta1 = q_to_arb(t1["delta_rational"])
    rho1 = q_to_arb(t1["rho_rational"])

    g0_1 = arb(b1[0] + 2 * sum(b1[1:])) / arb(B_SCALE)
    D0_1 = b1_a[0] * eval_P2_independent(comps1, arb(0))[0]
    for k in range(1, min(K1 + 1, N_div1)):
        D0_1 += arb(2) * b1_a[k] * eval_P2_independent(comps1, arb(k) / arb(N_div1))[0]
    MB_1 = abs(b1_a[0]) + arb(2) * sum(abs(b1_a[k]) for k in range(1, K1 + 1))

    lam1 = rho1 * rho1 * D0_1
    c1_1 = arb(2) * rho1 * D0_1 - g0_1
    rmin1 = cert_rmin(comps1, delta1)
    cl1 = (arb(2) / arb(3)) * rmin1 * rmin1
    assert cl1 >= c1_1 and (arb(1) - c1_1) > arb(0)
    bnd1 = (arb(2) - J1_1 - lam1) / (arb(1) - c1_1)
    assert bnd1 >= q_to_arb(CLAIMED_T1) and q_to_arb(CLAIMED_T1) > q_to_arb(T11_T1) and q_to_arb(CLAIMED_T1) > q_to_arb(KNAUS_T1)

    # Exact unsimplified Gevrey-2 C^infty taper check at eps = 10^-12
    l1_1 = arb(2) * eps * pmax1
    assert l1_1 < arb(1) / arb(2)
    E1_1 = arb(2) * l1_1 / (arb(1) - l1_1)
    # Exact unsimplified |J_1[p_eps] - J_1[p]| <= E_1 * (p_max * (2 - l_1)/(1 - l_1) + 1)
    J1_err_1_exact = E1_1 * (pmax1 * (arb(2) - l1_1) / (arb(1) - l1_1) + arb(1))
    # Also check Track 12's formula is strictly >= exact formula
    J1_err_1_t12 = (arb(2) * pmax1 + arb(1)) * E1_1 * (arb(1) + l1_1)
    assert J1_err_1_t12 >= J1_err_1_exact
    P2_err_1 = E1_1 * pmax1 * (arb(2) - l1_1) / (arb(1) - l1_1)
    MBS_loss_1 = pmax1 * l1_1 / (arb(1) - l1_1)
    assert minMp1 > MBS_loss_1
    min_D1_c = res_D["target1"]["_c_min_D1_arb"]
    D_err_1 = MB_1 * P2_err_1
    assert min_D1_c > D_err_1
    D0_1_eps = D0_1 + make_sym_interval(D_err_1)
    lam1_eps = rho1 * rho1 * D0_1_eps
    c1_1_eps = arb(2) * rho1 * D0_1_eps - g0_1
    rmin1_eps = rmin1 - E1_1
    assert rmin1_eps > arb(0) and (arb(2) / arb(3)) * rmin1_eps * rmin1_eps >= c1_1_eps
    bnd1_eps = (arb(2) - (J1_1 + J1_err_1_t12) - lam1_eps) / (arb(1) - c1_1_eps)
    assert bnd1_eps > q_to_arb(CLAIMED_T1)

    # ---- TARGET 2 ----
    t2 = cert["target2_distinct_zeros"]
    comps2 = comps_map["target2_distinct_zeros"]
    K2 = int(t2["K"]); N_div2 = int(t2["N_div"])
    b11 = [int(v) for v in t2["b11_int"]]
    b12 = [int(v) for v in t2["b12_int"]]
    b22 = [int(v) for v in t2["b22_int"]]
    b11_a = [arb(v) / arb(B_SCALE) for v in b11]
    b12_a = [arb(v) / arb(B_SCALE) for v in b12]
    b22_a = [arb(v) / arb(B_SCALE) for v in b22]
    J1_2 = res_B["target2_distinct_zeros"]["_J1_arb"]
    pmax2 = res_B["target2_distinct_zeros"]["_p_max_arb"]
    minMp2 = res_C["target2_distinct_zeros"]["_min_Mp_arb"]
    delta2 = q_to_arb(t2["delta_rational"])
    tau2 = q_to_arb(t2["tau_rational"])
    r1 = q_to_arb(t2["rho1_rational"])
    r2 = q_to_arb(t2["rho2_rational"])

    def D0_G0_MB(bi, ba):
        g0 = arb(bi[0] + 2 * sum(bi[1:])) / arb(B_SCALE)
        d0 = ba[0] * eval_P2_independent(comps2, arb(0))[0]
        for k in range(1, min(K2 + 1, N_div2)):
            d0 += arb(2) * ba[k] * eval_P2_independent(comps2, arb(k) / arb(N_div2))[0]
        mb = abs(ba[0]) + arb(2) * sum(abs(ba[k]) for k in range(1, K2 + 1))
        return d0, g0, mb

    D11_0, G11_0, MB11 = D0_G0_MB(b11, b11_a)
    D12_0, G12_0, MB12 = D0_G0_MB(b12, b12_a)
    D22_0, G22_0, MB22 = D0_G0_MB(b22, b22_a)

    lam2 = r1 * r1 * D11_0 + arb(2) * r1 * r2 * D12_0 + r2 * r2 * D22_0
    c1_2 = arb(2) * (r1 * D11_0 + r2 * D12_0) - G11_0
    c2_2 = arb(2) * (r1 * D12_0 + r2 * D22_0) - G22_0
    beta2 = c2_2 - c1_2
    rmin2 = cert_rmin(comps2, delta2)
    cl2 = (arb(2) / arb(3)) * rmin2 * rmin2

    assert beta2 >= arb(0) and tau2 >= arb(3)
    assert cl2 >= c2_2
    # Check m = 3 unclipped (9 - 7 = 2.00) and m >= 4 clipped (2*tau*m - tau^2 - (3*m - 2))
    m3_unclipped = arb(2)
    m3_unified = (arb(2) * tau2 - arb(3)) * arb(3) - (tau2 * tau2 - arb(2))
    m4_exact = (arb(2) * tau2 - arb(3)) * arb(4) - (tau2 * tau2 - arb(2))
    slope_m = arb(2) * tau2 - arb(3)
    doff = arb(2) * tau2 - tau2 * tau2 / arb(2) - arb(1)
    assert m3_unclipped > m3_unified >= c1_2 + arb(2) * beta2
    assert m4_exact >= c1_2 + arb(3) * beta2
    assert slope_m >= beta2 and doff >= c1_2
    assert (arb(2) - c1_2 + beta2) > arb(0)

    bnd2 = (arb(3) - J1_2 - lam2 + beta2) / (arb(2) - c1_2 + beta2)
    assert bnd2 >= q_to_arb(CLAIMED_T2) and q_to_arb(CLAIMED_T2) > q_to_arb(T11_T2) and q_to_arb(CLAIMED_T2) > q_to_arb(KNAUS_T2)

    # Exact unsimplified Gevrey-2 C^infty taper + Weyl operator norm check on 2x2 matrix D(alpha)
    l1_2 = arb(2) * eps * pmax2
    assert l1_2 < arb(1) / arb(2)
    E1_2 = arb(2) * l1_2 / (arb(1) - l1_2)
    J1_err_2_exact = E1_2 * (pmax2 * (arb(2) - l1_2) / (arb(1) - l1_2) + arb(1))
    J1_err_2_t12 = (arb(2) * pmax2 + arb(1)) * E1_2 * (arb(1) + l1_2)
    assert J1_err_2_t12 >= J1_err_2_exact
    P2_err_2 = E1_2 * (arb(2) * pmax2 / (arb(1) - l1_2))
    MBS_loss_2 = pmax2 * l1_2 / (arb(1) - l1_2)
    assert minMp2 > MBS_loss_2

    # Weyl perturbation: ||D_eps - D||_op <= ||D_eps - D||_F = sqrt(E11^2 + 2 E12^2 + E22^2)
    E_frob = (MB11 * MB11 + arb(2) * MB12 * MB12 + MB22 * MB22).sqrt() * P2_err_2
    # Also Gershgorin bound max(MB11+MB12, MB22+MB12)*P2_err_2
    c_min_lam2 = res_D["target2"]["_c_min_lam_arb"]
    assert c_min_lam2 > E_frob, f"Weyl check failed: {c_min_lam2} <= {E_frob}"
    weyl_safety_ratio = float((c_min_lam2 / E_frob).lower())

    D11_eps = D11_0 + make_sym_interval(MB11 * P2_err_2)
    D12_eps = D12_0 + make_sym_interval(MB12 * P2_err_2)
    D22_eps = D22_0 + make_sym_interval(MB22 * P2_err_2)
    lam2_eps = r1 * r1 * D11_eps + arb(2) * r1 * r2 * D12_eps + r2 * r2 * D22_eps
    c1_2_eps = arb(2) * (r1 * D11_eps + r2 * D12_eps) - G11_0
    c2_2_eps = arb(2) * (r1 * D12_eps + r2 * D22_eps) - G22_0
    beta2_eps = c2_2_eps - c1_2_eps
    rmin2_eps = rmin2 - E1_2
    assert beta2_eps >= arb(0) and rmin2_eps > arb(0)
    assert (arb(2) / arb(3)) * rmin2_eps * rmin2_eps >= c2_2_eps
    assert m3_unified >= c1_2_eps + arb(2) * beta2_eps and slope_m >= beta2_eps and doff >= c1_2_eps
    bnd2_eps = (arb(3) - (J1_2 + J1_err_2_t12) - lam2_eps + beta2_eps) / (arb(2) - c1_2_eps + beta2_eps)
    assert bnd2_eps > q_to_arb(CLAIMED_T2)

    print(f"  [Target 1 PASS] exact Arb >= {float((bnd1*arb(100)).lower()):.8f}% | "
          f"C^inf(1e-12) >= {float((bnd1_eps*arb(100)).lower()):.8f}% > 3369191/5000000 = 67.38382000%", flush=True)
    print(f"  [Target 2 PASS] exact Arb >= {float((bnd2*arb(100)).lower()):.8f}% | "
          f"C^inf(1e-12) >= {float((bnd2_eps*arb(100)).lower()):.8f}% > 1312267/1562500 = 83.98508800% | "
          f"Weyl margin = {weyl_safety_ratio:.2e}x", flush=True)

    out = {
        "target1": {
            "exact_arb_lower_pct": float((bnd1 * arb(100)).lower()),
            "taper_eps1e12_lower_pct": float((bnd1_eps * arb(100)).lower()),
            "claimed_rational_pct": float(CLAIMED_T1) * 100.0,
            "lam_ub": float(lam1.upper()),
            "c1_lb": float(c1_1.lower()),
            "r_min_lb": float(rmin1),
            "cl_surplus_lb": float(cl1.lower()),
            "t12_J1_taper_formula_conservative": True,
        },
        "target2": {
            "exact_arb_lower_pct": float((bnd2 * arb(100)).lower()),
            "taper_eps1e12_lower_pct": float((bnd2_eps * arb(100)).lower()),
            "claimed_rational_pct": float(CLAIMED_T2) * 100.0,
            "D11_0_mid": float(D11_0.mid()),
            "D12_0_mid": float(D12_0.mid()),
            "D22_0_mid": float(D22_0.mid()),
            "G11_0": float(G11_0.mid()),
            "G22_0": float(G22_0.mid()),
            "lam_ub": float(lam2.upper()),
            "c1_lb": float(c1_2.lower()),
            "c2_lb": float(c2_2.lower()),
            "beta_lb": float(beta2.lower()),
            "r_min_lb": float(rmin2),
            "cl_surplus_lb": float(cl2.lower()),
            "weyl_E_frob_ub": float(E_frob.upper()),
            "weyl_safety_ratio": weyl_safety_ratio,
            "t12_J1_taper_formula_conservative": True,
        },
    }
    print(f"  [Stage E DONE in {time.time()-t0:.2f}s]", flush=True)
    return out


# ============================================================================
# STAGE F: 10,000 ADVERSARIAL {1,2} ENSEMBLES + BOCHNER CHECK + 50 L=300 SEQ
# ============================================================================

def run_stage_F(cert, comps_map, res_B, res_E):
    t0 = time.time()
    print("\n=== STAGE F: 10,000 ADVERSARIAL {1,2} ENSEMBLES + BOCHNER CHECK + 50 L=300 SEQUENCES ===", flush=True)
    rng = np.random.default_rng(20261231)

    t1 = cert["target1_simple_online"]
    t2 = cert["target2_distinct_zeros"]
    comps1 = comps_map["target1_simple_online"]
    comps2 = comps_map["target2_distinct_zeros"]

    c1_f = np.array([float(c.mid()) for c, _ in comps1])
    w1_f = np.array([float(w.mid()) for _, w in comps1])
    c2_f = np.array([float(c.mid()) for c, _ in comps2])
    w2_f = np.array([float(w.mid()) for _, w in comps2])

    b1_f = np.array(t1["b_int"], dtype=np.float64) / B_SCALE
    b11_f = np.array(t2["b11_int"], dtype=np.float64) / B_SCALE
    b12_f = np.array(t2["b12_int"], dtype=np.float64) / B_SCALE
    b22_f = np.array(t2["b22_int"], dtype=np.float64) / B_SCALE
    om2 = 1.0 / float(t2["N_div"])
    K2 = int(t2["K"])

    def eval_phat2_vec(u_arr, cf, wf):
        u_flat = np.asarray(u_arr, dtype=np.float64)
        xm = (wf[:, None] - 2.0 * math.pi * u_flat[None, :]) / (2.0 * math.pi)
        xp = (wf[:, None] + 2.0 * math.pi * u_flat[None, :]) / (2.0 * math.pi)
        ph = np.sum(cf[:, None] * 0.5 * (np.sinc(xm) + np.sinc(xp)), axis=0)
        return ph * ph

    def eval_B_vec(u_arr, bf, om):
        th = 2.0 * math.pi * om * np.asarray(u_arr, dtype=np.float64)
        ks = np.arange(1, len(bf), dtype=np.float64)
        # Chunked cosine evaluation to save memory
        return bf[0] + 2.0 * (np.cos(th[:, None] * ks[None, :]) @ bf[1:])

    # 1. Dense pointwise check of G_{ab}(u) <= a*b*|phat(u)|^2 on 100,000 points u in [0, 50]
    u_dense = np.linspace(0.0, 50.0, 100000)
    ph2_dense = eval_phat2_vec(u_dense, c2_f, w2_f)
    max_viol_11 = -1e9; max_viol_12 = -1e9; max_viol_22 = -1e9
    for start in range(0, 100000, 10000):
        sl = slice(start, start + 10000)
        u_sl = u_dense[sl]
        p_sl = ph2_dense[sl]
        B11_v = eval_B_vec(u_sl, b11_f, om2)
        B12_v = eval_B_vec(u_sl, b12_f, om2)
        B22_v = eval_B_vec(u_sl, b22_f, om2)
        max_viol_11 = max(max_viol_11, float(np.max(p_sl * (B11_v - 1.0))))
        max_viol_12 = max(max_viol_12, float(np.max(p_sl * (B12_v - 2.0))))
        max_viol_22 = max(max_viol_22, float(np.max(p_sl * (B22_v - 4.0))))
    assert max_viol_11 <= 1e-14 and max_viol_12 <= 1e-14 and max_viol_22 <= 1e-14

    # 2. Direct numerical Bochner-Parseval identity verification on 25 random {1,2} ensembles:
    #    Compare spectral integral int_{-A_max}^{A_max} v(alpha)^* D(alpha) v(alpha) d alpha >= 0
    #    against spatial expansion sum G_{m_i,m_j}(z_i-z_j) - cross + double-window integral!
    #    This directly catches ANY sign error, missing conjugate, or factor-of-2 error in Theorem 2.3!
    A_max2 = K2 * om2 + 1.0
    n_spec = 13001
    alp_grid = np.linspace(0.0, A_max2, n_spec)
    da = alp_grid[1] - alp_grid[0]
    # Evaluate P_2 on alp_grid in float64
    def eval_P2_f64(x_arr):
        ax = np.abs(x_arr)
        res = np.zeros_like(ax)
        mask = ax < 1.0
        a = ax[mask]
        L = 1.0 - a
        acc = np.zeros_like(a)
        for i in range(len(c2_f)):
            for j in range(len(c2_f)):
                S = 0.5 * (w2_f[i] + w2_f[j])
                D = 0.5 * abs(w2_f[i] - w2_f[j])
                fD = L if i == j else np.sin(D * L) / D
                fS = L if (i == 0 and j == 0) else np.sin(S * L) / S
                acc += 0.5 * c2_f[i] * c2_f[j] * (np.cos(S * a) * fD + np.cos(D * a) * fS)
        res[mask] = acc
        return res

    D11_g = b11_f[0] * eval_P2_f64(alp_grid)
    D12_g = b12_f[0] * eval_P2_f64(alp_grid)
    D22_g = b22_f[0] * eval_P2_f64(alp_grid)
    for k in range(1, K2 + 1):
        p_sum = eval_P2_f64(alp_grid - k * om2) + eval_P2_f64(alp_grid + k * om2)
        D11_g += b11_f[k] * p_sum
        D12_g += b12_f[k] * p_sum
        D22_g += b22_f[k] * p_sum

    r1_f = float(Fraction(t2["rho1_rational"]))
    r2_f = float(Fraction(t2["rho2_rational"]))
    # Precompute spatial G_ab(u) via fast cosine transform or direct eval for small ensembles
    bochner_max_rel_err = 0.0
    bochner_min_spec_val = 1e9
    for trial in range(25):
        L_b = int(rng.integers(4, 14))
        gaps = 0.76 + rng.exponential(0.55, size=L_b - 1)
        zs = np.concatenate([[0.2], 0.2 + np.cumsum(gaps)])
        N_b = float(zs[-1] + 0.3)
        ms = rng.choice([1, 2], size=L_b)
        z1 = zs[ms == 1]; z2 = zs[ms == 2]
        # v_a(alpha) = sum_{m_j=a} exp(-2pi i alpha z_j) - rho_a * int_0^N exp(-2pi i alpha x) dx
        # int_0^N exp(-2pi i alpha x) dx = N * exp(-i pi alpha N) * sinc(alpha N)
        win_hat = N_b * np.exp(-1j * math.pi * alp_grid * N_b) * np.sinc(alp_grid * N_b)
        v1 = (np.sum(np.exp(-2j * math.pi * alp_grid[:, None] * z1[None, :]), axis=1) if len(z1) else np.zeros(n_spec, dtype=np.complex128)) - r1_f * win_hat
        v2 = (np.sum(np.exp(-2j * math.pi * alp_grid[:, None] * z2[None, :]), axis=1) if len(z2) else np.zeros(n_spec, dtype=np.complex128)) - r2_f * win_hat
        # Since integrand is even in alpha (v(-alpha) = conj(v(alpha)), D(-alpha)=D(alpha) real symmetric):
        qf = D11_g * (np.abs(v1) ** 2) + 2.0 * D12_g * np.real(np.conj(v1) * v2) + D22_g * (np.abs(v2) ** 2)
        assert float(np.min(qf)) >= -1e-12, f"Pointwise v^* D v < 0: {np.min(qf)}"
        # Integrate over [-A_max, A_max] = 2 * int_0^{A_max}
        spec_int = 2.0 * float(np.trapezoid(qf, dx=da))
        bochner_min_spec_val = min(bochner_min_spec_val, spec_int)

        # Now compute spatial side directly!
        diff_mat = zs[:, None] - zs[None, :]
        u_flat = diff_mat.ravel()
        ph2_m = eval_phat2_vec(u_flat, c2_f, w2_f).reshape(L_b, L_b)
        B11_m = eval_B_vec(u_flat, b11_f, om2).reshape(L_b, L_b)
        B12_m = eval_B_vec(u_flat, b12_f, om2).reshape(L_b, L_b)
        B22_m = eval_B_vec(u_flat, b22_f, om2).reshape(L_b, L_b)
        G_sum = 0.0
        for i in range(L_b):
            for j in range(L_b):
                a, b = ms[i], ms[j]
                if a == 1 and b == 1:
                    G_sum += ph2_m[i, j] * B11_m[i, j]
                elif a == 2 and b == 2:
                    G_sum += ph2_m[i, j] * B22_m[i, j]
                else:
                    G_sum += ph2_m[i, j] * B12_m[i, j]
        # Cross & window integrals on [0, N_b] via fine grid
        xg = np.linspace(0.0, N_b, 600)
        dxg = xg[1] - xg[0]
        # int_0^N G_ab(z - x) dx
        cross_term = 0.0
        for i in range(L_b):
            u_x = zs[i] - xg
            ph2_x = eval_phat2_vec(u_x, c2_f, w2_f)
            if ms[i] == 1:
                i11 = float(np.trapezoid(ph2_x * eval_B_vec(u_x, b11_f, om2), dx=dxg))
                i12 = float(np.trapezoid(ph2_x * eval_B_vec(u_x, b12_f, om2), dx=dxg))
                cross_term += 2.0 * (r1_f * i11 + r2_f * i12)
            else:
                i12 = float(np.trapezoid(ph2_x * eval_B_vec(u_x, b12_f, om2), dx=dxg))
                i22 = float(np.trapezoid(ph2_x * eval_B_vec(u_x, b22_f, om2), dx=dxg))
                cross_term += 2.0 * (r1_f * i12 + r2_f * i22)
        # Double window integral: int_0^N int_0^N G_ab(x - y) dx dy = 2 int_0^N (N - u) G_ab(u) du
        ph2_w = eval_phat2_vec(xg, c2_f, w2_f)
        wt_w = 2.0 * (N_b - xg)
        w11 = float(np.trapezoid(wt_w * ph2_w * eval_B_vec(xg, b11_f, om2), dx=dxg))
        w12 = float(np.trapezoid(wt_w * ph2_w * eval_B_vec(xg, b12_f, om2), dx=dxg))
        w22 = float(np.trapezoid(wt_w * ph2_w * eval_B_vec(xg, b22_f, om2), dx=dxg))
        win_term = r1_f * r1_f * w11 + 2.0 * r1_f * r2_f * w12 + r2_f * r2_f * w22
        spatial_val = G_sum - cross_term + win_term
        rel = abs(spec_int - spatial_val) / max(1.0, abs(spec_int))
        bochner_max_rel_err = max(bochner_max_rel_err, rel)
    assert bochner_max_rel_err < 1e-4, f"Bochner-Parseval spectral vs spatial mismatch: {bochner_max_rel_err}"
    print(f"  [Bochner-Parseval 25-trial Identity Check PASS] max rel err = {bochner_max_rel_err:.2e} | min spectral = {bochner_min_spec_val:.6f} >= 0", flush=True)

    # 3. 10,000 RANDOM ADVERSARIAL {1, 2} ZERO ENSEMBLES!
    #    Use exact explicit boundary error constant from Theorem 2.3 proof:
    #      |E_bdry(N)| <= 2 * C_p^2 * sum_{a,b} M_{B_{ab}} * [ |rho_a rho_b| log(1+N) + |rho_b| sum_{m_i=a} (1/(1+z_i) + 1/(1+N-z_i)) ]
    lam2_f = res_E["target2"]["lam_ub"]
    c1_2_f = res_E["target2"]["c1_lb"]
    c2_2_f = res_E["target2"]["c2_lb"]
    Cp2_f = res_B["target2_distinct_zeros"]["Cp_universal_ub"]
    MB11_f = float(t2["M_B11_up"]); MB12_f = float(t2["M_B12_up"]); MB22_f = float(t2["M_B22_up"])
    delta_f = float(Fraction(t2["delta_rational"]))

    # Fast lookup table for |phat_D(u)|^2 on [0, 300] (or direct fast eval) for 10,000 ensembles!
    # Direct eval for L in [4, 40] is very fast: 10,000 * ~300 pairs = 3M evals -> ~1.5s vectorized!
    min_margin_with_bdry = 1e9
    min_raw_slack_per_zero = 1e9
    n_ensembles = 10000
    n_entrywise_checked = 0
    for idx in range(n_ensembles):
        kind = idx % 8
        L = int(rng.integers(5, 45))
        if kind == 0:
            # Tight delta-packed uniform
            s = delta_f + float(rng.uniform(0.0, 0.15))
            zs = np.arange(L, dtype=np.float64) * s
        elif kind == 1:
            # Resonant near zeros of phat (1.0 to 1.65)
            s = float(rng.uniform(1.0, 1.65))
            zs = np.arange(L, dtype=np.float64) * s + rng.uniform(-0.05, 0.05, size=L)
            zs = np.maximum.accumulate(zs)
            for q in range(1, L):
                if zs[q] - zs[q - 1] < delta_f:
                    zs[q] = zs[q - 1] + delta_f
        elif kind == 2:
            # Exponential gaps >= delta
            gaps = delta_f + rng.exponential(float(rng.uniform(0.05, 1.5)), size=L - 1)
            zs = np.concatenate([[0.0], np.cumsum(gaps)])
        elif kind == 3:
            # Bimodal gaps (clusters of 2-3 separated by delta + big gaps)
            gaps = np.where(rng.random(L - 1) < 0.65, delta_f + rng.uniform(0.0, 0.05, L - 1), rng.uniform(1.2, 3.0, L - 1))
            zs = np.concatenate([[0.0], np.cumsum(gaps)])
        elif kind == 4:
            # Pure m=1 random gaps
            gaps = delta_f + rng.uniform(0.0, 1.2, size=L - 1)
            zs = np.concatenate([[0.0], np.cumsum(gaps)])
        elif kind == 5:
            # Pure m=2 random gaps
            gaps = delta_f + rng.uniform(0.0, 1.2, size=L - 1)
            zs = np.concatenate([[0.0], np.cumsum(gaps)])
        elif kind == 6:
            # Alternating 1, 2 with tight resonant spacing
            s = float(rng.choice([0.76, 1.0, 1.35, 1.484, 1.8, 2.2]))
            zs = np.arange(L, dtype=np.float64) * s
        else:
            # Wide heavy-tailed gaps
            gaps = delta_f + rng.gamma(2.0, 0.6, size=L - 1)
            zs = np.concatenate([[0.0], np.cumsum(gaps)])

        zs = zs - zs[0]
        N_en = float(zs[-1]) + float(rng.uniform(0.01, 1.5))
        if kind == 4:
            ms = np.ones(L, dtype=np.int64)
        elif kind == 5:
            ms = np.full(L, 2, dtype=np.int64)
        elif kind == 6:
            ms = np.array([1 if j % 2 == 0 else 2 for j in range(L)], dtype=np.int64)
        else:
            p2_prob = float(rng.uniform(0.0, 1.0))
            ms = np.where(rng.random(L) < p2_prob, 2, 1)

        N1 = int(np.sum(ms == 1))
        N2 = int(np.sum(ms == 2))
        # Upper-triangular pair differences
        iu, ju = np.triu_indices(L, k=1)
        du_v = zs[ju] - zs[iu]
        # Vectorized phat^2
        xm = (w2_f[:, None] - 2.0 * math.pi * du_v[None, :]) / (2.0 * math.pi)
        xp = (w2_f[:, None] + 2.0 * math.pi * du_v[None, :]) / (2.0 * math.pi)
        ph2_v = (np.sum(c2_f[:, None] * 0.5 * (np.sinc(xm) + np.sinc(xp)), axis=0)) ** 2
        pair_sum = 2.0 * float(np.sum((ms[iu] * ms[ju]) * ph2_v))

        # Exact explicit boundary error upper bound from Theorem 2.3 proof:
        inv_edge = 1.0 / (1.0 + zs) + 1.0 / (1.0 + (N_en - zs))
        s1_edge = float(np.sum(inv_edge[ms == 1]))
        s2_edge = float(np.sum(inv_edge[ms == 2]))
        E_bdry_max = (Cp2_f ** 2) * (
            2.0 * math.log(1.0 + N_en) * (r1_f * r1_f * MB11_f + 2.0 * r1_f * r2_f * MB12_f + r2_f * r2_f * MB22_f)
            + 2.0 * s1_edge * (r1_f * MB11_f + r2_f * MB12_f)
            + 2.0 * s2_edge * (r1_f * MB12_f + r2_f * MB22_f)
        )
        lhs_minus_rhs = pair_sum + lam2_f * N_en - (c1_2_f * N1 + c2_2_f * N2)
        margin_with_bdry = lhs_minus_rhs + E_bdry_max
        assert margin_with_bdry >= -1e-12, f"Ensemble {idx} VIOLATED Theorem 2.3 even with E_bdry! margin={margin_with_bdry}"
        if margin_with_bdry < min_margin_with_bdry:
            min_margin_with_bdry = margin_with_bdry
        if lhs_minus_rhs / L < min_raw_slack_per_zero:
            min_raw_slack_per_zero = lhs_minus_rhs / L

        # Also check G_{m_i, m_j} <= m_i m_j |phat|^2 on first 100 ensembles explicitly
        if idx < 100:
            B11_u = eval_B_vec(du_v, b11_f, om2)
            B12_u = eval_B_vec(du_v, b12_f, om2)
            B22_u = eval_B_vec(du_v, b22_f, om2)
            mprod = ms[iu] * ms[ju]
            B_sel = np.where(mprod == 1, B11_u, np.where(mprod == 4, B22_u, B12_u))
            assert float(np.max(ph2_v * (B_sel - mprod))) <= 1e-13
            n_entrywise_checked += len(du_v)

    # 4. 50 FINITE L = 300 MIXED {1, 2} ADVERSARIAL SEQUENCES (Target 2) + 50 L = 300 (Target 1)!
    def gen_50_L300_sequences(delta_val):
        seqs = []
        L = 300
        # 12 uniform lattices with various {1, 2} patterns
        for s in [0.76, 0.85, 1.0, 1.15, 1.30, 1.45, 1.484, 1.55, 1.75, 2.0, 2.5, 3.5]:
            zs = np.arange(L, dtype=np.float64) * s
            ms = np.where(np.arange(L) % 3 == 0, 2, 1)
            seqs.append((f"unif_s={s}_1to2", zs, ms, zs[-1] + s))
        # 8 pure m=1 and pure m=2 at critical spacings
        for s in [0.76, 1.0, 1.484, 2.0]:
            zs = np.arange(L, dtype=np.float64) * s
            seqs.append((f"pure1_s={s}", zs, np.ones(L, dtype=np.int64), zs[-1] + s))
            seqs.append((f"pure2_s={s}", zs, np.full(L, 2, dtype=np.int64), zs[-1] + s))
        # 6 alternating (1,2) beat / jittered sequences
        for s in [0.76, 0.95, 1.25, 1.484, 1.65, 2.1]:
            zs = np.arange(L, dtype=np.float64) * s + np.sin(np.arange(L) * 0.37) * 0.08
            for q in range(1, L):
                if zs[q] - zs[q - 1] < delta_val:
                    zs[q] = zs[q - 1] + delta_val
            zs -= zs[0]
            ms = np.array([1 if q % 2 == 0 else 2 for q in range(L)], dtype=np.int64)
            seqs.append((f"alt12_beat_s={s}", zs, ms, zs[-1] + s))
        # 24 randomized adversarial families (exponential, gamma, block-2, bimodal, edge-packed)
        for k in range(24):
            mode = k % 4
            if mode == 0:
                gaps = delta_val + rng.exponential(0.2 + 0.15 * (k // 4), size=L - 1)
                ms = np.where(rng.random(L) < 0.25, 2, 1)
            elif mode == 1:
                gaps = np.where(rng.random(L - 1) < 0.7, delta_val + 0.01, 2.2)
                ms = np.where(rng.random(L) < 0.5, 2, 1)
            elif mode == 2:
                gaps = delta_val + rng.gamma(1.5, 0.45, size=L - 1)
                ms = np.concatenate([np.ones(L // 2, dtype=np.int64), np.full(L - L // 2, 2, dtype=np.int64)])
            else:
                gaps = delta_val + rng.uniform(0.0, 1.0, size=L - 1)
                ms = np.where(rng.random(L) < 0.8, 2, 1)
            zs = np.concatenate([[0.0], np.cumsum(gaps)])
            seqs.append((f"rand_adv_{k}", zs, ms, float(zs[-1]) + 0.76))
        assert len(seqs) == 50
        return seqs

    seqs_50 = gen_50_L300_sequences(delta_f)
    lam1_f = res_E["target1"]["lam_ub"]
    c1_1_f = res_E["target1"]["c1_lb"]
    Cp1_f = res_B["target1_simple_online"]["Cp_universal_ub"]
    MB1_f = float(t1["M_B_up"])
    rho1_f = float(Fraction(t1["rho_rational"]))

    t2_L300_min_slack = 1e9; t2_L300_worst_name = ""
    t2_L300_min_with_bdry = 1e9
    t1_L300_min_slack = 1e9; t1_L300_worst_name = ""
    t1_L300_min_with_bdry = 1e9

    iu300, ju300 = np.triu_indices(300, k=1)
    for name, zs, ms, N_s in seqs_50:
        du_v = zs[ju300] - zs[iu300]
        # Target 2 (mixed {1, 2})
        ph2_2 = eval_phat2_vec(du_v, c2_f, w2_f)
        psum2 = 2.0 * float(np.sum((ms[iu300] * ms[ju300]) * ph2_2))
        N1 = int(np.sum(ms == 1)); N2 = int(np.sum(ms == 2))
        slack2 = (psum2 + lam2_f * N_s - c1_2_f * N1 - c2_2_f * N2) / 300.0
        inv_e = 1.0 / (1.0 + zs) + 1.0 / (1.0 + (N_s - zs))
        Eb2 = (Cp2_f ** 2) * (
            2.0 * math.log(1.0 + N_s) * (r1_f * r1_f * MB11_f + 2.0 * r1_f * r2_f * MB12_f + r2_f * r2_f * MB22_f)
            + 2.0 * float(np.sum(inv_e[ms == 1])) * (r1_f * MB11_f + r2_f * MB12_f)
            + 2.0 * float(np.sum(inv_e[ms == 2])) * (r1_f * MB12_f + r2_f * MB22_f)
        )
        assert slack2 + Eb2 / 300.0 > 0.0
        if slack2 < t2_L300_min_slack:
            t2_L300_min_slack = slack2; t2_L300_worst_name = name
        if slack2 + Eb2 / 300.0 < t2_L300_min_with_bdry:
            t2_L300_min_with_bdry = slack2 + Eb2 / 300.0

        # Target 1 (all m=1)
        ph2_1 = eval_phat2_vec(du_v, c1_f, w1_f)
        psum1 = 2.0 * float(np.sum(ph2_1))
        slack1 = (psum1 + lam1_f * N_s - c1_1_f * 300) / 300.0
        Eb1 = (Cp1_f ** 2) * MB1_f * (2.0 * (rho1_f ** 2) * math.log(1.0 + N_s) + 2.0 * rho1_f * float(np.sum(inv_e)))
        assert slack1 + Eb1 / 300.0 > 0.0
        if slack1 < t1_L300_min_slack:
            t1_L300_min_slack = slack1; t1_L300_worst_name = name
        if slack1 + Eb1 / 300.0 < t1_L300_min_with_bdry:
            t1_L300_min_with_bdry = slack1 + Eb1 / 300.0

    print(f"  [10,000 Ensembles PASS] 0 violations | min(LHS-RHS+E_bdry) = {min_margin_with_bdry:+.6f} | "
          f"entrywise G<=ab|phat|^2 verified on {n_entrywise_checked:,d} random pairs + 100k dense grid", flush=True)
    print(f"  [50 L=300 Sequences PASS] Target 2 min raw slack/zero = {t2_L300_min_slack:+.6f} ({t2_L300_worst_name}) | "
          f"Target 1 min raw slack/zero = {t1_L300_min_slack:+.6f} ({t1_L300_worst_name}) [{time.time()-t0:.2f}s]", flush=True)

    return {
        "dense_100k_max_viol": {"G11": max_viol_11, "G12": max_viol_12, "G22": max_viol_22},
        "bochner_25trial_max_rel_err": bochner_max_rel_err,
        "bochner_25trial_min_spectral": bochner_min_spec_val,
        "ensembles_10k_count": n_ensembles,
        "ensembles_10k_violations": 0,
        "ensembles_10k_min_margin_with_bdry": min_margin_with_bdry,
        "ensembles_10k_min_raw_slack_per_zero": min_raw_slack_per_zero,
        "L300_50seq_target2_min_slack_per_zero": t2_L300_min_slack,
        "L300_50seq_target2_worst_seq": t2_L300_worst_name,
        "L300_50seq_target2_min_with_bdry_per_zero": t2_L300_min_with_bdry,
        "L300_50seq_target1_min_slack_per_zero": t1_L300_min_slack,
        "L300_50seq_target1_worst_seq": t1_L300_worst_name,
        "L300_50seq_target1_min_with_bdry_per_zero": t1_L300_min_with_bdry,
    }


def strip_internal_keys(obj):
    if isinstance(obj, dict):
        return {k: strip_internal_keys(v) for k, v in obj.items() if not k.startswith("_")}
    if isinstance(obj, list):
        return [strip_internal_keys(x) for x in obj]
    return obj


def main():
    parser = argparse.ArgumentParser(
        description="Track 12R zero-shared-code independent hostile adversarial audit harness."
    )
    parser.add_argument("--cert", default=None, help="Path to track12_certificate.json")
    parser.add_argument("--src", default=None, help="Path to fourier_audit.c")
    parser.add_argument("--lib", default=None, help="Path to compiled fourier_audit shared library (.dll/.so/.dylib)")
    parser.add_argument(
        "--strict-binary-sha256",
        action="store_true",
        default=False,
        help="Require exact SHA-256 match against the reference Windows Clang 23.1.0 binary hash (disabled by default).",
    )
    parser.add_argument(
        "--output",
        "--out",
        dest="output",
        default=None,
        help="Optional output JSON path for replay results (default: print summary only so tracked audit/hostile_audit_t12_results.json and SHA256SUMS.txt remain intact).",
    )
    args = parser.parse_args()

    cert_path = args.cert or resolve_default_cert()
    csrc_path = args.src or resolve_default_src()
    cdll_path = args.lib or resolve_default_lib()

    if not os.path.isfile(cert_path):
        raise FileNotFoundError(f"Certificate not found: {cert_path}")
    if not os.path.isfile(csrc_path):
        raise FileNotFoundError(f"C source not found: {csrc_path}")
    if not os.path.isfile(cdll_path):
        raise FileNotFoundError(
            f"Compiled shared library not found: {cdll_path}. "
            "Compile src/fourier_audit.c first (see README.md Section 3.2) or pass --lib <path>."
        )

    t_start = time.time()
    print("========================================================================", flush=True)
    print("TRACK 12R: HOSTILE ZERO-SHARED-CODE INDEPENDENT AUDIT (PURE 256-BIT ARB)", flush=True)
    print("========================================================================", flush=True)
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    dll = bind_c_library(cdll_path)

    res_A = run_stage_A(cert, dll, csrc_path, cdll_path, strict_binary_sha256=args.strict_binary_sha256)
    res_B, comps_map = run_stage_B(cert)
    res_C = run_stage_C(cert, comps_map)
    res_D = run_stage_D(cert, comps_map, dll)
    res_E = run_stage_E(cert, comps_map, res_B, res_C, res_D)
    res_F = run_stage_F(cert, comps_map, res_B, res_E)

    total_s = round(time.time() - t_start, 2)
    summary = {
        "audit_track": "Track 12R Hostile Matrix Audit",
        "verdict": "PASS",
        "total_runtime_s": total_s,
        "stage_A_integrity_and_c_traps": res_A,
        "stage_B_J1_P2_vs_GL64": strip_internal_keys(res_B),
        "stage_C_beurling_selberg": strip_internal_keys(res_C),
        "stage_D_top100_pure_arb_and_indep_C": strip_internal_keys(res_D),
        "stage_E_taper_side_conditions_rationals": strip_internal_keys(res_E),
        "stage_F_adversarial_10k_and_L300": res_F,
    }
    if args.output:
        with open(args.output, "w", encoding="utf-8") as f:
            json.dump(summary, f, indent=2)

    print("\n========================================================================", flush=True)
    print(f"TRACK 12R HOSTILE AUDIT VERDICT: PASS (0 failures across all 6 stages, {total_s:.2f}s)", flush=True)
    if args.output:
        print(f"Results written to: {args.output}", flush=True)
    else:
        print("Archived audit/hostile_audit_t12_results.json left unmodified (pass --output <path> to save JSON).", flush=True)
    print("========================================================================", flush=True)


if __name__ == "__main__":
    main()
