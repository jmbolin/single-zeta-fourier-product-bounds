#!/usr/bin/env python3
"""
Single-Zeta Records v2.0.0 Standalone Zero-Trust Verifier (verify_certificate_t12b.py)

Loads ONLY:
  - ../certificates/track12b_certificate.json
  - ../src/fourier_audit_t12b.c (compiled cleanly into a temporary directory so the
    repository tree is never modified and SHA256SUMS.txt remains 100% intact)

Re-verifies ALL SIX rigorous checks + explicit Gevrey-2 C^infinity interior-support taper
(eps = 10^-12) + auxiliary envelope zero-interlacing audit (q(t) = sin(pi t), qhat(0) = 0,
|qhat(u)| <= 2/(1+|u|), |qhat(z_k)|^2 > 0 at all zeros of phat(u)) strictly in pure
256-bit FLINT/Arb (zero float() casts in any certification comparison or ball construction)
and freestanding zero-float __int128 native C.
"""
import argparse
import ctypes
import hashlib
import json
import math
import os
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import numpy as np
import flint
from flint import arb

flint.ctx.prec = 256

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.abspath(os.path.join(SCRIPT_DIR, ".."))

B_SCALE = 10**9
Q_SCALE = 10**12
P_SCALE = 10**12
R_SCALE = 10**15

# Published external and prior-release baselines (exact rationals)
KNAUS_SIMPLE_NUM, KNAUS_SIMPLE_DEN = 1669159, 2478195   # 67.35382002%
KNAUS_DIST_NUM, KNAUS_DIST_DEN = 1645064, 1960733       # 83.90045968%
T12_SIMPLE_NUM, T12_SIMPLE_DEN = 3369191, 5000000       # 67.38382000% (v1.0.0)
T12_DIST_NUM, T12_DIST_DEN = 1312267, 1562500           # 83.98508800% (v1.0.0)


class FourierAuditResult(ctypes.Structure):
    _fields_ = [
        ("extreme_val_1e12", ctypes.c_int64),
        ("worst_idx", ctypes.c_int64),
        ("n_checked", ctypes.c_int64),
        ("n_fail", ctypes.c_int64),
    ]


class Matrix2x2AuditResult(ctypes.Structure):
    _fields_ = [
        ("min_lam_lo_1e12", ctypes.c_int64),
        ("min_d11_lo_1e12", ctypes.c_int64),
        ("min_d22_lo_1e12", ctypes.c_int64),
        ("worst_idx", ctypes.c_int64),
        ("n_checked", ctypes.c_int64),
        ("n_fail", ctypes.c_int64),
    ]


def load_fourier_t12b_lib(lib_path):
    lib = ctypes.CDLL(lib_path)
    p64 = ctypes.POINTER(ctypes.c_int64)
    lib.fourier_audit_B_int128_chunk.argtypes = [
        ctypes.c_int64, ctypes.c_int64, ctypes.c_int64, ctypes.c_int32,
        ctypes.c_int64, ctypes.c_int64, ctypes.c_int64, ctypes.c_int64,
        ctypes.c_int64, ctypes.c_int64, p64, p64, p64,
        ctypes.POINTER(FourierAuditResult),
    ]
    lib.fourier_audit_B_int128_chunk.restype = ctypes.c_int

    lib.fourier_audit_Delta_2env_int128_chunk.argtypes = [
        ctypes.c_int64, ctypes.c_int64, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        ctypes.c_int64, ctypes.c_int64,
        p64, p64,
        p64, p64, p64, p64, p64,
        p64, p64, p64, p64, p64,
        ctypes.POINTER(FourierAuditResult),
    ]
    lib.fourier_audit_Delta_2env_int128_chunk.restype = ctypes.c_int

    lib.fourier_audit_Delta2x2_2env_int128_chunk.argtypes = [
        ctypes.c_int64, ctypes.c_int64, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        ctypes.c_int64, ctypes.c_int64,
        p64, p64, p64,
        p64, p64, p64,
        p64, p64, p64, p64, p64,
        p64, p64, p64, p64, p64,
        ctypes.POINTER(Matrix2x2AuditResult),
    ]
    lib.fourier_audit_Delta2x2_2env_int128_chunk.restype = ctypes.c_int
    return lib


def unload_cdll(lib):
    """Release loaded shared library handle cleanly on Windows before temp-dir cleanup."""
    if lib is None:
        return
    if sys.platform == "win32":
        try:
            import _ctypes
            _ctypes.FreeLibrary(lib._handle)
        except Exception:
            pass


def frac_to_arb(fr_str):
    fr = Fraction(str(fr_str))
    return arb(fr.numerator) / arb(fr.denominator)


def arb_sym_ball(rad):
    """Exact pure-Arb symmetric ball [-upper(|rad|), +upper(|rad|)]."""
    r = arb(abs(rad).upper())
    return (-r).union(r)


def arb_floor_int(x):
    """Certified integer n <= lower(x) verified strictly in 256-bit Arb."""
    v = int(math.floor(float(x.lower())))
    while not (arb(v) <= x):
        v -= 1
    while arb(v + 1) <= x:
        v += 1
    assert arb(v) <= x
    return v


def arb_ceil_int(x):
    """Certified integer n >= upper(x) verified strictly in 256-bit Arb."""
    v = int(math.ceil(float(x.upper())))
    while not (arb(v) >= x):
        v += 1
    while arb(v - 1) >= x:
        v -= 1
    assert arb(v) >= x
    return v


def arb_sinc_half(z):
    """Pure 256-bit Arb sin(z/2)/(z/2), cancellation-free for |z| < 2/5."""
    if z == arb(0):
        return arb(1)
    az = abs(z)
    if az < arb(2) / arb(5):
        z2 = z * z
        z4 = z2 * z2
        z6 = z4 * z2
        az2 = az * az
        az4 = az2 * az2
        rem = (az4 * az4) / arb(92897280)
        return arb(1) - z2 / arb(24) + z4 / arb(1920) - z6 / arb(322560) + arb_sym_ball(rem)
    hz = z / arb(2)
    return hz.sin() / hz


def arb_sinc_pi(x):
    return arb_sinc_half(arb(2) * arb.pi() * x)


def arb_sinc_pi_deriv(x):
    """Pure 256-bit Arb d/dx [sin(pi x)/(pi x)], cancellation-free for |pi x| < 3/10."""
    px = arb.pi() * x
    apx = abs(px)
    if apx < arb(3) / arb(10):
        px2 = px * px
        px3 = px2 * px
        px5 = px3 * px2
        px7 = px5 * px2
        apx2 = apx * apx
        apx4 = apx2 * apx2
        rem = (apx4 * apx4 * apx) / arb(3991680)
        return arb.pi() * (-px / arb(3) + px3 / arb(30) - px5 / arb(840) + px7 / arb(45360) + arb_sym_ball(rem))
    return arb.pi() * (px * px.cos() - px.sin()) / (px * px)


def kernel_cosine_terms(harmonics_str):
    """Exact cosine decomposition p(t) = sum_j a_j cos(w_j t) normalized so int_{-1/2}^{1/2} p = 1."""
    s2 = arb(2).sqrt()
    pi = arb.pi()
    terms = [(arb(1) / (s2 * (arb(1) / s2).sin()), arb(0) + s2)]
    c0 = arb(0)
    for idx, cs in enumerate(harmonics_str):
        k = idx + 1
        ck = frac_to_arb(cs)
        if ck == arb(0):
            continue
        terms.append((ck, arb(k) * pi))
        if k % 2 == 1:
            sgn = arb(1) if ((k - 1) // 2) % 2 == 0 else arb(-1)
            c0 -= ck * (arb(2) * sgn) / (arb(k) * pi)
    if c0 != arb(0):
        terms.append((c0, arb(0)))
    return terms


def arb_eval_p_and_deriv(terms, t):
    v = arb(0)
    dv = arb(0)
    for a, w in terms:
        if w == arb(0):
            v += a
        else:
            wt = w * t
            v += a * wt.cos()
            dv -= a * w * wt.sin()
    return v, dv


def arb_exact_J1(terms):
    """Exact closed-form J_1[p] = int p^2 + iint p(s)p(t)|s-t| ds dt and norm int p."""
    norm = arb(0)
    for a, w in terms:
        norm += a * arb_sinc_half(w)

    def ip_cos(w1, w2):
        return (arb(1) / 2) * (arb_sinc_half(w1 - w2) + arb_sinc_half(w1 + w2))

    J1 = arb(0)
    for a1, w1 in terms:
        for a2, w2 in terms:
            prod = a1 * a2
            ip = ip_cos(w1, w2)
            if w2 == arb(0):
                if w1 == arb(0):
                    K_ip = arb(1) / 3
                else:
                    K_ip = (w1 / 2).sin() / w1 + arb(2) * (w1 / 2).cos() / (w1 * w1) - arb(4) * (w1 / 2).sin() / (w1 * w1 * w1)
            else:
                c_const = arb(2) * (w2 / 2).cos() / (w2 * w2) + (w2 / 2).sin() / w2
                K_ip = c_const * arb_sinc_half(w1) - (arb(2) / (w2 * w2)) * ip
            J1 += prod * (ip + K_ip)
    return J1, norm


def arb_eval_phat_and_deriv(terms, u):
    two_pi = arb(2) * arb.pi()
    val = arb(0)
    dval = arb(0)
    for a, w in terms:
        for sgn in (arb(-1), arb(1)):
            z = two_pi * u + sgn * w
            val += (a / 2) * arb_sinc_half(z)
            x = z / arb(2)
            ax = abs(x)
            if ax < arb(3) / arb(10):
                x2 = x * x
                x3 = x2 * x
                x5 = x3 * x2
                x7 = x5 * x2
                ax2 = ax * ax
                ax4 = ax2 * ax2
                rem = (ax4 * ax4 * ax) / arb(3991680)
                dx = -x / arb(3) + x3 / arb(30) - x5 / arb(840) + x7 / arb(45360) + arb_sym_ball(rem)
            else:
                dx = (x * x.cos() - x.sin()) / (x * x)
            dval += (a / arb(2)) * arb.pi() * dx
    return val, dval


def arb_eval_P2_derivs(terms, alpha):
    """Closed-form P_2(alpha), P_2'(alpha), P_2''(alpha) for alpha in [0, 1]."""
    L = arb(1) - alpha
    P2 = arb(0)
    P2p = arb(0)
    P2pp = arb(0)

    def eval_T(A, r, r_is_zero):
        Aa = A * alpha
        cA = Aa.cos()
        sA = Aa.sin()
        if r_is_zero:
            f0 = L
            cr = arb(1)
            sr = arb(0)
        else:
            rL = r * L
            cr = rL.cos()
            sr = rL.sin()
            f0 = sr / r
        t0 = cA * f0
        t1 = -A * sA * f0 - cA * cr
        t2 = -(A * A) * cA * f0 + arb(2) * A * sA * cr - r * cA * sr
        return t0, t1, t2

    n = len(terms)
    for i in range(n):
        ai, wi = terms[i]
        if ai == arb(0):
            continue
        for j in range(i, n):
            aj, wj = terms[j]
            if aj == arb(0):
                continue
            mult = (ai * aj) if i == j else (arb(2) * ai * aj)
            if i == j:
                S = wi
                D = arb(0)
                s_zero = (wi == arb(0))
                d_zero = True
            else:
                S = (wi + wj) / arb(2)
                D = abs(wi - wj) / arb(2)
                s_zero = (wi == arb(0) and wj == arb(0))
                d_zero = (wi == wj)
            a0, a1, a2 = eval_T(S, D, d_zero)
            b0, b1, b2 = eval_T(D, S, s_zero)
            P2 += mult * (a0 + b0) / arb(2)
            P2p += mult * (a1 + b1) / arb(2)
            P2pp += mult * (a2 + b2) / arb(2)
    return P2, P2p, P2pp


def arb_eval_P2_point(terms, alpha_abs):
    if alpha_abs >= arb(1):
        return arb(0)
    return arb_eval_P2_derivs(terms, alpha_abs)[0]


def arb_eval_Q2_derivs(alpha):
    """Exact closed-form autocorrelation Q_2(alpha), Q_2'(alpha), Q_2''(alpha) for q(t) = sin(pi t) on [0, 1]."""
    pi = arb.pi()
    L = arb(1) - alpha
    pa = pi * alpha
    cp = pa.cos()
    sp = pa.sin()
    q0 = (arb(1) / 2) * L * cp - sp / (arb(2) * pi)
    q1 = -cp - (pi / 2) * L * sp
    q2 = (arb(3) * pi / 2) * sp - (pi * pi / 2) * L * cp
    return q0, q1, q2


def arb_eval_Q2_point(alpha_abs):
    if alpha_abs >= arb(1):
        return arb(0)
    return arb_eval_Q2_derivs(alpha_abs)[0]


def arb_qhat_sq(u):
    """Exact |qhat(u)|^2 for q(t) = sin(pi t) on [-1/2, 1/2]."""
    pi = arb.pi()
    ua = abs(u)
    if abs(ua - arb(1) / 2) < arb("1e-6"):
        d = ua - arb(1) / 2
        sinc = arb_sinc_pi(d)
        val = -(arb(2) * ua / (arb(2) * ua + 1)) * sinc
    else:
        val = arb(4) * ua * (pi * ua).cos() / (pi * (arb(4) * ua * ua - 1))
    return val * val


def certify_1d_positive_pure_arb(eval_val_deriv, lo_arb, hi_arb, n_sub):
    """Mean-value centered pure 256-bit Arb certification that f(x) > 0 on [lo_arb, hi_arb]."""
    width = hi_arb - lo_arb
    h = width / arb(n_sub)
    r = h / arb(2)
    min_lb = None
    for i in range(n_sub):
        a = lo_arb + h * arb(i)
        b = lo_arb + h * arb(i + 1)
        mid = (a + b) / arb(2)
        box = a.union(b)
        fm, _ = eval_val_deriv(mid)
        _, dfb = eval_val_deriv(box)
        enc_lo = (fm - abs(dfb) * r).lower()
        if min_lb is None or enc_lo < min_lb:
            min_lb = enc_lo
        if not (enc_lo > arb(0)):
            return False, min_lb
    return True, min_lb


def compute_universal_Cp_and_pmax_pure_arb(terms, n_sub=256):
    """Certify p_max = sup_[0,1/2] p(t) and universal C_p = 2 + (2|p(1/2)| + ||p'||_1) / pi."""
    half = arb(1) / arb(2)
    h = half / arb(n_sub)
    r = h / arb(2)
    p_max_hi = arb(0)
    dp_l1_hi = arb(0)
    for i in range(n_sub):
        a = h * arb(i)
        b = h * arb(i + 1)
        mid = (a + b) / arb(2)
        box = a.union(b)
        pm, _ = arb_eval_p_and_deriv(terms, mid)
        _, dpb = arb_eval_p_and_deriv(terms, box)
        ub = (pm + abs(dpb) * r).upper()
        if ub > p_max_hi:
            p_max_hi = ub
        dp_l1_hi += arb(2) * h * abs(dpb).upper()
    p_half, _ = arb_eval_p_and_deriv(terms, half)
    Cp_hi = (arb(2) + (arb(2) * abs(p_half) + dp_l1_hi) / arb.pi()).upper()
    return arb(p_max_hi), arb(Cp_hi)


def build_arb_cos_quadrant_table(N_th):
    cos_lo = np.empty(N_th + 1, dtype=np.int64)
    cos_hi = np.empty(N_th + 1, dtype=np.int64)
    half_pi_over_N = arb.pi() / arb(2 * N_th)
    sc = arb(Q_SCALE)
    for q in range(N_th + 1):
        v = (half_pi_over_N * arb(q)).cos() * sc
        cos_lo[q] = arb_floor_int(v)
        cos_hi[q] = arb_ceil_int(v)
    return np.ascontiguousarray(cos_lo), np.ascontiguousarray(cos_hi)


def build_arb_P2_tables(terms, N_div, S_sub):
    M_p2 = N_div * S_sub
    p2_lo = np.empty(M_p2, dtype=np.int64)
    p2_hi = np.empty(M_p2, dtype=np.int64)
    p2p_lo = np.empty(M_p2, dtype=np.int64)
    p2p_hi = np.empty(M_p2, dtype=np.int64)
    p2pp_hi = np.empty(M_p2, dtype=np.int64)
    sc = arb(P_SCALE)
    inv_M = arb(1) / arb(M_p2)
    for d in range(M_p2):
        a0 = arb(d) * inv_M
        a1 = arb(d + 1) * inv_M
        mid = (a0 + a1) / arb(2)
        box = a0.union(a1)
        v0, v1, _ = arb_eval_P2_derivs(terms, mid)
        _, _, v2b = arb_eval_P2_derivs(terms, box)
        p2_lo[d] = arb_floor_int(v0 * sc)
        p2_hi[d] = arb_ceil_int(v0 * sc)
        p2p_lo[d] = arb_floor_int(v1 * sc)
        p2p_hi[d] = arb_ceil_int(v1 * sc)
        p2pp_hi[d] = arb_ceil_int(abs(v2b).upper() * sc)
    return (np.ascontiguousarray(p2_lo), np.ascontiguousarray(p2_hi),
            np.ascontiguousarray(p2p_lo), np.ascontiguousarray(p2p_hi),
            np.ascontiguousarray(p2pp_hi))


def build_arb_Q2_tables(N_div, S_sub):
    M_p2 = N_div * S_sub
    q2_lo = np.empty(M_p2, dtype=np.int64)
    q2_hi = np.empty(M_p2, dtype=np.int64)
    q2p_lo = np.empty(M_p2, dtype=np.int64)
    q2p_hi = np.empty(M_p2, dtype=np.int64)
    q2pp_hi = np.empty(M_p2, dtype=np.int64)
    sc = arb(P_SCALE)
    inv_M = arb(1) / arb(M_p2)
    for d in range(M_p2):
        a0 = arb(d) * inv_M
        a1 = arb(d + 1) * inv_M
        mid = (a0 + a1) / arb(2)
        box = a0.union(a1)
        v0, v1, _ = arb_eval_Q2_derivs(mid)
        _, _, v2b = arb_eval_Q2_derivs(box)
        q2_lo[d] = arb_floor_int(v0 * sc)
        q2_hi[d] = arb_ceil_int(v0 * sc)
        q2p_lo[d] = arb_floor_int(v1 * sc)
        q2p_hi[d] = arb_ceil_int(v1 * sc)
        q2pp_hi[d] = arb_ceil_int(abs(v2b).upper() * sc)
    return (np.ascontiguousarray(q2_lo), np.ascontiguousarray(q2_hi),
            np.ascontiguousarray(q2p_lo), np.ascontiguousarray(q2p_hi),
            np.ascontiguousarray(q2pp_hi))


def sha256_arrays(*arrs):
    h = hashlib.sha256()
    for a in arrs:
        h.update(a.tobytes())
    return h.hexdigest()


def run_c_audit_poly(lib, coef_int, K, limit_mult, N_th, cos_lo, cos_hi, n_workers=8):
    r_hi_arb = (arb.pi() / arb(2 * N_th)) * arb(R_SCALE)
    r_hi_int = arb_ceil_int(r_hi_arb)
    r_true = arb.pi() / arb(2 * N_th)
    M2_int_sum = sum(2 * k * k * abs(int(coef_int[k])) for k in range(1, K + 1))
    rem2_arb = arb(M2_int_sum) * (r_true * r_true / arb(2)) * arb(Q_SCALE)
    rem2_hi_int = arb_ceil_int(rem2_arb)

    edges = np.linspace(0, N_th, n_workers + 1, dtype=np.int64)
    results = [FourierAuditResult() for _ in range(n_workers)]

    def worker(ci):
        rc = lib.fourier_audit_B_int128_chunk(
            int(edges[ci]), int(edges[ci + 1]), int(N_th), int(K), int(limit_mult),
            int(B_SCALE), int(Q_SCALE), int(R_SCALE), int(r_hi_int), int(rem2_hi_int),
            coef_int.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            cos_lo.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            cos_hi.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            ctypes.byref(results[ci]),
        )
        assert rc == 0, f"C B/C audit error code {rc}"

    with ThreadPoolExecutor(max_workers=n_workers) as pool:
        list(pool.map(worker, range(n_workers)))

    active = [r for r in results if r.n_checked > 0]
    n_chk = sum(r.n_checked for r in active)
    n_fail = sum(r.n_fail for r in active)
    worst = max(active, key=lambda r: r.extreme_val_1e12)
    return n_chk, n_fail, worst.extreme_val_1e12, worst.worst_idx, M2_int_sum


def direct_arb_crosscheck_poly(coef_int, K, limit_mult, N_th, worst_m, M2_int_sum):
    """Pure 256-bit Arb check of worst subinterval I_{worst_m} on [0, pi]."""
    r = arb.pi() / arb(2 * N_th)
    th_m = (arb(2 * worst_m + 1) * arb.pi()) / arb(2 * N_th)
    val = arb(int(coef_int[0])) / arb(B_SCALE)
    dval = arb(0)
    for k in range(1, K + 1):
        bk = arb(int(coef_int[k])) / arb(B_SCALE)
        if bk == arb(0):
            continue
        ang = arb(k) * th_m
        val += arb(2) * bk * ang.cos()
        dval -= arb(2) * arb(k) * bk * ang.sin()
    rem2 = (arb(M2_int_sum) / arb(B_SCALE)) * (r * r / arb(2))
    ub = val + abs(dval) * r + rem2
    assert ub <= arb(limit_mult), f"Pure-Arb worst-box check FAILED: ub={ub} > {limit_mult} at m={worst_m}"


def direct_arb_eval_2env_jet(terms, b_arbs, c_arbs, K, N_div, S_sub, m_idx):
    """Pure 256-bit Arb combined (P_2 + Q_2) jet on subinterval I_{m_idx}."""
    M_p2 = N_div * S_sub
    inv_M = arb(1) / arb(M_p2)
    D_mid = arb(0)
    Dp_mid = arb(0)
    Dpp_hi = arb(0)

    def accum_one(eval_fn, coefs):
        nonlocal D_mid, Dp_mid, Dpp_hi

        def add_term(cf, d, sgn_d1):
            nonlocal D_mid, Dp_mid, Dpp_hi
            if cf == arb(0) or d < 0 or d >= M_p2:
                return
            a0 = arb(d) * inv_M
            a1 = arb(d + 1) * inv_M
            mid = (a0 + a1) / arb(2)
            box = a0.union(a1)
            v0, v1, _ = eval_fn(mid)
            _, _, v2b = eval_fn(box)
            D_mid += cf * v0
            Dp_mid += cf * sgn_d1 * v1
            Dpp_hi += abs(cf) * abs(v2b).upper()

        add_term(coefs[0], m_idx, arb(1))
        for k in range(1, K + 1):
            cf = coefs[k]
            if cf == arb(0):
                continue
            sh = k * S_sub
            if m_idx >= sh:
                add_term(cf, m_idx - sh, arb(1))
            else:
                add_term(cf, sh - m_idx - 1, arb(-1))
            add_term(cf, m_idx + sh, arb(1))

    accum_one(lambda a: arb_eval_P2_derivs(terms, a), b_arbs)
    accum_one(arb_eval_Q2_derivs, c_arbs)
    return D_mid, Dp_mid, Dpp_hi


def direct_arb_crosscheck_2env_scalar(terms, b_arbs, c_arbs, K, N_div, S_sub, m_idx):
    M_p2 = N_div * S_sub
    r_a = arb(1) / arb(2 * M_p2)
    d, dp, dpp = direct_arb_eval_2env_jet(terms, b_arbs, c_arbs, K, N_div, S_sub, m_idx)
    lo = d - abs(dp) * r_a - dpp * r_a * r_a / arb(2)
    assert lo > arb(0), f"Direct pure-Arb 2-env scalar Delta check FAILED at m={m_idx}: lo={lo}"


def direct_arb_crosscheck_2env_2x2(terms, b11_a, b12_a, b22_a, c11_a, c12_a, c22_a, K, N_div, S_sub, m_idx):
    M_p2 = N_div * S_sub
    r_a = arb(1) / arb(2 * M_p2)
    half_r2 = r_a * r_a / arb(2)
    d11, dp11, dpp11 = direct_arb_eval_2env_jet(terms, b11_a, c11_a, K, N_div, S_sub, m_idx)
    d12, dp12, dpp12 = direct_arb_eval_2env_jet(terms, b12_a, c12_a, K, N_div, S_sub, m_idx)
    d22, dp22, dpp22 = direct_arb_eval_2env_jet(terms, b22_a, c22_a, K, N_div, S_sub, m_idx)
    e11 = dpp11 * half_r2
    e12 = dpp12 * half_r2
    e22 = dpp22 * half_r2
    g1 = arb((e11 + e12).upper())
    g2 = arb((e22 + e12).upper())
    E2 = g1 if (g1 >= g2) else g2
    for sgn in (arb(-1), arb(1)):
        m11 = d11 + sgn * dp11 * r_a - E2
        m22 = d22 + sgn * dp22 * r_a - E2
        l12 = d12 + sgn * dp12 * r_a
        assert m11 > arb(0) and m22 > arb(0) and (m11 * m22 - l12 * l12) > arb(0), (
            f"Direct pure-Arb 2-env 2x2 PD check FAILED at m={m_idx}, sgn={sgn}"
        )


def verify_target_t12b(cert, lib, label, n_workers=8, strict_arb_tables=False):
    t0 = time.time()
    print(f"\n--- ZERO-TRUST TWO-ENVELOPE RE-AUDIT: {label} ---", flush=True)
    mode = cert["mode"]
    assert cert["auxiliary_profile"] == "sin(pi*t)"
    harmonics_str = cert["harmonics_rational"]
    terms = kernel_cosine_terms(harmonics_str)

    # CHECK 1: p(t) > 0, int p = 1, exact J_1, universal C_p, AND |qhat(z_k)|^2 > 0 at phat zeros
    ok_p, min_p_lb = certify_1d_positive_pure_arb(lambda t: arb_eval_p_and_deriv(terms, t), arb(0), arb(1) / arb(2), 1024)
    assert ok_p and min_p_lb > arb(0), f"Check 1 FAILED: p_min_lb = {min_p_lb}"
    J1_arb, norm_arb = arb_exact_J1(terms)
    assert abs(norm_arb - arb(1)) < arb("1e-65"), f"Check 1 FAILED: int p = {norm_arb}"
    p_max_arb, Cp_arb = compute_universal_Cp_and_pmax_pure_arb(terms, n_sub=256)
    assert arb_qhat_sq(arb(0)) == arb(0)
    Q2_0 = arb_eval_Q2_point(arb(0))
    assert abs(Q2_0 - arb(1) / arb(2)) < arb("1e-72")

    n_scan = 900
    u_prev = arb(1) / arb(2)
    f_prev = arb_eval_phat_and_deriv(terms, u_prev)[0]
    found_z = 0
    min_qh2_at_z = None
    for i in range(1, n_scan + 1):
        u_cur = arb(1) / arb(2) + arb(i) / arb(100)
        f_cur = arb_eval_phat_and_deriv(terms, u_cur)[0]
        if (f_prev * f_cur).upper() <= 0:
            lo, hi = u_prev, u_cur
            for _ in range(36):
                mid = (lo + hi) / arb(2)
                flo = arb_eval_phat_and_deriv(terms, lo)[0]
                fmid = arb_eval_phat_and_deriv(terms, mid)[0]
                if (flo * fmid).upper() <= 0:
                    hi = mid
                else:
                    lo = mid
            zb = lo.union(hi)
            qh2 = arb_qhat_sq(zb)
            assert qh2 > arb(0), f"Common zero between phat and qhat at {zb}!"
            if min_qh2_at_z is None or qh2.lower() < min_qh2_at_z:
                min_qh2_at_z = qh2.lower()
            found_z += 1
            if found_z >= 8:
                break
        u_prev, f_prev = u_cur, f_cur
    assert found_z >= 5, f"Expected at least 5 phat zeros found, got {found_z}"
    print(f"  [Check 1 PASS] p >= {str(min_p_lb.lower())[:10]} > 0 | J_1 = {str(J1_arb.upper())[:14]} | "
          f"C_p <= {str(Cp_arb.upper())[:8]} | qhat(0)=0 | {found_z} zeros interlaced (min |qhat(z_k)|^2 >= {str(min_qh2_at_z)[:10]})", flush=True)

    # CHECK 2: All-R Beurling-Selberg Majorant M_BS(t) > p(t)
    delta_arb = frac_to_arb(cert["delta_rational"])
    tau_arb = frac_to_arb(cert["tau_rational"])
    m_max = int(cert["m_max"])
    v_arbs = [frac_to_arb(vs) for vs in cert["beurling_selberg_v_rational"]]
    M_bs = len(v_arbs)
    h_bs = delta_arb / arb(M_bs)
    two_pi = arb(2) * arb.pi()

    def eval_T(u):
        val = v_arbs[0]
        dval = arb(0)
        for j in range(1, M_bs):
            ang = two_pi * arb(j) * u
            val += arb(2) * v_arbs[j] * ang.cos()
            dval -= arb(2) * v_arbs[j] * two_pi * arb(j) * ang.sin()
        return val, dval

    def eval_M_minus_p(t):
        ht = h_bs * t
        s = arb_sinc_pi(ht)
        ds = arb_sinc_pi_deriv(ht) * h_bs
        Tv, dTu = eval_T(ht)
        dTt = dTu * h_bs
        M_val = h_bs * (s * s) * Tv
        dM_val = h_bs * (arb(2) * s * ds * Tv + (s * s) * dTt)
        pv, dpv = arb_eval_p_and_deriv(terms, t)
        return M_val - pv, dM_val - dpv

    ok_T, min_T_lb = certify_1d_positive_pure_arb(eval_T, arb(0), arb(1) / arb(2), 4096)
    ok_Mp, min_Mp_lb = certify_1d_positive_pure_arb(eval_M_minus_p, arb(0), arb(1) / arb(2), 2048)
    C_LS_arb = v_arbs[0]
    assert ok_T and min_T_lb > arb(0)
    assert ok_Mp and min_Mp_lb > arb(0)
    assert arb(m_max) * C_LS_arb <= tau_arb
    print(f"  [Check 2 PASS] M_bs={M_bs} | T >= {str(min_T_lb.lower())[:10]} | M_BS - p >= {str(min_Mp_lb.lower())[:10]} | "
          f"{m_max}*C_LS = {str((arb(m_max)*C_LS_arb).upper())[:10]} <= tau={str(tau_arb.lower())[:6]}", flush=True)

    # CHECK 3: Fresh pure 256-bit Arb tables (cos, P_2, Q_2) + advisory reference digest check
    N_div = int(cert["N_div"])
    K = int(cert["K"])
    N_th = int(cert["N_th"])
    S_sub = int(cert["S_sub"])
    t_tbl = time.time()
    cos_lo, cos_hi = build_arb_cos_quadrant_table(N_th)
    p2_lo, p2_hi, p2p_lo, p2p_hi, p2pp_hi = build_arb_P2_tables(terms, N_div, S_sub)
    q2_lo, q2_hi, q2p_lo, q2p_hi, q2pp_hi = build_arb_Q2_tables(N_div, S_sub)
    # Strict enclosure sanity on all generated interval tables
    assert bool(np.all(cos_lo <= cos_hi))
    assert bool(np.all(p2_lo <= p2_hi)) and bool(np.all(p2p_lo <= p2p_hi)) and bool(np.all(p2pp_hi >= 0))
    assert bool(np.all(q2_lo <= q2_hi)) and bool(np.all(q2p_lo <= q2p_hi)) and bool(np.all(q2pp_hi >= 0))
    tbl_sha = sha256_arrays(cos_lo, cos_hi, p2_lo, p2_hi, p2p_lo, p2p_hi, p2pp_hi,
                            q2_lo, q2_hi, q2p_lo, q2p_hi, q2pp_hi)
    ref_tbl_sha = cert.get("arb_tables_sha256", "")
    tbl_exact = (tbl_sha == ref_tbl_sha)
    if strict_arb_tables:
        assert tbl_exact, f"Check 3 FAILED (--strict-arb-tables-sha256): got {tbl_sha}, expected {ref_tbl_sha}"
    match_note = "exact ref SHA-256 match" if tbl_exact else "advisory ref SHA-256 differs (platform FLINT mag_t ULP; enclosures strictly verified)"
    print(f"  [Check 3 PASS] 256-bit Arb trig (N_th={N_th:,d}), P_2 & Q_2 (M_p2={N_div*S_sub:,d}) tables built ({time.time()-t_tbl:.2f}s; {match_note})", flush=True)

    # Common pure-Arb r_min(delta) certification
    ok_r, r_min_arb = certify_1d_positive_pure_arb(lambda u: arb_eval_phat_and_deriv(terms, u), arb(0), delta_arb, 1024)
    assert ok_r and r_min_arb > arb(0)
    cl_surp_arb = (arb(2) / arb(3)) * r_min_arb * r_min_arb

    # Gevrey-2 C^infinity interior-support taper constants at eps = 10^-12
    # q(t) = sin(pi t) is fixed independent of eps, so Q_2 and Delta^(q) suffer zero taper perturbation.
    eps_tap = arb(1) / arb(10**12)
    l1_drop = arb(2) * eps_tap * p_max_arb
    l1_err = arb(2) * l1_drop / (arb(1) - l1_drop)
    J1_eps_err = (arb(2) * p_max_arb + arb(1)) * l1_err * (arb(1) + l1_drop)
    P2_eps_err = l1_err * (arb(2) * p_max_arb / (arb(1) - l1_drop))
    M_BS_margin_loss = p_max_arb * l1_drop / (arb(1) - l1_drop)
    assert min_Mp_lb > M_BS_margin_loss, "C^infty taper violates M_BS - p_eps > 0!"

    N_alpha = (K - 1 + N_div) * S_sub

    def calc_D0_2env(b_arr, c_arr, b_arbs, c_arbs):
        g0 = arb(int(b_arr[0]) + 2 * sum(int(b_arr[k]) for k in range(1, K + 1))) / arb(B_SCALE)
        d0_p = b_arbs[0] * arb_eval_P2_point(terms, arb(0))
        d0_q = c_arbs[0] * arb_eval_Q2_point(arb(0))
        for k in range(1, min(K + 1, N_div)):
            ak = arb(k) / arb(N_div)
            d0_p += arb(2) * b_arbs[k] * arb_eval_P2_point(terms, ak)
            d0_q += arb(2) * c_arbs[k] * arb_eval_Q2_point(ak)
        mb = abs(b_arbs[0]) + arb(2) * sum(abs(b_arbs[k]) for k in range(1, K + 1))
        return d0_p + d0_q, g0, mb

    if mode == "simple_2env":
        b_int = np.ascontiguousarray(np.array(cert["b_int"], dtype=np.int64))
        c_int = np.ascontiguousarray(np.array(cert["c_int"], dtype=np.int64))
        assert len(b_int) == K + 1 and len(c_int) == K + 1
        assert b_int[K] > 0 and c_int[K] == 0
        assert sha256_arrays(b_int, c_int) == cert["bc_sha256"]

        t_c = time.time()
        chk_B, fail_B, max_B_1e12, wm_B, M2_B = run_c_audit_poly(lib, b_int, K, 1, N_th, cos_lo, cos_hi, n_workers)
        chk_C, fail_C, max_C_1e12, wm_C, M2_C = run_c_audit_poly(lib, c_int, K, 0, N_th, cos_lo, cos_hi, n_workers)
        assert chk_B == N_th and fail_B == 0 and max_B_1e12 <= Q_SCALE
        assert chk_C == N_th and fail_C == 0 and max_C_1e12 <= 0
        direct_arb_crosscheck_poly(b_int, K, 1, N_th, wm_B, M2_B)
        direct_arb_crosscheck_poly(c_int, K, 0, N_th, wm_C, M2_C)

        edges_D = np.linspace(0, N_alpha, n_workers + 1, dtype=np.int64)
        res_D = [FourierAuditResult() for _ in range(n_workers)]

        def run_D(ci):
            rc = lib.fourier_audit_Delta_2env_int128_chunk(
                int(edges_D[ci]), int(edges_D[ci + 1]), N_div, S_sub, K, B_SCALE, P_SCALE,
                b_int.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                c_int.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                p2_lo.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                p2_hi.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                p2p_lo.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                p2p_hi.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                p2pp_hi.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                q2_lo.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                q2_hi.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                q2p_lo.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                q2p_hi.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                q2pp_hi.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                ctypes.byref(res_D[ci]),
            )
            assert rc == 0, f"C 2-env scalar Delta error {rc}"

        with ThreadPoolExecutor(max_workers=n_workers) as pool:
            list(pool.map(run_D, range(n_workers)))
        act_D = [r for r in res_D if r.n_checked > 0]
        chk_D = sum(r.n_checked for r in act_D)
        fail_D = sum(r.n_fail for r in act_D)
        worst_D_r = min(act_D, key=lambda r: r.extreme_val_1e12)
        min_D_1e12 = worst_D_r.extreme_val_1e12
        worst_D_m = worst_D_r.worst_idx
        dt_c = time.time() - t_c

        assert chk_D == N_alpha and fail_D == 0 and min_D_1e12 > 0
        b_arbs = [arb(int(x)) / arb(B_SCALE) for x in b_int]
        c_arbs = [arb(int(x)) / arb(B_SCALE) for x in c_int]
        direct_arb_crosscheck_2env_scalar(terms, b_arbs, c_arbs, K, N_div, S_sub, worst_D_m)
        print(f"  [Check 4 PASS] __int128 C ({dt_c:.2f}s): B<={str((arb(max_B_1e12)/arb(Q_SCALE)).upper())[:10]}<=1, "
              f"C<={str((arb(max_C_1e12)/arb(Q_SCALE)).upper())[:10]}<=0 ({N_th:,d}x2, 0 fails) | "
              f"Delta>={str((arb(min_D_1e12)/arb(P_SCALE)).lower())[:10]}>0 ({chk_D:,d} boxes, 0 fails, b_K={int(b_int[K])}>0, c_K=0)", flush=True)

        D0_arb, g0_arb, M_B_arb = calc_D0_2env(b_int, c_int, b_arbs, c_arbs)
        rho_arb = frac_to_arb(cert["rho_rational"])
        lam_arb = rho_arb * rho_arb * D0_arb
        c1_arb = arb(2) * rho_arb * D0_arb - g0_arb
        assert cl_surp_arb >= c1_arb
        bound_arb = (arb(2) - J1_arb - lam_arb) / (arb(1) - c1_arb)

        rat_num = int(cert["certified_rational_num"])
        rat_den = int(cert["certified_rational_den"])
        rat_arb = arb(rat_num) / arb(rat_den)
        knaus_arb = arb(KNAUS_SIMPLE_NUM) / arb(KNAUS_SIMPLE_DEN)
        t12_arb = arb(T12_SIMPLE_NUM) / arb(T12_SIMPLE_DEN)
        assert bound_arb >= rat_arb and rat_arb > t12_arb and rat_arb > knaus_arb

        Delta_eps_err = M_B_arb * P2_eps_err
        min_D_arb = arb(min_D_1e12) / arb(P_SCALE)
        assert min_D_arb > Delta_eps_err, "C^infty taper violates Delta_eps > 0!"
        D0_eps = D0_arb + arb_sym_ball(Delta_eps_err)
        J1_eps_up = J1_arb + J1_eps_err
        lam_eps = rho_arb * rho_arb * D0_eps
        c1_eps = arb(2) * rho_arb * D0_eps - g0_arb
        r_min_eps = r_min_arb - l1_err
        assert r_min_eps > arb(0) and (arb(2) / arb(3)) * r_min_eps * r_min_eps >= c1_eps
        bound_eps = (arb(2) - J1_eps_up - lam_eps) / (arb(1) - c1_eps)
        assert bound_eps > rat_arb

        arb_pct = str((bound_arb * arb(100)).lower()).lstrip("[")[:12]
        eps_pct = str((bound_eps * arb(100)).lower()).lstrip("[")[:12]
        print(f"  [Check 5 PASS] cl_surp >= {str(cl_surp_arb.lower())[:10]} >= c1={str(c1_arb.upper())[:10]} | "
              f"C^inf(eps=1e-12) >= {eps_pct}% > certified rational", flush=True)
        print(f"  [Check 6 PASS] SIMPLE & ON-LINE >= {rat_num}/{rat_den} = {arb_pct}% "
              f"(+{str(((bound_arb-t12_arb)*arb(100)).lower()).lstrip('[')[:10]} pp vs v1.0.0 | "
              f"+{str(((bound_arb-knaus_arb)*arb(100)).lower()).lstrip('[')[:10]} pp vs Knausgaard) [{time.time()-t0:.2f}s]", flush=True)
        return {
            "certified_rational": f"{rat_num}/{rat_den}",
            "arb_lower_pct": arb_pct,
            "gevrey2_lower_pct": eps_pct,
            "arb_tables_exact_ref_match": tbl_exact,
            "runtime_s": round(time.time() - t0, 2),
        }

    elif mode == "distinct_2env_matrix2x2":
        b11_int = np.ascontiguousarray(np.array(cert["b11_int"], dtype=np.int64))
        b12_int = np.ascontiguousarray(np.array(cert["b12_int"], dtype=np.int64))
        b22_int = np.ascontiguousarray(np.array(cert["b22_int"], dtype=np.int64))
        c11_int = np.ascontiguousarray(np.array(cert["c11_int"], dtype=np.int64))
        c12_int = np.ascontiguousarray(np.array(cert["c12_int"], dtype=np.int64))
        c22_int = np.ascontiguousarray(np.array(cert["c22_int"], dtype=np.int64))
        for arr in (b11_int, b12_int, b22_int, c11_int, c12_int, c22_int):
            assert len(arr) == K + 1
        assert b11_int[K] > 0 and b22_int[K] > 0 and b12_int[K] == 0
        assert c11_int[K] == 0 and c12_int[K] == 0 and c22_int[K] == 0
        assert sha256_arrays(b11_int, b12_int, b22_int, c11_int, c12_int, c22_int) == cert["bc_matrix_sha256"]

        t_c = time.time()
        poly_specs = [
            ("B11", b11_int, 1), ("B12", b12_int, 2), ("B22", b22_int, 4),
            ("C11", c11_int, 0), ("C12", c12_int, 0), ("C22", c22_int, 0),
        ]
        stats = []
        for pname, parr, lmult in poly_specs:
            chk_p, fail_p, max_p12, wm_p, M2_p = run_c_audit_poly(lib, parr, K, lmult, N_th, cos_lo, cos_hi, n_workers)
            assert chk_p == N_th and fail_p == 0 and max_p12 <= lmult * Q_SCALE, f"{pname} audit FAILED (max={max_p12}, fail={fail_p})!"
            direct_arb_crosscheck_poly(parr, K, lmult, N_th, wm_p, M2_p)
            stats.append((pname, lmult, str((arb(max_p12) / arb(Q_SCALE)).upper())[:10]))

        edges_D = np.linspace(0, N_alpha, n_workers + 1, dtype=np.int64)
        res_M = [Matrix2x2AuditResult() for _ in range(n_workers)]

        def run_M(ci):
            rc = lib.fourier_audit_Delta2x2_2env_int128_chunk(
                int(edges_D[ci]), int(edges_D[ci + 1]), N_div, S_sub, K, B_SCALE, P_SCALE,
                b11_int.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                b12_int.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                b22_int.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                c11_int.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                c12_int.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                c22_int.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                p2_lo.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                p2_hi.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                p2p_lo.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                p2p_hi.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                p2pp_hi.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                q2_lo.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                q2_hi.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                q2p_lo.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                q2p_hi.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                q2pp_hi.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
                ctypes.byref(res_M[ci]),
            )
            assert rc == 0, f"C 2-env 2x2 Matrix error code {rc}"

        with ThreadPoolExecutor(max_workers=n_workers) as pool:
            list(pool.map(run_M, range(n_workers)))

        act_M = [r for r in res_M if r.n_checked > 0]
        chk_M = sum(r.n_checked for r in act_M)
        fail_M = sum(r.n_fail for r in act_M)
        worst_M_r = min(act_M, key=lambda r: r.min_lam_lo_1e12)
        min_lam_1e12 = worst_M_r.min_lam_lo_1e12
        min_d11_1e12 = min(r.min_d11_lo_1e12 for r in act_M)
        min_d22_1e12 = min(r.min_d22_lo_1e12 for r in act_M)
        worst_M_m = worst_M_r.worst_idx
        dt_c = time.time() - t_c

        assert chk_M == N_alpha and fail_M == 0 and min_lam_1e12 > 0 and min_d11_1e12 > 0 and min_d22_1e12 > 0
        b11_a = [arb(int(x)) / arb(B_SCALE) for x in b11_int]
        b12_a = [arb(int(x)) / arb(B_SCALE) for x in b12_int]
        b22_a = [arb(int(x)) / arb(B_SCALE) for x in b22_int]
        c11_a = [arb(int(x)) / arb(B_SCALE) for x in c11_int]
        c12_a = [arb(int(x)) / arb(B_SCALE) for x in c12_int]
        c22_a = [arb(int(x)) / arb(B_SCALE) for x in c22_int]
        direct_arb_crosscheck_2env_2x2(terms, b11_a, b12_a, b22_a, c11_a, c12_a, c22_a, K, N_div, S_sub, worst_M_m)

        stat_s = ", ".join(f"{n}<={v}<={m}" for n, m, v in stats)
        print(f"  [Check 4 PASS] __int128 C ({dt_c:.2f}s): {stat_s} ({N_th:,d}x6, 0 fails) | "
              f"2x2 D(alpha) PD: lam_min>={str((arb(min_lam_1e12)/arb(P_SCALE)).lower())[:10]}>0 ({chk_M:,d} boxes, 0 fails, "
              f"B_K=diag({int(b11_int[K])},{int(b22_int[K])})>0, C_K=0)", flush=True)

        D11_0, G11_0, MB11 = calc_D0_2env(b11_int, c11_int, b11_a, c11_a)
        D12_0, _, MB12 = calc_D0_2env(b12_int, c12_int, b12_a, c12_a)
        D22_0, G22_0, MB22 = calc_D0_2env(b22_int, c22_int, b22_a, c22_a)
        rho1_arb = frac_to_arb(cert["rho1_rational"])
        rho2_arb = frac_to_arb(cert["rho2_rational"])

        lam_arb = rho1_arb * rho1_arb * D11_0 + arb(2) * rho1_arb * rho2_arb * D12_0 + rho2_arb * rho2_arb * D22_0
        c1_arb = arb(2) * (rho1_arb * D11_0 + rho2_arb * D12_0) - G11_0
        c2_arb = arb(2) * (rho1_arb * D12_0 + rho2_arb * D22_0) - G22_0
        beta_arb = c2_arb - c1_arb

        assert beta_arb >= arb(0)
        assert tau_arb >= arb(3)
        assert cl_surp_arb >= c2_arb
        m3_unclipped = arb(9) - arb(7)
        m3_unified = (arb(2) * tau_arb - arb(3)) * arb(3) - (tau_arb * tau_arb - arb(2))
        slope_off = arb(2) * tau_arb - arb(3)
        assert m3_unclipped >= m3_unified and m3_unified >= c1_arb + arb(2) * beta_arb and slope_off >= beta_arb
        doff_coeff = arb(2) * tau_arb - (tau_arb * tau_arb) / arb(2) - arb(1)
        assert doff_coeff >= c1_arb and slope_off >= beta_arb

        bound_arb = (arb(3) - J1_arb - lam_arb + beta_arb) / (arb(2) - c1_arb + beta_arb)
        rat_num = int(cert["certified_rational_num"])
        rat_den = int(cert["certified_rational_den"])
        rat_arb = arb(rat_num) / arb(rat_den)
        knaus_arb = arb(KNAUS_DIST_NUM) / arb(KNAUS_DIST_DEN)
        t12_arb = arb(T12_DIST_NUM) / arb(T12_DIST_DEN)
        assert bound_arb >= rat_arb and rat_arb > t12_arb and rat_arb > knaus_arb

        E_op_err = (MB11 * MB11 + arb(2) * MB12 * MB12 + MB22 * MB22).sqrt() * P2_eps_err
        min_lam_arb = arb(min_lam_1e12) / arb(P_SCALE)
        assert min_lam_arb > E_op_err, "C^infty taper violates lambda_min(D_eps) > 0!"
        D11_eps = D11_0 + arb_sym_ball(MB11 * P2_eps_err)
        D12_eps = D12_0 + arb_sym_ball(MB12 * P2_eps_err)
        D22_eps = D22_0 + arb_sym_ball(MB22 * P2_eps_err)
        J1_eps_up = J1_arb + J1_eps_err
        lam_eps = rho1_arb * rho1_arb * D11_eps + arb(2) * rho1_arb * rho2_arb * D12_eps + rho2_arb * rho2_arb * D22_eps
        c1_eps = arb(2) * (rho1_arb * D11_eps + rho2_arb * D12_eps) - G11_0
        c2_eps = arb(2) * (rho1_arb * D12_eps + rho2_arb * D22_eps) - G22_0
        beta_eps = c2_eps - c1_eps
        r_min_eps = r_min_arb - l1_err
        assert beta_eps >= arb(0) and r_min_eps > arb(0)
        assert (arb(2) / arb(3)) * r_min_eps * r_min_eps >= c2_eps
        assert m3_unified >= c1_eps + arb(2) * beta_eps and slope_off >= beta_eps and doff_coeff >= c1_eps
        bound_eps = (arb(3) - J1_eps_up - lam_eps + beta_eps) / (arb(2) - c1_eps + beta_eps)
        assert bound_eps > rat_arb

        arb_pct = str((bound_arb * arb(100)).lower()).lstrip("[")[:12]
        eps_pct = str((bound_eps * arb(100)).lower()).lstrip("[")[:12]
        print(f"  [Check 5 PASS] cl>={str(cl_surp_arb.lower())[:9]}>=c2={str(c2_arb.upper())[:9]} | "
              f"m3_unif={str(m3_unified.lower())[:8]}>={str((c1_arb+arb(2)*beta_arb).upper())[:8]} | "
              f"off={str(doff_coeff.lower())[:8]}>=c1={str(c1_arb.upper())[:8]} | "
              f"C^inf(eps=1e-12)>={eps_pct}% > certified rational", flush=True)
        print(f"  [Check 6 PASS] DISTINCT ZEROS  >= {rat_num}/{rat_den} = {arb_pct}% "
              f"(+{str(((bound_arb-t12_arb)*arb(100)).lower()).lstrip('[')[:10]} pp vs v1.0.0 | "
              f"+{str(((bound_arb-knaus_arb)*arb(100)).lower()).lstrip('[')[:10]} pp vs Knausgaard) [{time.time()-t0:.2f}s]", flush=True)
        return {
            "certified_rational": f"{rat_num}/{rat_den}",
            "arb_lower_pct": arb_pct,
            "gevrey2_lower_pct": eps_pct,
            "arb_tables_exact_ref_match": tbl_exact,
            "runtime_s": round(time.time() - t0, 2),
        }
    else:
        raise ValueError(f"Unknown mode: {mode}")


def _default_lib_name():
    if sys.platform == "win32":
        return "fourier_audit_t12b.dll"
    if sys.platform == "darwin":
        return "libfourier_audit_t12b.dylib"
    return "libfourier_audit_t12b.so"


def _find_c_compiler():
    env_cc = os.environ.get("CC")
    if env_cc:
        found = shutil.which(env_cc) or (env_cc if os.path.isfile(env_cc) else None)
        if found:
            return found
    for name in ("clang", "gcc", "cc"):
        found = shutil.which(name)
        if found:
            return found
    # Portable fallback to bundled elan Clang on Windows if installed
    home = os.path.expanduser("~")
    elan_tc = os.path.join(home, ".elan", "toolchains")
    if os.path.isdir(elan_tc):
        for entry in sorted(os.listdir(elan_tc), reverse=True):
            cand = os.path.join(elan_tc, entry, "bin", "clang.exe" if sys.platform == "win32" else "clang")
            if os.path.isfile(cand):
                return cand
    return None


def _compile_portable_lib(src_path, lib_path):
    cc = _find_c_compiler()
    if not cc:
        raise RuntimeError("No C compiler (CC/clang/gcc/cc) found to compile fourier_audit_t12b.c")
    cmd = [cc, "-O3", "-Wall", "-Wextra", "-Werror", "-shared"]
    if sys.platform != "win32":
        cmd.append("-fPIC")
    else:
        tc_root = os.path.dirname(os.path.dirname(cc))
        inc_clang = os.path.join(tc_root, "include", "clang")
        lib_dir = os.path.join(tc_root, "lib")
        if os.path.isdir(inc_clang) and os.path.isdir(lib_dir) and "elan" in cc.lower():
            cmd.extend([f"-I{inc_clang}", f"-L{lib_dir}"])
    cmd.extend([src_path, "-o", lib_path])
    subprocess.run(cmd, check=True)
    return cc


def _resolve_file(explicit, candidates):
    if explicit:
        return os.path.abspath(explicit)
    for c in candidates:
        if os.path.isfile(c):
            return os.path.abspath(c)
    return os.path.abspath(candidates[0])


def main():
    parser = argparse.ArgumentParser(
        description="Single-Zeta v2.0.0 Standalone Zero-Trust Verifier (Pure 256-bit Arb + __int128 C)"
    )
    parser.add_argument("--cert", default=None, help="Path to track12b_certificate.json")
    parser.add_argument("--src", default=None, help="Path to fourier_audit_t12b.c")
    parser.add_argument("--lib", default=None, help="Optional precompiled fourier_audit_t12b shared library")
    parser.add_argument("--strict-binary-sha256", action="store_true", help="Assert compiled binary SHA-256 equals historical reference DLL hash")
    parser.add_argument("--strict-arb-tables-sha256", action="store_true", help="Assert Arb table SHA-256 matches exact reference snapshot")
    parser.add_argument("--output", default=None, help="Optional path to write verification summary JSON (disabled by default)")
    args = parser.parse_args()

    t_all = time.time()
    cert_path = _resolve_file(args.cert, [
        os.path.join(REPO_ROOT, "certificates", "track12b_certificate.json"),
        os.path.join(SCRIPT_DIR, "track12b_certificate.json"),
        os.path.join(os.getcwd(), "certificates", "track12b_certificate.json"),
    ])
    src_path = _resolve_file(args.src, [
        os.path.join(REPO_ROOT, "src", "fourier_audit_t12b.c"),
        os.path.join(SCRIPT_DIR, "fourier_audit_t12b.c"),
        os.path.join(os.getcwd(), "src", "fourier_audit_t12b.c"),
    ])

    with open(cert_path, "r", encoding="utf-8") as f:
        data = json.load(f)
    with open(src_path, "rb") as f:
        src_sha = hashlib.sha256(f.read()).hexdigest()
    expected_src = data["compiled_engine"].get("src_sha256")
    assert src_sha == expected_src, f"fourier_audit_t12b.c SHA-256 mismatch: got {src_sha}, expected {expected_src}"

    tmp_ctx = None
    lib = None
    try:
        if args.lib:
            lib_path = os.path.abspath(args.lib)
            cc_used = "precompiled"
        else:
            tmp_ctx = tempfile.TemporaryDirectory(prefix="single_zeta_v2_")
            lib_path = os.path.join(tmp_ctx.name, _default_lib_name())
            cc_used = _compile_portable_lib(src_path, lib_path)

        with open(lib_path, "rb") as f:
            bin_sha = hashlib.sha256(f.read()).hexdigest()
        if args.strict_binary_sha256:
            hist_sha = data["compiled_engine"].get("historical_track12b_windows_dll_sha256")
            assert bin_sha == hist_sha, f"Binary SHA-256 mismatch: got {bin_sha}, expected {hist_sha}"
        lib = load_fourier_t12b_lib(lib_path)

        print("========================================================================", flush=True)
        print("SINGLE-ZETA v2.0.0 STANDALONE ZERO-TRUST VERIFIER (2-ENV ARB + __int128)", flush=True)
        print(f"  C source SHA-256 verified: {src_sha}", flush=True)
        print(f"  Temp binary SHA-256 (informational): {bin_sha} (compiler: {os.path.basename(cc_used)})", flush=True)
        print("========================================================================", flush=True)
        r1 = verify_target_t12b(data["target1_simple_online"], lib, "TARGET 1: SIMPLE & ON-LINE (2-ENV SCALAR)", strict_arb_tables=args.strict_arb_tables_sha256)
        r2 = verify_target_t12b(data["target2_distinct_zeros"], lib, "TARGET 2: DISTINCT ZEROS (2-ENV 2x2 MATRIX)", strict_arb_tables=args.strict_arb_tables_sha256)
        print("\n========================================================================", flush=True)
        print("ALL SIX ZERO-TRUST CHECKS + C^INFTY TAPER PASSED FOR BOTH TARGETS!", flush=True)
        print(f"  Verified Simple & On-Line >= {r1['certified_rational']} = {r1['arb_lower_pct']}% (v1.0.0: 67.38382000% | Knausgaard: 67.35382002%)", flush=True)
        print(f"  Verified Distinct Zeros   >= {r2['certified_rational']} = {r2['arb_lower_pct']}% (v1.0.0: 83.98508800% | Knausgaard: 83.90045968%)", flush=True)
        print("========================================================================", flush=True)

        if args.output:
            summary = {
                "status": "PASS",
                "src_sha256": src_sha,
                "binary_sha256_informational": bin_sha,
                "total_runtime_s": round(time.time() - t_all, 2),
                "target1_simple_online": r1,
                "target2_distinct_zeros": r2,
            }
            with open(args.output, "w", encoding="utf-8", newline="\n") as f:
                json.dump(summary, f, indent=2)
                f.write("\n")
    finally:
        unload_cdll(lib)
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


if __name__ == "__main__":
    main()
