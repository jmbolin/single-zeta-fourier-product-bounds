#!/usr/bin/env python3
"""
Single-Zeta v2.0.0 Zero-Shared-Code Hostile Referee Audit (hostile_audit_t12b.py)

Independently audits the v2.0.0 Two-Envelope records (84.00446800% distinct zeros and
67.38781800% simple and on-line zeros on single zeta(s), ZERO RH) across six hostile
checkpoints with ZERO shared code or imported helpers from verify_certificate_t12b.py.

Compiles ../src/fourier_audit_t12b.c into an isolated temporary directory so running
this audit NEVER modifies any file in the repository or breaks SHA256SUMS.txt.
Pass --output <path> to optionally save the JSON audit ledger.
"""
import argparse
import ctypes
import hashlib
import json
import math
import os
import re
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

# Exact external and v1.0.0 rational benchmarks
KNAUS_T1 = Fraction(1669159, 2478195)
KNAUS_T2 = Fraction(1645064, 1960733)
T12_T1 = Fraction(3369191, 5000000)
T12_T2 = Fraction(1312267, 1562500)


# ==============================================================================
# PART 0: INDEPENDENT 256-BIT ARB UTILITIES & 64-PT GAUSS-LEGENDRE QUADRATURE
# ==============================================================================

def build_arb_gauss_legendre(n=64):
    """Compute exact n-point Gauss-Legendre nodes and weights on [-1, 1] directly in 512-bit Arb."""
    old_prec = flint.ctx.prec
    flint.ctx.prec = 512
    pi = arb.pi()
    half = n // 2
    nodes = []
    weights = []
    for k in range(half):
        th = pi * arb(4 * k + 3) / arb(4 * n + 2)
        x = arb(th.cos().mid())
        for _ in range(14):
            p0 = arb(1)
            p1 = x
            for j in range(2, n + 1):
                p2 = (arb(2 * j - 1) * x * p1 - arb(j - 1) * p0) / arb(j)
                p0, p1 = p1, p2
            dp = arb(n) * (x * p1 - p0) / (x * x - arb(1))
            x = arb((x - p1 / dp).mid())
        p0 = arb(1)
        p1 = x
        for j in range(2, n + 1):
            p2 = (arb(2 * j - 1) * x * p1 - arb(j - 1) * p0) / arb(j)
            p0, p1 = p1, p2
        dp = arb(n) * (x * p1 - p0) / (x * x - arb(1))
        rad = abs(p1 / dp) * arb(2) + arb("1e-145")
        x_ball = x + (-rad).union(rad)
        q0 = arb(1)
        q1 = x_ball
        for j in range(2, n + 1):
            q2 = (arb(2 * j - 1) * x_ball * q1 - arb(j - 1) * q0) / arb(j)
            q0, q1 = q1, q2
        dp_ball = arb(n) * (x_ball * q1 - q0) / (x_ball * x_ball - arb(1))
        w_ball = arb(2) / ((arb(1) - x_ball * x_ball) * dp_ball * dp_ball)
        nodes.append(x_ball)
        weights.append(w_ball)
    full_x = [-x for x in nodes] + list(reversed(nodes))
    full_w = list(weights) + list(reversed(weights))
    flint.ctx.prec = old_prec
    return [arb(x) for x in full_x], [arb(w) for w in full_w]


GL64_X, GL64_W = build_arb_gauss_legendre(64)


def gl64_integrate(fn, a, b, panels=1):
    a = arb(a)
    b = arb(b)
    if a == b:
        return arb(0)
    h = (b - a) / arb(panels)
    total = arb(0)
    for p in range(panels):
        lo = a + h * arb(p)
        hi = a + h * arb(p + 1)
        mid = (lo + hi) / arb(2)
        half = (hi - lo) / arb(2)
        acc = arb(0)
        for xk, wk in zip(GL64_X, GL64_W):
            acc += wk * fn(mid + half * xk)
        total += half * acc
    return total


def arb_max_up(a, b):
    ua = arb(a.upper())
    ub = arb(b.upper())
    return ua if ua >= ub else ub


def q_rat_to_arb(s):
    fr = Fraction(str(s))
    return arb(fr.numerator) / arb(fr.denominator)


def sym_interval(radius):
    r = arb(abs(radius).upper())
    return (-r).union(r)


def exact_floor_arb(x):
    v = int(math.floor(float(x.lower())))
    while not (arb(v) <= x):
        v -= 1
    while arb(v + 1) <= x:
        v += 1
    assert arb(v) <= x and not (arb(v + 1) <= x)
    return v


def exact_ceil_arb(x):
    v = int(math.ceil(float(x.upper())))
    while not (arb(v) >= x):
        v += 1
    while arb(v - 1) >= x:
        v -= 1
    assert arb(v) >= x and not (arb(v - 1) >= x)
    return v


def arb_pow_uint(x, n):
    res = arb(1)
    base = x
    e = int(n)
    while e > 0:
        if e & 1:
            res = res * base
        e >>= 1
        if e > 0:
            base = base * base
    return res


def sinc_unnorm(x):
    if x == arb(0):
        return arb(1)
    ax = abs(x)
    if x.contains(0) or ax < arb("1e-7") or (ax < arb(1) / arb(2) and (x.upper() - x.lower()) > arb("1e-30")):
        x2 = x * x
        s = arb(1)
        term = arb(1)
        for k in range(1, 16):
            term = -term * x2 / arb((2 * k) * (2 * k + 1))
            s += term
        rem = arb_pow_uint(arb(ax.upper()), 32) / arb("8683317618811886495518194401280000000")
        return s + sym_interval(rem)
    return x.sin() / x


def sinc_unnorm_deriv(x):
    if x == arb(0):
        return arb(0)
    ax = abs(x)
    if x.contains(0) or ax < arb("1e-7") or (ax < arb(1) / arb(2) and (x.upper() - x.lower()) > arb("1e-30")):
        x2 = x * x
        s = arb(0)
        pow_x = x
        fact = 1
        for k in range(1, 16):
            fact *= (2 * k) * (2 * k + 1)
            term = arb(2 * k) * pow_x / arb(fact)
            if k % 2 == 1:
                s -= term
            else:
                s += term
            pow_x = pow_x * x2
        rem = arb(32) * arb_pow_uint(arb(ax.upper()), 31) / arb("8683317618811886495518194401280000000")
        return s + sym_interval(rem)
    return (x * x.cos() - x.sin()) / (x * x)


def parse_kernel_basis(harmonics_rational):
    rt2 = arb(2).sqrt()
    pi = arb.pi()
    basis = [(arb(1) / (rt2 * (arb(1) / rt2).sin()), rt2)]
    const_shift = arb(0)
    for idx, hstr in enumerate(harmonics_rational):
        k = idx + 1
        ck = q_rat_to_arb(hstr)
        if ck == arb(0):
            continue
        basis.append((ck, arb(k) * pi))
        if k % 2 == 1:
            sgn = arb(1) if ((k - 1) // 2) % 2 == 0 else arb(-1)
            const_shift -= ck * arb(2) * sgn / (arb(k) * pi)
    if const_shift != arb(0):
        basis.append((const_shift, arb(0)))
    return basis


def eval_p_jet(basis, t):
    v0 = arb(0)
    v1 = arb(0)
    v2 = arb(0)
    for a, w in basis:
        if w == arb(0):
            v0 += a
        else:
            wt = w * t
            c = wt.cos()
            s = wt.sin()
            v0 += a * c
            v1 -= a * w * s
            v2 -= a * w * w * c
    return v0, v1, v2


def eval_phat_jet(basis, u):
    pi = arb.pi()
    v0 = arb(0)
    v1 = arb(0)
    for a, w in basis:
        for sgn in (arb(-1), arb(1)):
            x = pi * u + sgn * (w / arb(2))
            v0 += (a / arb(2)) * sinc_unnorm(x)
            v1 += (a / arb(2)) * pi * sinc_unnorm_deriv(x)
    return v0, v1


def eval_P2_exact_jet(basis, alpha):
    L = arb(1) - alpha
    p0 = arb(0)
    p1 = arb(0)
    p2 = arb(0)

    def pair_piece(A, r, r_zero):
        cA = (A * alpha).cos()
        sA = (A * alpha).sin()
        if r_zero:
            f = L
            cr = arb(1)
            sr = arb(0)
        else:
            rL = r * L
            cr = rL.cos()
            sr = rL.sin()
            f = sr / r
        y0 = cA * f
        y1 = -A * sA * f - cA * cr
        y2 = -(A * A) * cA * f + arb(2) * A * sA * cr - r * cA * sr
        return y0, y1, y2

    n = len(basis)
    for i in range(n):
        ai, wi = basis[i]
        for j in range(i, n):
            aj, wj = basis[j]
            mult = ai * aj if i == j else arb(2) * ai * aj
            S = (wi + wj) / arb(2)
            D = abs(wi - wj) / arb(2)
            s_zero = (wi == arb(0) and wj == arb(0))
            d_zero = (i == j or wi == wj)
            u0, u1, u2 = pair_piece(S, D, d_zero)
            v0, v1, v2 = pair_piece(D, S, s_zero)
            p0 += mult * (u0 + v0) / arb(2)
            p1 += mult * (u1 + v1) / arb(2)
            p2 += mult * (u2 + v2) / arb(2)
    return p0, p1, p2


def eval_Q2_exact_jet(alpha):
    pi = arb.pi()
    L = arb(1) - alpha
    pa = pi * alpha
    c = pa.cos()
    s = pa.sin()
    q0 = (arb(1) / arb(2)) * L * c - s / (arb(2) * pi)
    q1 = -c - (pi / arb(2)) * L * s
    q2 = (arb(3) * pi / arb(2)) * s - (pi * pi / arb(2)) * L * c
    return q0, q1, q2


def eval_qhat_imag_exact(u):
    pi = arb.pi()
    u = arb(u)
    if u.lower() >= arb(0):
        d = u - arb(1) / arb(2)
        return (-(arb(2) * u) / (arb(2) * u + arb(1))) * sinc_unnorm(pi * d)
    if u.upper() <= arb(0):
        ua = -u
        d = ua - arb(1) / arb(2)
        return ((arb(2) * ua) / (arb(2) * ua + arb(1))) * sinc_unnorm(pi * d)
    return arb(4) * u * (pi * u).cos() / (pi * (arb(4) * u * u - arb(1)))


def eval_qhat_sq_exact(u):
    im = eval_qhat_imag_exact(u)
    return im * im


def eval_J1_closed_form(basis):
    norm = arb(0)
    for a, w in basis:
        norm += a * sinc_unnorm(w / arb(2))
    J1 = arb(0)
    for a1, w1 in basis:
        for a2, w2 in basis:
            ip = (arb(1) / arb(2)) * (sinc_unnorm((w1 - w2) / arb(2)) + sinc_unnorm((w1 + w2) / arb(2)))
            if w2 == arb(0):
                if w1 == arb(0):
                    K_ip = arb(1) / arb(3)
                else:
                    h = w1 / arb(2)
                    K_ip = h.sin() / w1 + arb(2) * h.cos() / (w1 * w1) - arb(4) * h.sin() / (w1 * w1 * w1)
            else:
                h2 = w2 / arb(2)
                c_val = arb(2) * h2.cos() / (w2 * w2) + h2.sin() / w2
                K_ip = c_val * sinc_unnorm(w1 / arb(2)) - (arb(2) / (w2 * w2)) * ip
            J1 += a1 * a2 * (ip + K_ip)
    return J1, norm


def eval_J1_gl64(basis):
    half = arb(1) / arb(2)
    norm = gl64_integrate(lambda t: eval_p_jet(basis, t)[0], -half, half, panels=2)
    l2 = gl64_integrate(lambda t: (lambda v: v * v)(eval_p_jet(basis, t)[0]), -half, half, panels=2)

    def outer_integrand(s):
        ps = eval_p_jet(basis, s)[0]
        inner = gl64_integrate(lambda t: eval_p_jet(basis, t)[0] * (s - t), -half, s, panels=2)
        return ps * inner

    dbl = arb(2) * gl64_integrate(outer_integrand, -half, half, panels=2)
    return l2 + dbl, norm


def eval_P2_jet_gl64(basis, alpha):
    half = arb(1) / arb(2)
    a = arb(alpha)
    p_mhalf, dp_mhalf, _ = eval_p_jet(basis, -half)
    p_a_mh, dp_a_mh, _ = eval_p_jet(basis, a - half)
    v0 = gl64_integrate(lambda t: eval_p_jet(basis, t)[0] * eval_p_jet(basis, t - a)[0], a - half, half, panels=2)
    v1 = -p_mhalf * p_a_mh - gl64_integrate(lambda t: eval_p_jet(basis, t)[0] * eval_p_jet(basis, t - a)[1], a - half, half, panels=2)
    v2 = (-p_mhalf * dp_a_mh + dp_mhalf * p_a_mh
          + gl64_integrate(lambda t: eval_p_jet(basis, t)[0] * eval_p_jet(basis, t - a)[2], a - half, half, panels=2))
    return v0, v1, v2


def eval_Q2_jet_gl64(alpha):
    pi = arb.pi()
    half = arb(1) / arb(2)
    a = arb(alpha)
    q = lambda t: (pi * t).sin()
    qp = lambda t: pi * (pi * t).cos()
    qpp = lambda t: -(pi * pi) * (pi * t).sin()
    v0 = gl64_integrate(lambda t: q(t) * q(t - a), a - half, half, panels=1)
    v1 = -q(-half) * q(a - half) - gl64_integrate(lambda t: q(t) * qp(t - a), a - half, half, panels=1)
    v2 = (-q(-half) * qp(a - half) + qp(-half) * q(a - half)
          + gl64_integrate(lambda t: q(t) * qpp(t - a), a - half, half, panels=1))
    return v0, v1, v2


# ==============================================================================
# PART 1: CHECKPOINT 1 — ODD AUXILIARY ENVELOPE q(t) = sin(pi t) AUDIT
# ==============================================================================

def run_checkpoint_1(paper_text, validate_text, c_text):
    print("\n=== CHECKPOINT 1: ODD AUXILIARY ENVELOPE q(t) = sin(pi t) FOURIER & SIGN AUDIT ===", flush=True)
    pi = arb.pi()
    half = arb(1) / arb(2)

    gl_wsum_err = abs(sum(GL64_W, arb(0)) - arb(2))
    gl_poly_err = abs(gl64_integrate(lambda x: arb_pow_uint(x, 126), -arb(1), arb(1)) - arb(2) / arb(127))
    assert gl_wsum_err < arb("1e-72") and gl_poly_err < arb("1e-72")

    u_list = ([arb(0), arb(1) / arb(4), arb(3) / arb(10), arb(1) / arb(2),
               arb(3) / arb(4), arb(1), arb(3) / arb(2), arb(2), arb(5) / arb(2)]
              + [arb(k) / arb(4) + arb(7) / arb(100) for k in range(1, 92)])
    assert len(u_list) == 100

    max_re_err = arb(0)
    max_im_err = arb(0)
    max_ft_auto_err = arb(0)

    for u in u_list:
        panels = max(2, int(math.ceil(float(u.upper()) / 2.0)))
        re_gl = gl64_integrate(lambda t: (pi * t).sin() * (arb(2) * pi * u * t).cos(), -half, half, panels=panels)
        im_gl = -gl64_integrate(lambda t: (pi * t).sin() * (arb(2) * pi * u * t).sin(), -half, half, panels=panels)
        im_exact = eval_qhat_imag_exact(u)
        max_re_err = arb_max_up(max_re_err, abs(re_gl))
        max_im_err = arb_max_up(max_im_err, abs(im_gl - im_exact))
        ft_Q2 = arb(2) * gl64_integrate(lambda a: eval_Q2_exact_jet(a)[0] * (arb(2) * pi * u * a).cos(), arb(0), arb(1), panels=2 * panels)
        qh2 = im_exact * im_exact
        max_ft_auto_err = arb_max_up(max_ft_auto_err, abs(ft_Q2 - qh2))

    assert max_re_err < arb("1e-68")
    assert max_im_err < arb("1e-68")
    assert max_ft_auto_err < arb("1e-65")

    # Confirm all 3 historical Track 12B doc/comment typos are cleanly eliminated in v2.0.0!
    sign_typo_present = ("-i * 4 u cos(pi u) / (pi (4 u^2 - 1))" in paper_text) or ("-i * 4 u cos(pi u) / (pi (4 u^2 - 1))" in validate_text)
    c_q_star_q_typo_present = "Q_2 = q * q (" in c_text
    validate_q2p_1plus_typo_present = "Q_2'(1+) = -1" in validate_text
    assert not sign_typo_present, "Residual qhat(u) sign typo found!"
    assert not c_q_star_q_typo_present, "Residual Q_2 = q * q comment typo found in C source!"
    assert not validate_q2p_1plus_typo_present, "Residual Q_2'(1+) = -1 comment typo found!"

    max_q2_gl_err = arb(0)
    max_q2p_gl_err = arb(0)
    max_q2pp_gl_err = arb(0)
    max_conv_neg_err = arb(0)
    for k in range(1, 26):
        a = arb(k) / arb(26)
        c0, c1, c2 = eval_Q2_exact_jet(a)
        g0, g1, g2 = eval_Q2_jet_gl64(a)
        conv_wrong = gl64_integrate(lambda t: (pi * t).sin() * (pi * (a - t)).sin(), a - half, half, panels=1)
        max_q2_gl_err = arb_max_up(max_q2_gl_err, abs(c0 - g0))
        max_q2p_gl_err = arb_max_up(max_q2p_gl_err, abs(c1 - g1))
        max_q2pp_gl_err = arb_max_up(max_q2pp_gl_err, abs(c2 - g2))
        max_conv_neg_err = arb_max_up(max_conv_neg_err, abs(conv_wrong + c0))

    q2_0 = eval_Q2_exact_jet(arb(0))[0]
    q2_1 = eval_Q2_exact_jet(arb(1))[0]
    q2_085 = eval_Q2_exact_jet(arb(85) / arb(100))[0]
    qhat_0 = eval_qhat_imag_exact(arb(0))
    qhat_half = eval_qhat_imag_exact(arb(1) / arb(2))
    assert abs(q2_0 - arb(1) / arb(2)) < arb("1e-72")
    assert abs(q2_1) < arb("1e-72")
    assert q2_085 < arb("-0.139")
    assert qhat_0 == arb(0)
    assert abs(qhat_half + arb(1) / arb(2)) < arb("1e-72")
    assert max_q2_gl_err < arb("1e-68") and max_q2p_gl_err < arb("1e-68") and max_q2pp_gl_err < arb("1e-68")
    assert max_conv_neg_err < arb("1e-68")

    l1_q = gl64_integrate(lambda t: abs((pi * t).sin()), arb(0), half) * arb(2)
    assert abs(l1_q - arb(2) / pi) < arb("1e-72") and l1_q < arb(1)
    c_tail = arb(8) / (arb(3) * pi)
    assert c_tail < arb(1)
    max_1pu_hi = arb(0)
    for (seg_lo, seg_hi, n_seg) in ((0, 5, 1000), (5, 100, 1900)):
        h_seg = arb(seg_hi - seg_lo) / arb(n_seg)
        for i in range(n_seg):
            u0 = arb(seg_lo) + h_seg * arb(i)
            u1 = arb(seg_lo) + h_seg * arb(i + 1)
            ub = u0.union(u1)
            val = (arb(1) + ub) * abs(eval_qhat_imag_exact(ub))
            if val.upper() > max_1pu_hi:
                max_1pu_hi = arb(val.upper())
    assert max_1pu_hi < arb(1)

    print(f"  [PASS] GL64 self-test < 1e-72 | Re(qhat) <= {float(max_re_err.upper()):.2e} | Im(qhat) err <= {float(max_im_err.upper()):.2e} | FT(Q_2) err <= {float(max_ft_auto_err.upper()):.2e}", flush=True)
    print(f"  [PASS] Q_2 vs GL64 (25 pts): val={float(max_q2_gl_err.upper()):.2e}, d1={float(max_q2p_gl_err.upper()):.2e}, d2={float(max_q2pp_gl_err.upper()):.2e} | sup_[0,100](1+u)|qhat| <= {float(max_1pu_hi.upper()):.6f}", flush=True)
    print("  [PASS] All 3 historical doc/comment typos confirmed FIXED (sign=False, Q_2=q*q=False, Q_2'(1+)=-1=False)", flush=True)

    return {
        "status": "PASS",
        "qhat_100pts_max_re_err": float(max_re_err.upper()),
        "qhat_100pts_max_im_err": float(max_im_err.upper()),
        "q2_fourier_100pts_max_err": float(max_ft_auto_err.upper()),
        "q2_gl64_25pts_max_val_err": float(max_q2_gl_err.upper()),
        "certified_sup_1pu_qhat_0_100": float(max_1pu_hi.upper()),
        "historical_doc_typos_remaining": {
            "qhat_sign_typo": sign_typo_present,
            "c_comment_q_star_q_typo": c_q_star_q_typo_present,
            "validate_q2p_1plus_typo": validate_q2p_1plus_typo_present,
        },
    }


# ==============================================================================
# PART 2: CHECKPOINT 2 — THEOREM 2.4, TERMINAL TAIL c_K=0, GEVREY-2 INVARIANCE
# ==============================================================================

def eval_delta_full_point_arb(basis, b_arbs, c_arbs, K, N_div, alpha_fr):
    dp = arb(0)
    dq = arb(0)
    dp_k_lt_K = arb(0)
    dp_k_eq_K = arb(0)

    def p2_pt(x_fr):
        ax = abs(x_fr)
        if ax >= 1:
            return arb(0)
        return eval_P2_exact_jet(basis, arb(ax.numerator) / arb(ax.denominator))[0]

    def q2_pt(x_fr):
        ax = abs(x_fr)
        if ax >= 1:
            return arb(0)
        return eval_Q2_exact_jet(arb(ax.numerator) / arb(ax.denominator))[0]

    t0_p = b_arbs[0] * p2_pt(alpha_fr)
    t0_q = c_arbs[0] * q2_pt(alpha_fr)
    dp += t0_p
    dq += t0_q
    dp_k_lt_K += t0_p

    for k in range(1, K + 1):
        kw = Fraction(k, N_div)
        tp = b_arbs[k] * (p2_pt(alpha_fr - kw) + p2_pt(alpha_fr + kw))
        tq = c_arbs[k] * (q2_pt(alpha_fr - kw) + q2_pt(alpha_fr + kw))
        dp += tp
        dq += tq
        if k < K:
            dp_k_lt_K += tp
        else:
            dp_k_eq_K += tp
    return dp, dq, dp_k_lt_K, dp_k_eq_K


def run_checkpoint_2(cert_data):
    print("\n=== CHECKPOINT 2: THEOREM 2.4, c_K=0 TERMINAL TAIL (25 ARB PTS) & GEVREY-2 AUDIT ===", flush=True)
    res = {}

    for tkey, label in [("target1_simple_online", "target1"), ("target2_distinct_zeros", "target2")]:
        c = cert_data[tkey]
        basis = parse_kernel_basis(c["harmonics_rational"])
        N_div = int(c["N_div"])
        K = int(c["K"])
        omega_fr = Fraction(1, N_div)
        A_max_fr = Fraction(K, N_div) + 1
        A_tail_lo_fr = A_max_fr - omega_fr

        if label == "target1":
            b_int = c["b_int"]
            c_int = c["c_int"]
            assert len(b_int) == K + 1 and len(c_int) == K + 1
            assert b_int[K] > 0 and c_int[K] == 0
            b_arbs = [arb(int(v)) / arb(B_SCALE) for v in b_int]
            c_arbs = [arb(int(v)) / arb(B_SCALE) for v in c_int]

            min_interior_val = None
            for j in range(25):
                alpha_fr = A_tail_lo_fr + Fraction(j, 24) * omega_fr
                dp, dq, dp_lt, dp_K = eval_delta_full_point_arb(basis, b_arbs, c_arbs, K, N_div, alpha_fr)
                assert dq == arb(0) and dp_lt == arb(0)
                if j < 24:
                    assert dp_K > arb(0)
                    if min_interior_val is None or dp_K.lower() < min_interior_val:
                        min_interior_val = dp_K.lower()
                else:
                    assert dp_K == arb(0)

            u_grid = np.linspace(0.0, 30.0, 2001)
            th_grid = 2.0 * math.pi * (1.0 / N_div) * u_grid
            ks = np.arange(1, K + 1)[None, :]
            cos_m = np.cos(th_grid[:, None] * ks)
            b_fl = np.array(b_int, dtype=np.float64) / B_SCALE
            c_fl = np.array(c_int, dtype=np.float64) / B_SCALE
            B_vals = b_fl[0] + 2.0 * (cos_m @ b_fl[1:])
            C_vals = c_fl[0] + 2.0 * (cos_m @ c_fl[1:])
            ph2_vals = np.array([float(eval_phat_jet(basis, arb(float(u)))[0].mid()) ** 2 for u in u_grid])
            qh2_vals = np.array([float(eval_qhat_sq_exact(arb(float(u))).mid()) for u in u_grid])
            G_vals = ph2_vals * B_vals + qh2_vals * C_vals
            max_viol = float(np.max(G_vals - ph2_vals))
            min_G = float(np.min(G_vals))
            assert max_viol <= 0.0 and min_G < -1e-4

            res["target1"] = {
                "b_K": int(b_int[K]),
                "c_K": int(c_int[K]),
                "terminal_min_interior_Delta": float(min_interior_val),
                "dense_2001pts_max_G_minus_phat2": max_viol,
                "dense_2001pts_min_G_repulsion": min_G,
            }
            print(f"  [PASS T1] b_K={b_int[K]}>0, c_K=0 | 25/25 Arb pts PASS (min={float(min_interior_val):.3e}) | min G={min_G:+.5f}<0, max viol={max_viol:.3e}<=0", flush=True)

        else:
            b11, b12, b22 = c["b11_int"], c["b12_int"], c["b22_int"]
            c11, c12, c22 = c["c11_int"], c["c12_int"], c["c22_int"]
            assert b11[K] > 0 and b22[K] > 0 and b12[K] == 0
            assert c11[K] == 0 and c12[K] == 0 and c22[K] == 0
            b11_a = [arb(int(v)) / arb(B_SCALE) for v in b11]
            b12_a = [arb(int(v)) / arb(B_SCALE) for v in b12]
            b22_a = [arb(int(v)) / arb(B_SCALE) for v in b22]
            c11_a = [arb(int(v)) / arb(B_SCALE) for v in c11]
            c12_a = [arb(int(v)) / arb(B_SCALE) for v in c12]
            c22_a = [arb(int(v)) / arb(B_SCALE) for v in c22]

            min_interior_eig = None
            for j in range(25):
                alpha_fr = A_tail_lo_fr + Fraction(j, 24) * omega_fr
                d11_p, d11_q, d11_lt, d11_K = eval_delta_full_point_arb(basis, b11_a, c11_a, K, N_div, alpha_fr)
                d12_p, d12_q, d12_lt, d12_K = eval_delta_full_point_arb(basis, b12_a, c12_a, K, N_div, alpha_fr)
                d22_p, d22_q, d22_lt, d22_K = eval_delta_full_point_arb(basis, b22_a, c22_a, K, N_div, alpha_fr)
                assert d11_q == arb(0) and d12_q == arb(0) and d22_q == arb(0)
                assert d11_lt == arb(0) and d12_lt == arb(0) and d22_lt == arb(0)
                assert d12_K == arb(0)
                if j < 24:
                    assert d11_K > arb(0) and d22_K > arb(0)
                    ev = min(d11_K.lower(), d22_K.lower())
                    if min_interior_eig is None or ev < min_interior_eig:
                        min_interior_eig = ev
                else:
                    assert d11_K == arb(0) and d22_K == arb(0)

            u_grid = np.linspace(0.0, 30.0, 2001)
            th_grid = 2.0 * math.pi * (1.0 / N_div) * u_grid
            ks = np.arange(1, K + 1)[None, :]
            cos_m = np.cos(th_grid[:, None] * ks)

            def evp(arr):
                fl = np.array(arr, dtype=np.float64) / B_SCALE
                return fl[0] + 2.0 * (cos_m @ fl[1:])

            B11, B12, B22 = evp(b11), evp(b12), evp(b22)
            C11, C12, C22 = evp(c11), evp(c12), evp(c22)
            ph2_vals = np.array([float(eval_phat_jet(basis, arb(float(u)))[0].mid()) ** 2 for u in u_grid])
            qh2_vals = np.array([float(eval_qhat_sq_exact(arb(float(u))).mid()) for u in u_grid])
            v11 = float(np.max(ph2_vals * B11 + qh2_vals * C11 - 1.0 * ph2_vals))
            v12 = float(np.max(ph2_vals * B12 + qh2_vals * C12 - 2.0 * ph2_vals))
            v22 = float(np.max(ph2_vals * B22 + qh2_vals * C22 - 4.0 * ph2_vals))
            assert v11 <= 0.0 and v12 <= 0.0 and v22 <= 0.0
            lam_max_C = 0.5 * (C11 + C22 + np.sqrt((C11 - C22) ** 2 + 4.0 * C12 ** 2))
            C_max_eig = float(np.max(lam_max_C))

            res["target2"] = {
                "b11_K": int(b11[K]),
                "b12_K": int(b12[K]),
                "b22_K": int(b22[K]),
                "c_K_all_zero": True,
                "terminal_min_interior_eig": float(min_interior_eig),
                "dense_2001pts_max_viol": {"11": v11, "12": v12, "22": v22},
                "matrix_C_max_eigenvalue_not_required_NSD": C_max_eig,
            }
            print(f"  [PASS T2] B_K=diag({b11[K]},{b22[K]})>0, b12_K=0, C_K=0 | 25/25 Arb pts PASS (min={float(min_interior_eig):.3e}) | max viol<=0 | max eig(C)={C_max_eig:+.5f}", flush=True)

    return res


# ==============================================================================
# PART 3: CHECKPOINT 3 — HOSTILE C11 AUDIT & 9 ADVERSARIAL SYNTHETIC TRAPS
# ==============================================================================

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


def load_lib(lib_path):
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
        p64, p64, p64, p64, p64, p64, p64, p64, p64, p64, p64, p64,
        ctypes.POINTER(FourierAuditResult),
    ]
    lib.fourier_audit_Delta_2env_int128_chunk.restype = ctypes.c_int
    lib.fourier_audit_Delta2x2_2env_int128_chunk.argtypes = [
        ctypes.c_int64, ctypes.c_int64, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        ctypes.c_int64, ctypes.c_int64,
        p64, p64, p64, p64, p64, p64,
        p64, p64, p64, p64, p64, p64, p64, p64, p64, p64,
        ctypes.POINTER(Matrix2x2AuditResult),
    ]
    lib.fourier_audit_Delta2x2_2env_int128_chunk.restype = ctypes.c_int
    return lib


def unload_lib(lib):
    if lib is None:
        return
    if sys.platform == "win32":
        try:
            import _ctypes
            _ctypes.FreeLibrary(lib._handle)
        except Exception:
            pass


def build_independent_cos_table(N_th):
    cos_lo = np.empty(N_th + 1, dtype=np.int64)
    cos_hi = np.empty(N_th + 1, dtype=np.int64)
    step = arb.pi() / arb(2 * N_th)
    sc = arb(Q_SCALE)
    for q in range(N_th + 1):
        val = (step * arb(q)).cos() * sc
        cos_lo[q] = exact_floor_arb(val)
        cos_hi[q] = exact_ceil_arb(val)
    return np.ascontiguousarray(cos_lo), np.ascontiguousarray(cos_hi)


def build_independent_kernel2_tables(eval_fn, N_div, S_sub):
    M = N_div * S_sub
    k_lo = np.empty(M, dtype=np.int64)
    k_hi = np.empty(M, dtype=np.int64)
    kp_lo = np.empty(M, dtype=np.int64)
    kp_hi = np.empty(M, dtype=np.int64)
    kpp_hi = np.empty(M, dtype=np.int64)
    sc = arb(P_SCALE)
    inv_M = arb(1) / arb(M)
    for d in range(M):
        a0 = arb(d) * inv_M
        a1 = arb(d + 1) * inv_M
        mid = (a0 + a1) / arb(2)
        box = a0.union(a1)
        v0, v1, _ = eval_fn(mid)
        _, _, v2b = eval_fn(box)
        k_lo[d] = exact_floor_arb(v0 * sc)
        k_hi[d] = exact_ceil_arb(v0 * sc)
        kp_lo[d] = exact_floor_arb(v1 * sc)
        kp_hi[d] = exact_ceil_arb(v1 * sc)
        kpp_hi[d] = exact_ceil_arb(abs(v2b).upper() * sc)
    return (np.ascontiguousarray(k_lo), np.ascontiguousarray(k_hi),
            np.ascontiguousarray(kp_lo), np.ascontiguousarray(kp_hi),
            np.ascontiguousarray(kpp_hi))


def ptr64(arr):
    return arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int64))


def run_checkpoint_3(cert_data, lib, c_text, t1_tables, t2_tables):
    print("\n=== CHECKPOINT 3: HOSTILE C11 CODE, __int128 HEADROOM & 9 HARDENED TRAP TESTS ===", flush=True)
    traps = {}
    t1 = cert_data["target1_simple_online"]
    t2 = cert_data["target2_distinct_zeros"]

    N_small = 1024
    s_cos_lo, s_cos_hi = build_independent_cos_table(N_small)
    r_small_hi = exact_ceil_arb((arb.pi() / arb(2 * N_small)) * arb(R_SCALE))

    # TRAP 1: C > 0 violation trap (limit_mult = 0)
    c_viol = np.ascontiguousarray(np.array([2, 0, 0], dtype=np.int64))
    res1 = FourierAuditResult()
    rc = lib.fourier_audit_B_int128_chunk(0, N_small, N_small, 2, 0, B_SCALE, Q_SCALE, R_SCALE, r_small_hi, 0,
                                          ptr64(c_viol), ptr64(s_cos_lo), ptr64(s_cos_hi), ctypes.byref(res1))
    assert rc == 0 and res1.n_fail == N_small and res1.extreme_val_1e12 > 0
    c_spike = np.ascontiguousarray(np.array([-1000, 0, -503], dtype=np.int64))
    r_sm = arb.pi() / arb(2 * N_small)
    rem2_sp = exact_ceil_arb(arb(2 * 4 * 503) * (r_sm * r_sm / arb(2)) * arb(Q_SCALE))
    res1b = FourierAuditResult()
    rc = lib.fourier_audit_B_int128_chunk(0, N_small, N_small, 2, 0, B_SCALE, Q_SCALE, R_SCALE, r_small_hi, rem2_sp,
                                          ptr64(c_spike), ptr64(s_cos_lo), ptr64(s_cos_hi), ctypes.byref(res1b))
    assert rc == 0 and res1b.n_fail > 0 and res1b.extreme_val_1e12 > 0
    traps["trap1_C_gt_0_violation"] = {"caught": True, "const_n_fail": int(res1.n_fail), "spike_n_fail": int(res1b.n_fail)}

    # TRAP 2: B > limit_mult for 1, 2, 4
    for lmult in (1, 2, 4):
        b_viol = np.ascontiguousarray(np.array([lmult * B_SCALE + 2, 0], dtype=np.int64))
        r_out = FourierAuditResult()
        rc = lib.fourier_audit_B_int128_chunk(0, N_small, N_small, 1, lmult, B_SCALE, Q_SCALE, R_SCALE, r_small_hi, 0,
                                              ptr64(b_viol), ptr64(s_cos_lo), ptr64(s_cos_hi), ctypes.byref(r_out))
        assert rc == 0 and r_out.n_fail == N_small and r_out.extreme_val_1e12 > lmult * Q_SCALE
    traps["trap2_B_gt_limit_mult_1_2_4"] = {"caught": True}

    # TRAP 3: Q_2 sign-flip trap (simulating q * q instead of q * q_tilde)
    b1_arr = np.ascontiguousarray(np.array(t1["b_int"], dtype=np.int64))
    c1_arr = np.ascontiguousarray(np.array(t1["c_int"], dtype=np.int64))
    _, _, p2_1, q2_1 = t1_tables
    q2_1_flip = (-q2_1[1], -q2_1[0], -q2_1[3], -q2_1[2], q2_1[4])
    res3_t1 = FourierAuditResult()
    rc = lib.fourier_audit_Delta_2env_int128_chunk(
        0, 5000, int(t1["N_div"]), int(t1["S_sub"]), int(t1["K"]), B_SCALE, P_SCALE,
        ptr64(b1_arr), ptr64(c1_arr),
        ptr64(p2_1[0]), ptr64(p2_1[1]), ptr64(p2_1[2]), ptr64(p2_1[3]), ptr64(p2_1[4]),
        ptr64(q2_1_flip[0]), ptr64(q2_1_flip[1]), ptr64(q2_1_flip[2]), ptr64(q2_1_flip[3]), ptr64(q2_1_flip[4]),
        ctypes.byref(res3_t1))
    assert rc == 0 and res3_t1.n_fail > 0 and res3_t1.extreme_val_1e12 < 0

    b11_a = np.ascontiguousarray(np.array(t2["b11_int"], dtype=np.int64))
    b12_a = np.ascontiguousarray(np.array(t2["b12_int"], dtype=np.int64))
    b22_a = np.ascontiguousarray(np.array(t2["b22_int"], dtype=np.int64))
    c11_a = np.ascontiguousarray(np.array(t2["c11_int"], dtype=np.int64))
    c12_a = np.ascontiguousarray(np.array(t2["c12_int"], dtype=np.int64))
    c22_a = np.ascontiguousarray(np.array(t2["c22_int"], dtype=np.int64))
    _, _, p2_2, q2_2 = t2_tables
    q2_2_flip = (-q2_2[1], -q2_2[0], -q2_2[3], -q2_2[2], q2_2[4])
    res3_t2 = Matrix2x2AuditResult()
    rc = lib.fourier_audit_Delta2x2_2env_int128_chunk(
        0, 5000, int(t2["N_div"]), int(t2["S_sub"]), int(t2["K"]), B_SCALE, P_SCALE,
        ptr64(b11_a), ptr64(b12_a), ptr64(b22_a), ptr64(c11_a), ptr64(c12_a), ptr64(c22_a),
        ptr64(p2_2[0]), ptr64(p2_2[1]), ptr64(p2_2[2]), ptr64(p2_2[3]), ptr64(p2_2[4]),
        ptr64(q2_2_flip[0]), ptr64(q2_2_flip[1]), ptr64(q2_2_flip[2]), ptr64(q2_2_flip[3]), ptr64(q2_2_flip[4]),
        ctypes.byref(res3_t2))
    assert rc == 0 and res3_t2.n_fail > 0 and res3_t2.min_lam_lo_1e12 < 0
    traps["trap3_Q2_sign_flip_T1_T2"] = {"caught": True, "t1_n_fail": int(res3_t1.n_fail), "t2_n_fail": int(res3_t2.n_fail)}

    # TRAP 4: (1/8) r_a^2 vs (1/2) r_a^2 divisor trap
    M_syn = 100
    z_syn = np.zeros(M_syn, dtype=np.int64)
    p_lo_s = z_syn.copy()
    p_hi_s = z_syn.copy()
    pp_lo_s = z_syn.copy()
    pp_hi_s = z_syn.copy()
    ppp_hi_s = z_syn.copy()
    p_lo_s[0] = 20000
    p_hi_s[0] = 20000
    ppp_hi_s[0] = 3_200_000_000
    b_syn = np.ascontiguousarray(np.array([B_SCALE, 0], dtype=np.int64))
    c_syn = np.ascontiguousarray(np.array([0, 0], dtype=np.int64))
    res4 = FourierAuditResult()
    rc = lib.fourier_audit_Delta_2env_int128_chunk(
        0, 1, 10, 10, 1, B_SCALE, P_SCALE, ptr64(b_syn), ptr64(c_syn),
        ptr64(p_lo_s), ptr64(p_hi_s), ptr64(pp_lo_s), ptr64(pp_hi_s), ptr64(ppp_hi_s),
        ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn),
        ctypes.byref(res4))
    assert rc == 0 and res4.n_fail == 1 and res4.extreme_val_1e12 == -20000
    traps["trap4_half_ra2_vs_eighth_ra2_divisor"] = {"caught": True, "exact_box_lo_1e12": int(res4.extreme_val_1e12)}

    # TRAP 5: 2x2 Sylvester indefinite trap
    p_one = z_syn.copy()
    p_one[0] = P_SCALE
    b11_s = np.ascontiguousarray(np.array([B_SCALE, 0], dtype=np.int64))
    b12_s = np.ascontiguousarray(np.array([B_SCALE + 100000, 0], dtype=np.int64))
    b22_s = np.ascontiguousarray(np.array([B_SCALE, 0], dtype=np.int64))
    res5 = Matrix2x2AuditResult()
    rc = lib.fourier_audit_Delta2x2_2env_int128_chunk(
        0, 1, 10, 10, 1, B_SCALE, P_SCALE,
        ptr64(b11_s), ptr64(b12_s), ptr64(b22_s), ptr64(c_syn), ptr64(c_syn), ptr64(c_syn),
        ptr64(p_one), ptr64(p_one), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn),
        ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn),
        ctypes.byref(res5))
    assert rc == 0 and res5.n_fail == 1 and res5.min_lam_lo_1e12 < 0 and res5.min_d11_lo_1e12 > 0 and res5.min_d22_lo_1e12 > 0
    traps["trap5_2x2_sylvester_indefinite"] = {"caught": True, "min_lam_1e12": int(res5.min_lam_lo_1e12)}

    # TRAP 6: 2x2 Gershgorin E_2 curvature remainder trap
    qpp_big = z_syn.copy()
    qpp_big[0] = 1_600_000_000_000_000
    b12_99 = np.ascontiguousarray(np.array([990_000_000, 0], dtype=np.int64))
    c11_neg = np.ascontiguousarray(np.array([-B_SCALE, 0], dtype=np.int64))
    res6 = Matrix2x2AuditResult()
    rc = lib.fourier_audit_Delta2x2_2env_int128_chunk(
        0, 1, 10, 10, 1, B_SCALE, P_SCALE,
        ptr64(b11_s), ptr64(b12_99), ptr64(b22_s), ptr64(c11_neg), ptr64(c_syn), ptr64(c_syn),
        ptr64(p_one), ptr64(p_one), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn),
        ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(qpp_big),
        ctypes.byref(res6))
    assert rc == 0 and res6.n_fail == 1 and res6.min_lam_lo_1e12 < 0
    traps["trap6_2x2_gershgorin_E2_remainder"] = {"caught": True, "min_lam_1e12": int(res6.min_lam_lo_1e12)}

    # TRAP 7: Reflected derivative sign trap
    p_v = z_syn.copy()
    p_v[0] = 500
    pp_v = z_syn.copy()
    pp_v[0] = 30000
    q_v = z_syn.copy()
    q_v[9] = 500
    qp_lo_v = z_syn.copy()
    qp_lo_v[9] = -10000
    qp_hi_v = z_syn.copy()
    qp_hi_v[9] = 40000
    b_t7 = np.ascontiguousarray(np.array([B_SCALE, 0], dtype=np.int64))
    c_t7_pos = np.ascontiguousarray(np.array([0, B_SCALE], dtype=np.int64))
    res7a = FourierAuditResult()
    rc = lib.fourier_audit_Delta_2env_int128_chunk(
        0, 1, 10, 10, 1, B_SCALE, P_SCALE, ptr64(b_t7), ptr64(c_t7_pos),
        ptr64(p_v), ptr64(p_v), ptr64(pp_v), ptr64(pp_v), ptr64(z_syn),
        ptr64(q_v), ptr64(q_v), ptr64(qp_lo_v), ptr64(qp_hi_v), ptr64(z_syn),
        ctypes.byref(res7a))
    assert rc == 0 and res7a.extreme_val_1e12 == 800
    c_t7_neg = np.ascontiguousarray(np.array([0, -B_SCALE], dtype=np.int64))
    res7b = FourierAuditResult()
    rc = lib.fourier_audit_Delta_2env_int128_chunk(
        0, 1, 10, 10, 1, B_SCALE, P_SCALE, ptr64(b_t7), ptr64(c_t7_neg),
        ptr64(p_v), ptr64(p_v), ptr64(pp_v), ptr64(pp_v), ptr64(z_syn),
        ptr64(q_v), ptr64(q_v), ptr64(qp_lo_v), ptr64(qp_hi_v), ptr64(z_syn),
        ctypes.byref(res7b))
    assert rc == 0 and res7b.extreme_val_1e12 == -350
    traps["trap7_reflection_sign_pos_and_neg_ck"] = {"caught": True, "pos_ck_box_lo": 800, "neg_ck_box_lo": -350}

    # TRAP 8: c_K != 0 terminal hazard proof
    t1_basis = parse_kernel_basis(t1["harmonics_rational"])
    a_near1 = arb(99) / arb(100)
    p2_n1 = eval_P2_exact_jet(t1_basis, a_near1)[0]
    q2_n1 = eval_Q2_exact_jet(a_near1)[0]
    assert p2_n1 > arb(0) and q2_n1 < arb(0)
    traps["trap8_cK_nonzero_terminal_hazard"] = {"verified": True, "ratio_Q2_over_P2_at_0p99": float((q2_n1 / p2_n1).mid())}

    # TRAP 9: HARDENED v2.0.0 DEFENSIVE INPUT GUARDS AND PORTABLE EXPORT MACRO
    null_p64 = ctypes.POINTER(ctypes.c_int64)()
    null_res1 = ctypes.POINTER(FourierAuditResult)()
    null_res2 = ctypes.POINTER(Matrix2x2AuditResult)()
    res9 = FourierAuditResult()
    res9m = Matrix2x2AuditResult()

    # 9a: r_hi_int < 0 rejected (-1)
    rc_neg_r = lib.fourier_audit_B_int128_chunk(
        0, 1, N_small, 1, 1, B_SCALE, Q_SCALE, R_SCALE, -1000, 0,
        ptr64(b_syn), ptr64(s_cos_lo), ptr64(s_cos_hi), ctypes.byref(res9))
    assert rc_neg_r == -1, f"Expected rc=-1 for r_hi_int < 0, got {rc_neg_r}"

    # 9b: m_begin < 0 rejected (-1) in all 3 kernels
    rc_mb1 = lib.fourier_audit_B_int128_chunk(
        -1, 1, N_small, 1, 1, B_SCALE, Q_SCALE, R_SCALE, r_small_hi, 0,
        ptr64(b_syn), ptr64(s_cos_lo), ptr64(s_cos_hi), ctypes.byref(res9))
    rc_mb2 = lib.fourier_audit_Delta_2env_int128_chunk(
        -1, 1, 10, 10, 1, B_SCALE, P_SCALE, ptr64(b_syn), ptr64(c_syn),
        ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn),
        ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn),
        ctypes.byref(res9))
    rc_mb3 = lib.fourier_audit_Delta2x2_2env_int128_chunk(
        -1, 1, 10, 10, 1, B_SCALE, P_SCALE,
        ptr64(b11_s), ptr64(b12_s), ptr64(b22_s), ptr64(c_syn), ptr64(c_syn), ptr64(c_syn),
        ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn),
        ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn),
        ctypes.byref(res9m))
    assert rc_mb1 == -1 and rc_mb2 == -1 and rc_mb3 == -1

    # 9c: m_begin >= m_end (with m_begin >= 0) returns rc=0 and n_checked=0 in all 3 kernels
    rc_em1 = lib.fourier_audit_B_int128_chunk(
        5, 5, N_small, 1, 1, B_SCALE, Q_SCALE, R_SCALE, r_small_hi, 0,
        ptr64(b_syn), ptr64(s_cos_lo), ptr64(s_cos_hi), ctypes.byref(res9))
    assert rc_em1 == 0 and res9.n_checked == 0 and res9.worst_idx == -1
    rc_em2 = lib.fourier_audit_Delta_2env_int128_chunk(
        5, 3, 10, 10, 1, B_SCALE, P_SCALE, ptr64(b_syn), ptr64(c_syn),
        ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn),
        ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn),
        ctypes.byref(res9))
    assert rc_em2 == 0 and res9.n_checked == 0 and res9.worst_idx == -1
    rc_em3 = lib.fourier_audit_Delta2x2_2env_int128_chunk(
        5, 5, 10, 10, 1, B_SCALE, P_SCALE,
        ptr64(b11_s), ptr64(b12_s), ptr64(b22_s), ptr64(c_syn), ptr64(c_syn), ptr64(c_syn),
        ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn),
        ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn),
        ctypes.byref(res9m))
    assert rc_em3 == 0 and res9m.n_checked == 0 and res9m.worst_idx == -1

    # 9d: NULL pointer guards rejected (-1) across all 3 kernels
    rc_np1a = lib.fourier_audit_B_int128_chunk(
        0, 1, N_small, 1, 1, B_SCALE, Q_SCALE, R_SCALE, r_small_hi, 0,
        null_p64, ptr64(s_cos_lo), ptr64(s_cos_hi), ctypes.byref(res9))
    rc_np1b = lib.fourier_audit_B_int128_chunk(
        0, 1, N_small, 1, 1, B_SCALE, Q_SCALE, R_SCALE, r_small_hi, 0,
        ptr64(b_syn), ptr64(s_cos_lo), ptr64(s_cos_hi), null_res1)
    rc_np2 = lib.fourier_audit_Delta_2env_int128_chunk(
        0, 1, 10, 10, 1, B_SCALE, P_SCALE, null_p64, ptr64(c_syn),
        ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn),
        ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn),
        ctypes.byref(res9))
    rc_np3 = lib.fourier_audit_Delta2x2_2env_int128_chunk(
        0, 1, 10, 10, 1, B_SCALE, P_SCALE,
        ptr64(b11_s), ptr64(b12_s), ptr64(b22_s), ptr64(c_syn), ptr64(c_syn), ptr64(c_syn),
        ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn),
        ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn), ptr64(z_syn),
        null_res2)
    assert rc_np1a == -1 and rc_np1b == -1 and rc_np2 == -1 and rc_np3 == -1

    # 9e: Portable #ifdef _WIN32 + EXPORT_API macro verified
    has_portable_export = ("#ifdef _WIN32" in c_text) and ("#define EXPORT_API __declspec(dllexport)" in c_text) and ('__attribute__((visibility("default")))' in c_text)
    assert has_portable_export, "Missing portable EXPORT_API macro!"

    traps["trap9_hardened_v2_guards_and_export"] = {
        "r_hi_int_negative_rc": int(rc_neg_r),
        "m_begin_negative_all3_rc": [int(rc_mb1), int(rc_mb2), int(rc_mb3)],
        "m_begin_ge_m_end_empty_all3_ok": True,
        "null_pointer_guards_all3_rc": [int(rc_np1a), int(rc_np1b), int(rc_np2), int(rc_np3)],
        "portable_export_api_present": has_portable_export,
    }

    # __int128 overflow headroom audit
    max_Bp_prod = 0
    max_Bp_name = ""
    r_hi_524k = exact_ceil_arb((arb.pi() / arb(2 * 524288)) * arb(R_SCALE))
    all_polys = [
        ("T1_B", t1["b_int"]), ("T1_C", t1["c_int"]),
        ("T2_B11", t2["b11_int"]), ("T2_B12", t2["b12_int"]), ("T2_B22", t2["b22_int"]),
        ("T2_C11", t2["c11_int"]), ("T2_C12", t2["c12_int"]), ("T2_C22", t2["c22_int"]),
    ]
    for pname, parr in all_polys:
        sum_2k_abs = sum(2 * k * abs(int(parr[k])) for k in range(1, len(parr)))
        worst_prod = (sum_2k_abs * Q_SCALE) * r_hi_524k
        if worst_prod > max_Bp_prod:
            max_Bp_prod = worst_prod
            max_Bp_name = pname
    int128_max = (1 << 127) - 1
    headroom_ratio = int128_max / max_Bp_prod
    bits_used = max_Bp_prod.bit_length()

    print(f"  [PASS] Traps 1-8 ALL CAUGHT / VERIFIED | __int128 worst headroom ({max_Bp_name}): {bits_used}/127 bits ({headroom_ratio:.1f}x margin)", flush=True)
    print("  [PASS] Trap 9 HARDENED v2.0.0 GUARDS VERIFIED: r_hi_int<0 (-1), m_begin<0 (-1 x3), m_begin>=m_end (0/0 x3), NULL guards (-1 x4), portable EXPORT_API", flush=True)

    return {
        "status": "PASS",
        "traps": traps,
        "int128_overflow_audit": {
            "worst_polynomial": max_Bp_name,
            "worst_abs_Bp_times_r_hi_bits": bits_used,
            "signed_int128_bits": 127,
            "safety_factor": round(headroom_ratio, 2),
        },
    }


# ==============================================================================
# PART 4: CHECKPOINT 4 — INDEPENDENT ZERO-SHARED-CODE PURE-256-BIT-ARB AUDIT
# ==============================================================================

def verify_1d_pos_mvt_arb(eval_vd, lo, hi, n_boxes):
    h = (hi - lo) / arb(n_boxes)
    rad = h / arb(2)
    min_lb = None
    for i in range(n_boxes):
        a = lo + h * arb(i)
        b = lo + h * arb(i + 1)
        mid = (a + b) / arb(2)
        box = a.union(b)
        fm, _ = eval_vd(mid)
        _, dfb = eval_vd(box)
        lb = (fm - abs(dfb) * rad).lower()
        if min_lb is None or lb < min_lb:
            min_lb = lb
        if not (lb > arb(0)):
            return False, min_lb
    return True, min_lb


def verify_trig_top100_pure_arb(coef_int, K, limit_mult, N_th, c_worst_m):
    n_fft = 4 * N_th
    buf = np.zeros(n_fft, dtype=np.float64)
    fl = np.array(coef_int, dtype=np.float64) / B_SCALE
    buf[0] = fl[0]
    buf[1:K + 1] = fl[1:K + 1]
    buf[n_fft - K:n_fft] = fl[K:0:-1]
    vals_all = np.fft.rfft(buf).real
    mid_vals = vals_all[1:2 * N_th:2]
    top_idx = list(np.argpartition(-mid_vals, 100)[:100])
    if c_worst_m not in top_idx:
        top_idx[-1] = int(c_worst_m)

    r = arb.pi() / arb(2 * N_th)
    M2_sum = sum(2 * k * k * abs(int(coef_int[k])) for k in range(1, K + 1))
    rem2 = (arb(M2_sum) / arb(B_SCALE)) * (r * r / arb(2))
    c_arbs = [arb(int(v)) / arb(B_SCALE) for v in coef_int]
    lim = arb(limit_mult)

    max_ub = None
    worst_m_arb = -1
    for m in top_idx:
        m = int(m)
        th_m = (arb(2 * m + 1) * arb.pi()) / arb(2 * N_th)
        v = c_arbs[0]
        dv = arb(0)
        for k in range(1, K + 1):
            ck = c_arbs[k]
            if ck == arb(0):
                continue
            ang = arb(k) * th_m
            v += arb(2) * ck * ang.cos()
            dv -= arb(2) * arb(k) * ck * ang.sin()
        ub = (v + abs(dv) * r + rem2).upper()
        assert ub <= lim, f"Pure-Arb top-100 trig box FAILED at m={m}: ub={ub} > {limit_mult}"
        if max_ub is None or ub > max_ub:
            max_ub = ub
            worst_m_arb = m
    return float(max_ub), worst_m_arb, len(top_idx)


def eval_2env_val_and_d1_direct_arb(basis, b_arbs, c_arbs, K, N_div, alpha_arg):
    omega = arb(1) / arb(N_div)
    val = arb(0)
    d1 = arb(0)
    a_lo = float(alpha_arg.lower())
    a_hi = float(alpha_arg.upper())

    def accum_one(cf, shift_k, is_P2, plus_sign):
        nonlocal val, d1
        if cf == arb(0):
            return
        arg = alpha_arg + arb(shift_k) * omega if plus_sign else alpha_arg - arb(shift_k) * omega
        if arg.upper() <= arb(-1) or arg.lower() >= arb(1):
            return
        if arg.lower() >= arb(0):
            u = arg
            sgn = arb(1)
        else:
            assert arg.upper() <= arb(0)
            u = -arg
            sgn = arb(-1)
        if u.lower() >= arb(1):
            return
        j0, j1, _ = eval_P2_exact_jet(basis, u) if is_P2 else eval_Q2_exact_jet(u)
        val += cf * j0
        d1 += cf * sgn * j1

    if a_lo < 1.0:
        accum_one(b_arbs[0], 0, True, True)
        accum_one(c_arbs[0], 0, False, True)

    k_min = max(1, int(math.floor((a_lo - 1.0) * N_div)))
    k_max = min(K, int(math.ceil((a_hi + 1.0) * N_div)))
    for k in range(k_min, k_max + 1):
        accum_one(b_arbs[k], k, True, False)
        accum_one(c_arbs[k], k, False, False)
    k_plus_max = min(K, int(math.ceil((1.0 - a_lo) * N_div)))
    for k in range(1, k_plus_max + 1):
        accum_one(b_arbs[k], k, True, True)
        accum_one(c_arbs[k], k, False, True)
    return val, d1


def mvt_1st_order_verify_scalar_box(basis, b_arbs, c_arbs, K, N_div, a0, a1, depth=0, max_depth=12):
    mid = (a0 + a1) / arb(2)
    rad = (a1 - a0) / arb(2)
    box = a0.union(a1)
    vm, _ = eval_2env_val_and_d1_direct_arb(basis, b_arbs, c_arbs, K, N_div, mid)
    _, d1b = eval_2env_val_and_d1_direct_arb(basis, b_arbs, c_arbs, K, N_div, box)
    lb = (vm - abs(d1b) * rad).lower()
    if lb > arb(0):
        return True, lb, 1
    if depth >= max_depth:
        return False, lb, 1
    okL, lbL, nL = mvt_1st_order_verify_scalar_box(basis, b_arbs, c_arbs, K, N_div, a0, mid, depth + 1, max_depth)
    okR, lbR, nR = mvt_1st_order_verify_scalar_box(basis, b_arbs, c_arbs, K, N_div, mid, a1, depth + 1, max_depth)
    return (okL and okR), min(lbL, lbR), (nL + nR)


def eval_2env_2x2_val_d1_shared(basis, bs_a, cs_a, K, N_div, alpha_arg):
    omega = arb(1) / arb(N_div)
    vals = [arb(0), arb(0), arb(0)]
    d1s = [arb(0), arb(0), arb(0)]
    a_lo = float(alpha_arg.lower())
    a_hi = float(alpha_arg.upper())

    def accum_shift(k_idx, plus_sign):
        arg = alpha_arg + arb(k_idx) * omega if plus_sign else alpha_arg - arb(k_idx) * omega
        if arg.upper() <= arb(-1) or arg.lower() >= arb(1):
            return
        if arg.lower() >= arb(0):
            u = arg
            sgn = arb(1)
        else:
            assert arg.upper() <= arb(0)
            u = -arg
            sgn = arb(-1)
        if u.lower() >= arb(1):
            return
        p0, p1, _ = eval_P2_exact_jet(basis, u)
        q0, q1, _ = eval_Q2_exact_jet(u)
        for comp in range(3):
            bk = bs_a[comp][k_idx]
            ck = cs_a[comp][k_idx]
            if bk != arb(0):
                vals[comp] += bk * p0
                d1s[comp] += bk * sgn * p1
            if ck != arb(0):
                vals[comp] += ck * q0
                d1s[comp] += ck * sgn * q1

    if a_lo < 1.0:
        accum_shift(0, True)
    k_min = max(1, int(math.floor((a_lo - 1.0) * N_div)))
    k_max = min(K, int(math.ceil((a_hi + 1.0) * N_div)))
    for k in range(k_min, k_max + 1):
        accum_shift(k, False)
    k_plus_max = min(K, int(math.ceil((1.0 - a_lo) * N_div)))
    for k in range(1, k_plus_max + 1):
        accum_shift(k, True)
    return vals, d1s


def weyl_mvt_1st_order_verify_2x2_box(basis, bs_a, cs_a, K, N_div, a0, a1, depth=0, max_depth=14):
    mid = (a0 + a1) / arb(2)
    rad = (a1 - a0) / arb(2)
    box = a0.union(a1)
    vm, _ = eval_2env_2x2_val_d1_shared(basis, bs_a, cs_a, K, N_div, mid)
    _, d1b = eval_2env_2x2_val_d1_shared(basis, bs_a, cs_a, K, N_div, box)
    d11, d12, d22 = vm
    diff_d = d11 - d22
    disc = (diff_d * diff_d + arb(4) * d12 * d12).sqrt()
    lam_mid = (d11 + d22 - disc) / arb(2)
    u0 = arb(abs(d1b[0]).upper())
    u1 = arb(abs(d1b[1]).upper())
    u2 = arb(abs(d1b[2]).upper())
    err_frob = rad * (u0 * u0 + arb(2) * u1 * u1 + u2 * u2).sqrt()
    lb = (lam_mid - err_frob).lower()
    if lb > arb(0):
        return True, lb, 1
    if depth >= max_depth:
        return False, lb, 1
    okL, lbL, nL = weyl_mvt_1st_order_verify_2x2_box(basis, bs_a, cs_a, K, N_div, a0, mid, depth + 1, max_depth)
    okR, lbR, nR = weyl_mvt_1st_order_verify_2x2_box(basis, bs_a, cs_a, K, N_div, mid, a1, depth + 1, max_depth)
    return (okL and okR), min(lbL, lbR), (nL + nR)


def fast_numpy_midpoint_delta(p2_mid, q2_mid, b_int, c_int, K, S_sub, N_alpha):
    M_p2 = len(p2_mid)
    b_fl = np.array(b_int, dtype=np.float64) / B_SCALE
    c_fl = np.array(c_int, dtype=np.float64) / B_SCALE
    out = np.zeros(N_alpha, dtype=np.float64)
    n0 = min(N_alpha, M_p2)
    out[:n0] += b_fl[0] * p2_mid[:n0] + c_fl[0] * q2_mid[:n0]
    p2_rev = p2_mid[::-1]
    q2_rev = q2_mid[::-1]
    for k in range(1, K + 1):
        sh = k * S_sub
        bk = b_fl[k]
        ck = c_fl[k]
        i0 = sh
        i1 = min(N_alpha, sh + M_p2)
        if i0 < i1:
            out[i0:i1] += bk * p2_mid[:i1 - i0] + ck * q2_mid[:i1 - i0]
        j0 = max(0, sh - M_p2)
        j1 = min(N_alpha, sh)
        if j0 < j1:
            r0 = M_p2 - (sh - j0)
            r1 = M_p2 - (sh - j1)
            out[j0:j1] += bk * p2_rev[r0:r1] + ck * q2_rev[r0:r1]
        k1 = min(N_alpha, M_p2 - sh)
        if k1 > 0:
            out[:k1] += bk * p2_mid[sh:sh + k1] + ck * q2_mid[sh:sh + k1]
    return out


def sha256_arrays(*arrs):
    h = hashlib.sha256()
    for a in arrs:
        h.update(a.tobytes())
    return h.hexdigest()


def run_c_full_poly(lib, coef_int, K, limit_mult, N_th, cos_lo, cos_hi, n_workers=8):
    r_hi = exact_ceil_arb((arb.pi() / arb(2 * N_th)) * arb(R_SCALE))
    M2 = sum(2 * k * k * abs(int(coef_int[k])) for k in range(1, K + 1))
    r_full = arb.pi() / arb(2 * N_th)
    rem2 = exact_ceil_arb(arb(M2) * (r_full * r_full / arb(2)) * arb(Q_SCALE))
    edges = np.linspace(0, N_th, n_workers + 1, dtype=np.int64)
    res_list = [FourierAuditResult() for _ in range(n_workers)]
    arr = np.ascontiguousarray(np.array(coef_int, dtype=np.int64))

    def work(ci):
        rc = lib.fourier_audit_B_int128_chunk(
            int(edges[ci]), int(edges[ci + 1]), N_th, K, limit_mult,
            B_SCALE, Q_SCALE, R_SCALE, r_hi, rem2,
            ptr64(arr), ptr64(cos_lo), ptr64(cos_hi), ctypes.byref(res_list[ci]))
        assert rc == 0

    with ThreadPoolExecutor(max_workers=n_workers) as pool:
        list(pool.map(work, range(n_workers)))
    chk = sum(r.n_checked for r in res_list)
    fail = sum(r.n_fail for r in res_list)
    worst = max(res_list, key=lambda r: r.extreme_val_1e12)
    return chk, fail, int(worst.extreme_val_1e12), int(worst.worst_idx)


def run_checkpoint_4(cert_data, lib):
    print("\n=== CHECKPOINT 4: INDEPENDENT ZERO-SHARED-CODE PURE-256-BIT-ARB AUDIT ===", flush=True)
    res = {}
    t1_tables = None
    t2_tables = None
    cos_cache = {}

    for tkey, label in [("target1_simple_online", "target1"), ("target2_distinct_zeros", "target2")]:
        t0 = time.time()
        c = cert_data[tkey]
        basis = parse_kernel_basis(c["harmonics_rational"])
        N_div, K, N_th, S_sub = int(c["N_div"]), int(c["K"]), int(c["N_th"]), int(c["S_sub"])
        M_p2 = N_div * S_sub
        N_alpha = (K - 1 + N_div) * S_sub
        delta = q_rat_to_arb(c["delta_rational"])
        tau = q_rat_to_arb(c["tau_rational"])
        m_max = int(c["m_max"])

        print(f"\n  --- Independent Pure-Arb Audit: {label.upper()} ({len(c['harmonics_rational'])} harmonics, N_div={N_div}, K={K}) ---", flush=True)

        J1_cl, norm_cl = eval_J1_closed_form(basis)
        J1_gl, norm_gl = eval_J1_gl64(basis)
        j1_err = abs(J1_cl - J1_gl)
        assert abs(norm_cl - arb(1)) < arb("1e-68") and abs(norm_gl - arb(1)) < arb("1e-68")
        assert j1_err < arb("1e-65")
        ok_p, min_p_lb = verify_1d_pos_mvt_arb(lambda t: eval_p_jet(basis, t)[:2], arb(0), arb(1) / arb(2), 1024)
        assert ok_p and min_p_lb > arb(0)

        half = arb(1) / arb(2)
        h_p = half / arb(256)
        r_p = h_p / arb(2)
        p_max_hi = arb(0)
        dp_l1_hi = arb(0)
        for i in range(256):
            a = h_p * arb(i)
            b = h_p * arb(i + 1)
            pm = eval_p_jet(basis, (a + b) / arb(2))[0]
            dpb = eval_p_jet(basis, a.union(b))[1]
            ub = (pm + abs(dpb) * r_p).upper()
            if ub > p_max_hi:
                p_max_hi = arb(ub)
            dp_l1_hi += arb(2) * h_p * arb(abs(dpb).upper())
        Cp_hi = arb((arb(2) + (arb(2) * abs(eval_p_jet(basis, half)[0]) + dp_l1_hi) / arb.pi()).upper())

        max_p2_e = [arb(0), arb(0), arb(0)]
        for k in range(1, 16):
            a = arb(k) / arb(16)
            cl = eval_P2_exact_jet(basis, a)
            gl = eval_P2_jet_gl64(basis, a)
            for d in range(3):
                max_p2_e[d] = arb_max_up(max_p2_e[d], abs(cl[d] - gl[d]))
        max_p2_all = arb_max_up(arb_max_up(max_p2_e[0], max_p2_e[1]), max_p2_e[2])
        assert max_p2_all < arb("1e-65")
        print(f"    [4.1-4.2 PASS] J_1={float(J1_cl.upper()):.12f} (vs GL64 err={float(j1_err.upper()):.2e}) | P_2 jet vs GL64 err <= {float(max_p2_all.upper()):.2e} | p_min >= {float(min_p_lb):.6f}", flush=True)

        v_arbs = [q_rat_to_arb(s) for s in c["beurling_selberg_v_rational"]]
        M_bs = len(v_arbs)
        assert M_bs == 28
        h_bs = delta / arb(M_bs)
        two_pi = arb(2) * arb.pi()

        def eval_T(u):
            val = v_arbs[0]
            dv = arb(0)
            for j in range(1, M_bs):
                ang = two_pi * arb(j) * u
                val += arb(2) * v_arbs[j] * ang.cos()
                dv -= arb(2) * v_arbs[j] * two_pi * arb(j) * ang.sin()
            return val, dv

        def eval_M_minus_p(t):
            ht = h_bs * t
            pi_ht = arb.pi() * ht
            s = sinc_unnorm(pi_ht)
            ds = arb.pi() * h_bs * sinc_unnorm_deriv(pi_ht)
            tv, dtu = eval_T(ht)
            dtt = dtu * h_bs
            mv = h_bs * s * s * tv
            dmv = h_bs * (arb(2) * s * ds * tv + s * s * dtt)
            pv, dpv, _ = eval_p_jet(basis, t)
            return mv - pv, dmv - dpv

        ok_T, min_T_lb = verify_1d_pos_mvt_arb(eval_T, arb(0), half, 4096)
        ok_Mp, min_Mp_lb = verify_1d_pos_mvt_arb(eval_M_minus_p, arb(0), half, 2048)
        C_LS = v_arbs[0]
        assert ok_T and min_T_lb > arb(0) and ok_Mp and min_Mp_lb > arb(0) and arb(m_max) * C_LS <= tau
        print(f"    [4.3 PASS] Beurling-Selberg M_bs={M_bs}: T>={float(min_T_lb):.6f}, M_BS-p>={float(min_Mp_lb):.6f}, {m_max}*C_LS={float((arb(m_max)*C_LS).upper()):.7f} <= {float(tau.lower()):.2f}", flush=True)

        if N_th not in cos_cache:
            cos_cache[N_th] = build_independent_cos_table(N_th)
        cos_lo, cos_hi = cos_cache[N_th]
        p2_tbl = build_independent_kernel2_tables(lambda a: eval_P2_exact_jet(basis, a), N_div, S_sub)
        q2_tbl = build_independent_kernel2_tables(eval_Q2_exact_jet, N_div, S_sub)
        if label == "target1":
            t1_tables = (cos_lo, cos_hi, p2_tbl, q2_tbl)
        else:
            t2_tables = (cos_lo, cos_hi, p2_tbl, q2_tbl)

        p2_mid_fl = 0.5 * (p2_tbl[0].astype(np.float64) + p2_tbl[1].astype(np.float64)) / P_SCALE
        q2_mid_fl = 0.5 * (q2_tbl[0].astype(np.float64) + q2_tbl[1].astype(np.float64)) / P_SCALE

        ok_r, r_min_lb = verify_1d_pos_mvt_arb(lambda u: eval_phat_jet(basis, u), arb(0), delta, 1024)
        assert ok_r and r_min_lb > arb(0)
        cl_surp = (arb(2) / arb(3)) * r_min_lb * r_min_lb

        eps_tap = arb(1) / arb(10**12)
        l1_drop = arb(2) * eps_tap * p_max_hi
        l1_err = arb(2) * l1_drop / (arb(1) - l1_drop)
        J1_eps_err_naive = (p_max_hi * (arb(1) + arb(1) / (arb(1) - l1_drop)) + arb(2)) * l1_err
        P2_eps_err = l1_err * (arb(2) * p_max_hi / (arb(1) - l1_drop))
        M_BS_loss = p_max_hi * l1_drop / (arb(1) - l1_drop)
        assert min_Mp_lb > M_BS_loss

        def calc_D0_G0(b_int, c_int):
            ba = [arb(int(v)) / arb(B_SCALE) for v in b_int]
            ca = [arb(int(v)) / arb(B_SCALE) for v in c_int]
            g0 = arb(int(b_int[0]) + 2 * sum(int(b_int[k]) for k in range(1, K + 1))) / arb(B_SCALE)
            d0 = ba[0] * eval_P2_exact_jet(basis, arb(0))[0] + ca[0] * eval_Q2_exact_jet(arb(0))[0]
            for k in range(1, min(K + 1, N_div)):
                ak = arb(k) / arb(N_div)
                d0 += arb(2) * (ba[k] * eval_P2_exact_jet(basis, ak)[0] + ca[k] * eval_Q2_exact_jet(ak)[0])
            mb = abs(ba[0]) + arb(2) * sum(abs(ba[k]) for k in range(1, K + 1))
            mc = abs(ca[0]) + arb(2) * sum(abs(ca[k]) for k in range(1, K + 1))
            return d0, g0, mb, mc, ba, ca

        if label == "target1":
            b_int, c_int = c["b_int"], c["c_int"]
            chk_B, fail_B, maxB_12, wm_B = run_c_full_poly(lib, b_int, K, 1, N_th, cos_lo, cos_hi)
            chk_C, fail_C, maxC_12, wm_C = run_c_full_poly(lib, c_int, K, 0, N_th, cos_lo, cos_hi)
            assert chk_B == N_th and fail_B == 0 and maxB_12 <= Q_SCALE
            assert chk_C == N_th and fail_C == 0 and maxC_12 <= 0

            arb_maxB, _, _ = verify_trig_top100_pure_arb(b_int, K, 1, N_th, wm_B)
            arb_maxC, _, _ = verify_trig_top100_pure_arb(c_int, K, 0, N_th, wm_C)

            edges_D = np.linspace(0, N_alpha, 9, dtype=np.int64)
            res_D = [FourierAuditResult() for _ in range(8)]
            b_arr = np.ascontiguousarray(np.array(b_int, dtype=np.int64))
            c_arr = np.ascontiguousarray(np.array(c_int, dtype=np.int64))

            def work_D(ci):
                rc = lib.fourier_audit_Delta_2env_int128_chunk(
                    int(edges_D[ci]), int(edges_D[ci + 1]), N_div, S_sub, K, B_SCALE, P_SCALE,
                    ptr64(b_arr), ptr64(c_arr),
                    ptr64(p2_tbl[0]), ptr64(p2_tbl[1]), ptr64(p2_tbl[2]), ptr64(p2_tbl[3]), ptr64(p2_tbl[4]),
                    ptr64(q2_tbl[0]), ptr64(q2_tbl[1]), ptr64(q2_tbl[2]), ptr64(q2_tbl[3]), ptr64(q2_tbl[4]),
                    ctypes.byref(res_D[ci]))
                assert rc == 0

            with ThreadPoolExecutor(max_workers=8) as pool:
                list(pool.map(work_D, range(8)))
            chk_D = sum(r.n_checked for r in res_D)
            fail_D = sum(r.n_fail for r in res_D)
            worst_D = min(res_D, key=lambda r: r.extreme_val_1e12)
            assert chk_D == N_alpha and fail_D == 0 and worst_D.extreme_val_1e12 > 0

            D0, g0, mb, mc, b_arbs, c_arbs = calc_D0_G0(b_int, c_int)
            delta_mid_np = fast_numpy_midpoint_delta(p2_mid_fl, q2_mid_fl, b_int, c_int, K, S_sub, N_alpha)
            top100_D = list(np.argpartition(delta_mid_np, 100)[:100])
            if int(worst_D.worst_idx) not in top100_D:
                top100_D[-1] = int(worst_D.worst_idx)
            inv_M = arb(1) / arb(M_p2)
            min_D_mvt = None
            total_leaves_D = 0
            for m_idx in top100_D:
                m_idx = int(m_idx)
                ok, lb, nlv = mvt_1st_order_verify_scalar_box(
                    basis, b_arbs, c_arbs, K, N_div, arb(m_idx) * inv_M, arb(m_idx + 1) * inv_M)
                assert ok and lb > arb(0)
                total_leaves_D += nlv
                if min_D_mvt is None or lb < min_D_mvt:
                    min_D_mvt = lb

            rho = q_rat_to_arb(c["rho_rational"])
            lam = rho * rho * D0
            c1_val = arb(2) * rho * D0 - g0
            assert cl_surp >= c1_val
            bnd = (arb(2) - J1_cl - lam) / (arb(1) - c1_val)
            rat = Fraction(int(c["certified_rational_num"]), int(c["certified_rational_den"]))
            assert rat == Fraction(33693909, 50000000)
            rat_arb = arb(rat.numerator) / arb(rat.denominator)
            assert bnd >= rat_arb and rat > T12_T1 and rat > KNAUS_T1

            Delta_eps_err = mb * P2_eps_err
            assert arb(worst_D.extreme_val_1e12) / arb(P_SCALE) > Delta_eps_err
            D0_e = D0 + sym_interval(Delta_eps_err)
            c1_e = arb(2) * rho * D0_e - g0
            lam_e = rho * rho * D0_e
            r_min_e = r_min_lb - l1_err
            assert r_min_e > arb(0) and (arb(2) / arb(3)) * r_min_e * r_min_e >= c1_e
            bnd_e = (arb(2) - (J1_cl + J1_eps_err_naive) - lam_e) / (arb(1) - c1_e)
            assert bnd_e > rat_arb

            print(f"    [4.4-4.5 PASS T1] Top-100 pure-Arb B<={arb_maxB:.8f}<=1, C<={arb_maxC:.8f}<=0 | 100 tightest Delta 1st-order MVT PASS (min={float(min_D_mvt):.3e}>0, {total_leaves_D} leaves)", flush=True)
            print(f"    [4.6 PASS T1] Exact bound >= {rat.numerator}/{rat.denominator} = {float(rat)*100:.8f}% (Arb lo {float((bnd*arb(100)).lower()):.10f}%, Gevrey-2 naive lo {float((bnd_e*arb(100)).lower()):.10f}%) [{time.time()-t0:.1f}s]", flush=True)

            res["target1"] = {
                "J1_closed": float(J1_cl.mid()),
                "J1_vs_GL64_err": float(j1_err.upper()),
                "P2_jet_vs_GL64_max_err": float(max_p2_all.upper()),
                "c_full_Delta_min": worst_D.extreme_val_1e12 / P_SCALE,
                "orthogonal_1st_order_MVT_top100_Delta_min_lb": float(min_D_mvt),
                "D0": float(D0.mid()),
                "g0": float(g0.mid()),
                "lam": float(lam.mid()),
                "c1": float(c1_val.mid()),
                "cl_surp_lb": float(cl_surp.lower()),
                "certified_rational": f"{rat.numerator}/{rat.denominator}",
                "arb_lower_pct": float((bnd * arb(100)).lower()),
                "gevrey2_naive_lower_pct": float((bnd_e * arb(100)).lower()),
            }

        else:
            b11, b12, b22 = c["b11_int"], c["b12_int"], c["b22_int"]
            c11, c12, c22 = c["c11_int"], c["c12_int"], c["c22_int"]
            poly_specs = [("B11", b11, 1), ("B12", b12, 2), ("B22", b22, 4),
                          ("C11", c11, 0), ("C12", c12, 0), ("C22", c22, 0)]
            poly_audit = {}
            for pname, parr, lmult in poly_specs:
                chk_p, fail_p, maxp_12, wm_p = run_c_full_poly(lib, parr, K, lmult, N_th, cos_lo, cos_hi)
                assert chk_p == N_th and fail_p == 0 and maxp_12 <= lmult * Q_SCALE
                arb_maxp, arb_wmp, _ = verify_trig_top100_pure_arb(parr, K, lmult, N_th, wm_p)
                poly_audit[pname] = {"limit": lmult, "c_full_max": maxp_12 / Q_SCALE, "pure_arb_top100_max": arb_maxp, "worst_m": arb_wmp}

            edges_M = np.linspace(0, N_alpha, 9, dtype=np.int64)
            res_M = [Matrix2x2AuditResult() for _ in range(8)]
            arrs = [np.ascontiguousarray(np.array(x, dtype=np.int64)) for x in (b11, b12, b22, c11, c12, c22)]

            def work_M(ci):
                rc = lib.fourier_audit_Delta2x2_2env_int128_chunk(
                    int(edges_M[ci]), int(edges_M[ci + 1]), N_div, S_sub, K, B_SCALE, P_SCALE,
                    ptr64(arrs[0]), ptr64(arrs[1]), ptr64(arrs[2]),
                    ptr64(arrs[3]), ptr64(arrs[4]), ptr64(arrs[5]),
                    ptr64(p2_tbl[0]), ptr64(p2_tbl[1]), ptr64(p2_tbl[2]), ptr64(p2_tbl[3]), ptr64(p2_tbl[4]),
                    ptr64(q2_tbl[0]), ptr64(q2_tbl[1]), ptr64(q2_tbl[2]), ptr64(q2_tbl[3]), ptr64(q2_tbl[4]),
                    ctypes.byref(res_M[ci]))
                assert rc == 0

            with ThreadPoolExecutor(max_workers=8) as pool:
                list(pool.map(work_M, range(8)))
            chk_M = sum(r.n_checked for r in res_M)
            fail_M = sum(r.n_fail for r in res_M)
            worst_M = min(res_M, key=lambda r: r.min_lam_lo_1e12)
            assert chk_M == N_alpha and fail_M == 0 and worst_M.min_lam_lo_1e12 > 0

            D11_0, G11_0, MB11, _, b11_a, c11_a = calc_D0_G0(b11, c11)
            D12_0, _, MB12, _, b12_a, c12_a = calc_D0_G0(b12, c12)
            D22_0, G22_0, MB22, _, b22_a, c22_a = calc_D0_G0(b22, c22)
            d11_np = fast_numpy_midpoint_delta(p2_mid_fl, q2_mid_fl, b11, c11, K, S_sub, N_alpha)
            d12_np = fast_numpy_midpoint_delta(p2_mid_fl, q2_mid_fl, b12, c12, K, S_sub, N_alpha)
            d22_np = fast_numpy_midpoint_delta(p2_mid_fl, q2_mid_fl, b22, c22, K, S_sub, N_alpha)
            lam_np = 0.5 * (d11_np + d22_np - np.sqrt(np.maximum(0.0, (d11_np - d22_np) ** 2 + 4.0 * d12_np ** 2)))
            top100_M = list(np.argpartition(lam_np, 100)[:100])
            if int(worst_M.worst_idx) not in top100_M:
                top100_M[-1] = int(worst_M.worst_idx)
            inv_M = arb(1) / arb(M_p2)
            bs_a = (b11_a, b12_a, b22_a)
            cs_a = (c11_a, c12_a, c22_a)
            min_lam_weyl = None
            total_leaves_M = 0
            for m_idx in top100_M:
                m_idx = int(m_idx)
                ok, lb, nlv = weyl_mvt_1st_order_verify_2x2_box(
                    basis, bs_a, cs_a, K, N_div, arb(m_idx) * inv_M, arb(m_idx + 1) * inv_M)
                assert ok and lb > arb(0)
                total_leaves_M += nlv
                if min_lam_weyl is None or lb < min_lam_weyl:
                    min_lam_weyl = lb

            r1 = q_rat_to_arb(c["rho1_rational"])
            r2 = q_rat_to_arb(c["rho2_rational"])
            lam = r1 * r1 * D11_0 + arb(2) * r1 * r2 * D12_0 + r2 * r2 * D22_0
            c1_v = arb(2) * (r1 * D11_0 + r2 * D12_0) - G11_0
            c2_v = arb(2) * (r1 * D12_0 + r2 * D22_0) - G22_0
            beta = c2_v - c1_v
            assert beta >= arb(0) and tau >= arb(3) and cl_surp >= c2_v
            m3_unclipped = arb(2)
            m3_unified = (arb(2) * tau - arb(3)) * arb(3) - (tau * tau - arb(2))
            slope_off = arb(2) * tau - arb(3)
            doff_coeff = arb(2) * tau - (tau * tau) / arb(2) - arb(1)
            assert m3_unclipped >= m3_unified >= c1_v + arb(2) * beta and slope_off >= beta and doff_coeff >= c1_v

            bnd = (arb(3) - J1_cl - lam + beta) / (arb(2) - c1_v + beta)
            rat = Fraction(int(c["certified_rational_num"]), int(c["certified_rational_den"]))
            assert rat == Fraction(21001117, 25000000)
            rat_arb = arb(rat.numerator) / arb(rat.denominator)
            assert bnd >= rat_arb and rat > T12_T2 and rat > KNAUS_T2

            E_op_err = (MB11 * MB11 + arb(2) * MB12 * MB12 + MB22 * MB22).sqrt() * P2_eps_err
            assert arb(worst_M.min_lam_lo_1e12) / arb(P_SCALE) > E_op_err
            D11_e = D11_0 + sym_interval(MB11 * P2_eps_err)
            D12_e = D12_0 + sym_interval(MB12 * P2_eps_err)
            D22_e = D22_0 + sym_interval(MB22 * P2_eps_err)
            lam_e = r1 * r1 * D11_e + arb(2) * r1 * r2 * D12_e + r2 * r2 * D22_e
            c1_e = arb(2) * (r1 * D11_e + r2 * D12_e) - G11_0
            c2_e = arb(2) * (r1 * D12_e + r2 * D22_e) - G22_0
            beta_e = c2_e - c1_e
            r_min_e = r_min_lb - l1_err
            assert beta_e >= arb(0) and r_min_e > arb(0)
            assert (arb(2) / arb(3)) * r_min_e * r_min_e >= c2_e
            assert m3_unified >= c1_e + arb(2) * beta_e and slope_off >= beta_e and doff_coeff >= c1_e
            bnd_e = (arb(3) - (J1_cl + J1_eps_err_naive) - lam_e + beta_e) / (arb(2) - c1_e + beta_e)
            assert bnd_e > rat_arb

            print(f"    [4.4-4.5 PASS T2] Top-100 pure-Arb x6 B/C PASS | 100 tightest 2x2 orthogonal 1st-order Weyl-MVT PASS (min_lam={float(min_lam_weyl):.3e}>0, {total_leaves_M} leaves)", flush=True)
            print(f"    [4.6 PASS T2] Exact bound >= {rat.numerator}/{rat.denominator} = {float(rat)*100:.8f}% (Arb lo {float((bnd*arb(100)).lower()):.10f}%, Gevrey-2 naive lo {float((bnd_e*arb(100)).lower()):.10f}%) [{time.time()-t0:.1f}s]", flush=True)

            res["target2"] = {
                "J1_closed": float(J1_cl.mid()),
                "J1_vs_GL64_err": float(j1_err.upper()),
                "P2_jet_vs_GL64_max_err": float(max_p2_all.upper()),
                "poly_top100_pure_arb": poly_audit,
                "c_full_2x2_min_lam": worst_M.min_lam_lo_1e12 / P_SCALE,
                "orthogonal_weyl_mvt_1st_order_top100_min_lam_lb": float(min_lam_weyl),
                "D11_0": float(D11_0.mid()),
                "D12_0": float(D12_0.mid()),
                "D22_0": float(D22_0.mid()),
                "G11_0": float(G11_0.mid()),
                "G22_0": float(G22_0.mid()),
                "lam": float(lam.mid()),
                "c1": float(c1_v.mid()),
                "c2": float(c2_v.mid()),
                "beta": float(beta.mid()),
                "cl_surp_lb": float(cl_surp.lower()),
                "certified_rational": f"{rat.numerator}/{rat.denominator}",
                "arb_lower_pct": float((bnd * arb(100)).lower()),
                "gevrey2_naive_lower_pct": float((bnd_e * arb(100)).lower()),
            }

    # 4.7 10,000 Random Adversarial {1, 2} Ensembles + 50 Finite L=300 Mixed Sequences
    print("\n  --- 4.7: 10,000 Random Adversarial Ensembles + 50 Finite L=300 Mixed Sequences ---", flush=True)
    rng = np.random.default_rng(120261231)
    t1_r = res["target1"]
    t2_r = res["target2"]
    t1_cert_val = 33693909 / 50000000
    t2_cert_val = 21001117 / 25000000
    min_ens_slack_t1 = float("inf")
    min_ens_slack_t2 = float("inf")
    n_feas_t1 = 0
    n_feas_t2 = 0

    for idx in range(10000):
        if idx < 200:
            corner = idx % 8
            w = np.zeros(6)
            w[corner % 6] = 1.0
            if corner == 6:
                w = np.array([0.84, 0.16, 0.0, 0.0, 0.0, 0.0])
            elif corner == 7:
                w = np.array([0.674, 0.0, 0.0, 0.0, 0.326, 0.0])
        else:
            alpha_dir = rng.choice([0.05, 0.2, 1.0, 3.0])
            w = rng.dirichlet(np.full(6, alpha_dir))
        N1, N2, C1, C2, D3, D_off = w * 1000.0
        m3_avg = 3.0 + rng.exponential(1.5)
        M3 = m3_avg * D3
        T_off = D_off * (1.0 + rng.exponential(0.7))
        r_off = 0.5 * D_off * rng.uniform(0.0, 1.0)
        N_tot = N1 + 2.0 * N2 + C1 + 2.0 * C2 + M3 + T_off
        N_dist = N1 + N2 + C1 + C2 + D3 + D_off
        tr_lb_t2 = (
            (1.0 + t2_r["c1"]) * N1 + (4.0 + t2_r["c2"]) * N2 - t2_r["lam"] * N_tot
            + (1.0 + t2_r["cl_surp_lb"]) * C1 + (4.0 + t2_r["cl_surp_lb"]) * C2
            + ((3.0 * M3 - 2.0 * D3) + 1.91 * D3 + 3.6 * (M3 - 3.0 * D3))
            + (2.0 * 3.3 * T_off - r_off * (3.3 ** 2))
        )
        master_lb_t2 = (3.0 + t2_r["beta"] - t2_r["lam"]) * N_tot - (2.0 - t2_r["c1"] + t2_r["beta"]) * N_dist
        alg_slack2 = (tr_lb_t2 - master_lb_t2) / N_tot
        assert alg_slack2 >= -1e-12
        if alg_slack2 < min_ens_slack_t2:
            min_ens_slack_t2 = alg_slack2
        if tr_lb_t2 <= t2_r["J1_closed"] * N_tot:
            n_feas_t2 += 1
            assert (N_dist / N_tot) > t2_cert_val

        N_S_1, N_cl_1 = N1, C1
        T_H_1 = 2.0 * N2 + 2.0 * C2 + M3
        tr_lb_t1 = (
            (1.0 + t1_r["c1"]) * N_S_1 - t1_r["lam"] * N_tot
            + (1.0 + t1_r["cl_surp_lb"]) * N_cl_1
            + 2.0 * T_H_1
            + (4.0 * T_off - 4.0 * r_off)
        )
        master_lb_t1 = (2.0 - t1_r["lam"]) * N_tot - (1.0 - t1_r["c1"]) * (N_S_1 + N_cl_1)
        alg_slack1 = (tr_lb_t1 - master_lb_t1) / N_tot
        assert alg_slack1 >= -1e-12
        if alg_slack1 < min_ens_slack_t1:
            min_ens_slack_t1 = alg_slack1
        if tr_lb_t1 <= t1_r["J1_closed"] * N_tot:
            n_feas_t1 += 1
            assert ((N_S_1 + N_cl_1) / N_tot) > t1_cert_val

    def eval_phat_np(basis_list, u_arr):
        out = np.zeros_like(u_arr, dtype=np.float64)
        for a, w in basis_list:
            af = float(a.mid())
            wf = float(w.mid()) / (2.0 * math.pi)
            out += 0.5 * af * (np.sinc(u_arr - wf) + np.sinc(u_arr + wf))
        return out

    L = 300
    b1_basis = parse_kernel_basis(cert_data["target1_simple_online"]["harmonics_rational"])
    b2_basis = parse_kernel_basis(cert_data["target2_distinct_zeros"]["harmonics_rational"])
    d_min = 0.76
    seqs_50 = []
    for s in (0.76, 0.82, 0.90, 1.00, 1.15, 1.30, 1.484, 1.65, 1.98, 2.50):
        z = np.arange(L, dtype=np.float64) * s
        seqs_50.append((z, np.ones(L), f"uniform_{s}"))
    for s in (0.76, 1.00, 1.25, 1.484, 2.00):
        z = np.arange(L, dtype=np.float64) * s
        seqs_50.append((z, np.full(L, 2.0), f"pure2_{s}"))
        seqs_50.append((z, np.where(np.arange(L) % 2 == 0, 1.0, 2.0), f"alt12_{s}"))
    for i in range(10):
        gaps = np.where(np.arange(L - 1) % 2 == 0, d_min, d_min + 0.15 * (i + 1))
        z = np.concatenate([[0.0], np.cumsum(gaps)])
        m = rng.choice([1.0, 2.0], size=L, p=[0.7, 0.3])
        seqs_50.append((z, m, f"bimodal_{i}"))
    for i in range(10):
        gaps = d_min + rng.exponential(scale=0.05 + 0.12 * i, size=L - 1)
        z = np.concatenate([[0.0], np.cumsum(gaps)])
        p2_prob = 0.1 * i
        m = rng.choice([1.0, 2.0], size=L, p=[1.0 - p2_prob, p2_prob])
        seqs_50.append((z, m, f"exp_{i}"))
    for i in range(10):
        gaps = d_min + rng.rayleigh(scale=0.15 + 0.1 * i, size=L - 1)
        z = np.concatenate([[0.0], np.cumsum(gaps)])
        m = rng.choice([1.0, 2.0], size=L, p=[0.84, 0.16])
        seqs_50.append((z, m, f"rayleigh_{i}"))

    min_seq_slack_t1 = float("inf")
    min_seq_slack_t2 = float("inf")
    for z, m, _ in seqs_50:
        N_len = float(z[-1] - z[0])
        diff = np.abs(z[:, None] - z[None, :])
        ph2_1 = eval_phat_np(b1_basis, diff) ** 2
        np.fill_diagonal(ph2_1, 0.0)
        sl1 = (float(np.sum(ph2_1)) + t1_r["lam"] * N_len - t1_r["c1"] * L) / L
        min_seq_slack_t1 = min(min_seq_slack_t1, sl1)
        ph2_2 = eval_phat_np(b2_basis, diff) ** 2
        np.fill_diagonal(ph2_2, 0.0)
        psum2 = float(np.sum((m[:, None] * m[None, :]) * ph2_2))
        sl2 = (psum2 + t2_r["lam"] * N_len - t2_r["c1"] * float(np.sum(m == 1.0)) - t2_r["c2"] * float(np.sum(m == 2.0))) / L
        min_seq_slack_t2 = min(min_seq_slack_t2, sl2)

    assert min_seq_slack_t1 > 0.0 and min_seq_slack_t2 > 0.0
    print(f"    [4.7 PASS] 10,000 ensembles PASS ({n_feas_t1} T1 / {n_feas_t2} T2 feasible) | 50/50 L=300 seqs PASS (T1={min_seq_slack_t1:+.6f}, T2={min_seq_slack_t2:+.6f})", flush=True)

    res["adversarial_ensembles_and_sequences"] = {
        "n_random_ensembles": 10000,
        "t1_n_montgomery_feasible": n_feas_t1,
        "t2_n_montgomery_feasible": n_feas_t2,
        "n_finite_L300_sequences": 50,
        "t1_min_seq_slack_per_zero": float(min_seq_slack_t1),
        "t2_min_seq_slack_per_zero": float(min_seq_slack_t2),
    }
    return res, t1_tables, t2_tables


# ==============================================================================
# PART 5: CHECKPOINT 5 — CLEAN-ROOM PORTABILITY & HYGIENE CHECK
# ==============================================================================

def run_checkpoint_5():
    print("\n=== CHECKPOINT 5: CLEAN-ROOM PORTABILITY & HYGIENE CHECK ===", flush=True)
    scan_rel = [
        os.path.join("src", "fourier_audit_t12b.c"),
        os.path.join("certificates", "track12b_certificate.json"),
        os.path.join("scripts", "verify_certificate_t12b.py"),
        os.path.join("scripts", "validate_two_envelope_admissibility.py"),
        os.path.join("paper", "PREPRINT_UNCONDITIONAL_SINGLE_ZETA_TWO_ENVELOPE_v2.md"),
    ]
    forbidden = [
        ("hardcoded_windows_users_path", r"C:\\" + r"Users\\"),
        ("hardcoded_host_isa_flag", r"-march=" + r"native"),
        ("raw_arb_str_slice_bracket_bug", r'"\[[0-9]+\.[0-9]+'),
    ]
    hits = []
    for rel in scan_rel:
        fpath = os.path.join(REPO_ROOT, rel)
        if not os.path.isfile(fpath):
            continue
        with open(fpath, "r", encoding="utf-8") as f:
            for idx, line in enumerate(f, start=1):
                for tag, pat in forbidden:
                    if re.search(pat, line):
                        hits.append({"file": rel, "line": idx, "category": tag})
    assert len(hits) == 0, f"Portability/hygiene violations found: {hits}"
    print("  [PASS] 0 hardcoded local paths, 0 host-specific ISA flags, 0 stray bracket slices across release files", flush=True)
    return {"status": "PASS", "violations": 0}


# ==============================================================================
# COMPILER & MAIN DRIVER
# ==============================================================================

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
    home = os.path.expanduser("~")
    elan_tc = os.path.join(home, ".elan", "toolchains")
    if os.path.isdir(elan_tc):
        for entry in sorted(os.listdir(elan_tc), reverse=True):
            cand = os.path.join(elan_tc, entry, "bin", "clang.exe" if sys.platform == "win32" else "clang")
            if os.path.isfile(cand):
                return cand
    return None


def _compile_temp_lib(src_path, lib_path):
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


def main():
    parser = argparse.ArgumentParser(description="Single-Zeta v2.0.0 Zero-Shared-Code Hostile Referee Audit")
    parser.add_argument("--cert", default=None, help="Path to track12b_certificate.json")
    parser.add_argument("--src", default=None, help="Path to fourier_audit_t12b.c")
    parser.add_argument("--output", default=None, help="Optional JSON output path (disabled by default)")
    args = parser.parse_args()

    t_start = time.time()
    print("========================================================================", flush=True)
    print("SINGLE-ZETA v2.0.0: HOSTILE ZERO-SHARED-CODE REFEREE AUDIT (TRACK 12B-R)", flush=True)
    print("========================================================================", flush=True)

    cert_path = os.path.abspath(args.cert) if args.cert else os.path.join(REPO_ROOT, "certificates", "track12b_certificate.json")
    c_path = os.path.abspath(args.src) if args.src else os.path.join(REPO_ROOT, "src", "fourier_audit_t12b.c")
    val_path = os.path.join(REPO_ROOT, "scripts", "validate_two_envelope_admissibility.py")
    paper_path = os.path.join(REPO_ROOT, "paper", "PREPRINT_UNCONDITIONAL_SINGLE_ZETA_TWO_ENVELOPE_v2.md")

    with open(cert_path, "r", encoding="utf-8") as f:
        cert_data = json.load(f)
    with open(c_path, "r", encoding="utf-8") as f:
        c_text = f.read()
    with open(c_path, "rb") as f:
        c_sha = hashlib.sha256(f.read()).hexdigest()
    assert c_sha == cert_data["compiled_engine"]["src_sha256"], "C source SHA-256 mismatch!"

    val_text = open(val_path, "r", encoding="utf-8").read() if os.path.isfile(val_path) else ""
    paper_text = open(paper_path, "r", encoding="utf-8").read() if os.path.isfile(paper_path) else ""

    tmp_ctx = tempfile.TemporaryDirectory(prefix="hostile_audit_v2_")
    lib = None
    try:
        lib_path = os.path.join(tmp_ctx.name, _default_lib_name())
        cc_used = _compile_temp_lib(c_path, lib_path)
        print(f"  Compiled portable C11 engine to temp dir with -Wall -Wextra -Werror ({os.path.basename(cc_used)})", flush=True)
        lib = load_lib(lib_path)

        cp1 = run_checkpoint_1(paper_text, val_text, c_text)
        cp2 = run_checkpoint_2(cert_data)
        cp4, t1_tables, t2_tables = run_checkpoint_4(cert_data, lib)
        cp3 = run_checkpoint_3(cert_data, lib, c_text, t1_tables, t2_tables)
        cp5 = run_checkpoint_5()

        runtime_s = round(time.time() - t_start, 2)
        out = {
            "audit_track": "Track 12B-R v2.0.0 (Clean-Room Hostile Two-Envelope Audit)",
            "verdict": "PASS",
            "runtime_s": runtime_s,
            "c_source_sha256": c_sha,
            "checkpoint_1_q_fourier_and_sign": cp1,
            "checkpoint_2_theorem24_and_terminal_tail": cp2,
            "checkpoint_3_c11_int128_and_9_hardened_traps": cp3,
            "checkpoint_4_independent_pure_arb_and_ensembles": cp4,
            "checkpoint_5_portability_and_hygiene": cp5,
        }
        if args.output:
            with open(args.output, "w", encoding="utf-8", newline="\n") as f:
                json.dump(out, f, indent=2)
                f.write("\n")
            print(f"  Wrote optional audit ledger to {args.output}", flush=True)

        print("\n========================================================================", flush=True)
        print(f"SINGLE-ZETA v2.0.0 HOSTILE AUDIT FINAL VERDICT: PASS ({runtime_s}s)", flush=True)
        print("========================================================================", flush=True)
    finally:
        unload_lib(lib)
        tmp_ctx.cleanup()


if __name__ == "__main__":
    main()
