/*
 * Track 12B v2.0.0: Zero-Float __int128 Continuous Two-Envelope All-R Fourier Verifier
 * (fourier_audit_t12b.c)
 *
 * Freestanding C11 using ONLY <stdint.h>, <stddef.h>, <stdbool.h> for
 * zero-dependency, zero-warning portable compilation across Windows, Linux, and macOS:
 *   cc -O3 -Wall -Wextra -Werror -fPIC -shared fourier_audit_t12b.c -o libfourier_audit_t12b.so
 *
 * Exports three exact __int128 continuous interval verification kernels:
 *   1. fourier_audit_B_int128_chunk:
 *        Certifies P(theta) <= limit_mult across all subintervals I_m covering [0, pi].
 *        Allows limit_mult >= 0 (limit_mult = 1, 2, 4 for B_11, B_12, B_22;
 *        limit_mult = 0 for C_11, C_12, C_22 and scalar C).
 *   2. fourier_audit_Delta_2env_int128_chunk:
 *        Certifies scalar Two-Envelope Delta(alpha) = Delta^(p)(alpha) + Delta^(q)(alpha) >= 0
 *        across all subintervals I_m covering [0, A_max - omega] (Target 1).
 *   3. fourier_audit_Delta2x2_2env_int128_chunk:
 *        Certifies 2x2 symmetric Two-Envelope matrix D(alpha) = D^(p)(alpha) + D^(q)(alpha) > 0
 *        across all subintervals I_m covering [0, A_max - omega] via wrapping-free
 *        2-endpoint affine Taylor expansion + Gershgorin 2nd-order remainder E_2 +
 *        Sylvester's criterion (m11 > 0, m22 > 0, det > 0) (Target 2).
 *
 * Both P_2 = p * p and Q_2 = q * q_tilde (autocorrelation of q(t) = sin(pi t), q_tilde(t) = q(-t))
 * are real, even, supported on [-1, 1], continuous on [0, 1], and C^infinity on (0, 1), with
 * integer S_sub aligning every box endpoint strictly with all cusps/corners at k*omega and
 * k*omega +- 1.
 */

#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>

#ifdef _WIN32
#define EXPORT_API __declspec(dllexport)
#else
#define EXPORT_API __attribute__((visibility("default")))
#endif

typedef struct {
    int64_t extreme_val_1e12;
    int64_t worst_idx;
    int64_t n_checked;
    int64_t n_fail;
} FourierAuditResult;

typedef struct {
    int64_t min_lam_lo_1e12;
    int64_t min_d11_lo_1e12;
    int64_t min_d22_lo_1e12;
    int64_t worst_idx;
    int64_t n_checked;
    int64_t n_fail;
} Matrix2x2AuditResult;

static inline __int128 abs128(__int128 x) {
    return (x < 0) ? -x : x;
}

static inline __int128 floor_div_pos128(__int128 x, __int128 d) {
    if (x >= 0) {
        return x / d;
    } else {
        return -((-x + d - 1) / d);
    }
}

static inline __int128 ceil_div_pos128(__int128 x, __int128 d) {
    if (x >= 0) {
        return (x + d - 1) / d;
    } else {
        return x / d;
    }
}

static inline void quad_cos_bounds(
    int64_t q,
    int64_t N_th,
    const int64_t *cos_lo,
    const int64_t *cos_hi,
    int64_t *out_lo,
    int64_t *out_hi
) {
    if (q <= N_th) {
        *out_lo = cos_lo[q];
        *out_hi = cos_hi[q];
    } else if (q <= 2 * N_th) {
        int64_t idx = 2 * N_th - q;
        *out_lo = -cos_hi[idx];
        *out_hi = -cos_lo[idx];
    } else if (q <= 3 * N_th) {
        int64_t idx = q - 2 * N_th;
        *out_lo = -cos_hi[idx];
        *out_hi = -cos_lo[idx];
    } else {
        int64_t idx = 4 * N_th - q;
        *out_lo = cos_lo[idx];
        *out_hi = cos_hi[idx];
    }
}

/*
 * KERNEL 1: ZERO-FLOAT __int128 VERIFIER FOR P(theta) <= limit_mult ON [0, pi].
 *   P(theta) = c_0 + 2 * sum_{k=1}^K c_k cos(k * theta),  c_k = coef_int[k] / B_SCALE.
 *   Supports limit_mult = 0 (for C <= 0) as well as limit_mult = 1, 2, 4 (for B <= 1, 2, 4).
 */
EXPORT_API
int fourier_audit_B_int128_chunk(
    int64_t m_begin,
    int64_t m_end,
    int64_t N_th,
    int32_t K,
    int64_t limit_mult,
    int64_t B_SCALE,
    int64_t Q_SCALE,
    int64_t R_SCALE,
    int64_t r_hi_int,
    int64_t rem2_hi_int,
    const int64_t *b_int,
    const int64_t *cos_lo,
    const int64_t *cos_hi,
    FourierAuditResult *res_out
) {
    if (m_begin < 0 || N_th <= 0 || K < 0 || limit_mult < 0 ||
        B_SCALE <= 0 || Q_SCALE <= 0 || R_SCALE <= 0 ||
        r_hi_int < 0 || rem2_hi_int < 0 ||
        b_int == NULL || cos_lo == NULL || cos_hi == NULL || res_out == NULL) {
        return -1;
    }
    if (m_begin >= m_end) {
        res_out->extreme_val_1e12 = 0;
        res_out->worst_idx = -1;
        res_out->n_checked = 0;
        res_out->n_fail = 0;
        return 0;
    }

    const int64_t period = 4 * N_th;
    const __int128 limit_128 = (__int128)limit_mult * (__int128)B_SCALE * (__int128)Q_SCALE;
    const __int128 b0_term = (__int128)b_int[0] * (__int128)Q_SCALE;
    const __int128 rem2_128 = (__int128)rem2_hi_int;
    const __int128 r_hi_128 = (__int128)r_hi_int;
    const __int128 r_sc_128 = (__int128)R_SCALE;

    __int128 max_B_hi = -(((__int128)1) << 120);
    int64_t worst_m = -1;
    int64_t n_checked = 0;
    int64_t n_fail = 0;

    for (int64_t m = m_begin; m < m_end; ++m) {
        int64_t step = (2 * m + 1) % period;
        int64_t q = 0;
        __int128 B_hi = b0_term;
        __int128 Bp_lo = 0;
        __int128 Bp_hi = 0;

        for (int32_t k = 1; k <= K; ++k) {
            q += step;
            if (q >= period) q -= period;

            int64_t bk = b_int[k];
            if (bk == 0) continue;

            int64_t c_lo, c_hi, s_lo, s_hi;
            quad_cos_bounds(q, N_th, cos_lo, cos_hi, &c_lo, &c_hi);
            int64_t qs = q + 3 * N_th;
            if (qs >= period) qs -= period;
            quad_cos_bounds(qs, N_th, cos_lo, cos_hi, &s_lo, &s_hi);

            __int128 tb = ((__int128)2) * (__int128)bk;
            if (tb >= 0) {
                B_hi += tb * (__int128)c_hi;
            } else {
                B_hi += tb * (__int128)c_lo;
            }

            __int128 coef_p = -((__int128)k) * tb;
            if (coef_p >= 0) {
                Bp_lo += coef_p * (__int128)s_lo;
                Bp_hi += coef_p * (__int128)s_hi;
            } else {
                Bp_lo += coef_p * (__int128)s_hi;
                Bp_hi += coef_p * (__int128)s_lo;
            }
        }

        __int128 abs_lo = abs128(Bp_lo);
        __int128 abs_hi = abs128(Bp_hi);
        __int128 abs_Bp = (abs_lo > abs_hi) ? abs_lo : abs_hi;

        __int128 term1_hi = (abs_Bp * r_hi_128 + r_sc_128 - 1) / r_sc_128;
        __int128 box_hi = B_hi + term1_hi + rem2_128;

        n_checked++;
        if (box_hi > limit_128) {
            n_fail++;
        }
        if (box_hi > max_B_hi) {
            max_B_hi = box_hi;
            worst_m = m;
        }
    }

    __int128 out_scaled = ceil_div_pos128(max_B_hi, (__int128)B_SCALE);
    if (out_scaled < -(((__int128)1) << 62) || out_scaled > (((__int128)1) << 62)) {
        return -3;
    }
    res_out->extreme_val_1e12 = (int64_t)out_scaled;
    res_out->worst_idx = worst_m;
    res_out->n_checked = n_checked;
    res_out->n_fail = n_fail;
    return 0;
}

/* Helper: compute raw __int128 midpoint [D_lo, D_hi], derivative [Dp_lo, Dp_hi], and |D''|_hi on I_m */
static inline void eval_delta_jet_int128(
    int64_t m,
    int32_t S_sub,
    int32_t K,
    int64_t M_p2,
    const int64_t *b_int,
    const int64_t *p2_lo,
    const int64_t *p2_hi,
    const int64_t *p2p_lo,
    const int64_t *p2p_hi,
    const int64_t *p2pp_hi,
    __int128 *out_D_lo,
    __int128 *out_D_hi,
    __int128 *out_Dp_lo,
    __int128 *out_Dp_hi,
    __int128 *out_Dpp_hi
) {
    __int128 D_lo = 0;
    __int128 D_hi = 0;
    __int128 Dp_lo = 0;
    __int128 Dp_hi = 0;
    __int128 Dpp_hi = 0;

    if (m < M_p2) {
        __int128 b0_128 = (__int128)b_int[0];
        __int128 ab0 = abs128(b0_128);
        if (b0_128 >= 0) {
            D_lo  += b0_128 * (__int128)p2_lo[m];
            D_hi  += b0_128 * (__int128)p2_hi[m];
            Dp_lo += b0_128 * (__int128)p2p_lo[m];
            Dp_hi += b0_128 * (__int128)p2p_hi[m];
        } else {
            D_lo  += b0_128 * (__int128)p2_hi[m];
            D_hi  += b0_128 * (__int128)p2_lo[m];
            Dp_lo += b0_128 * (__int128)p2p_hi[m];
            Dp_hi += b0_128 * (__int128)p2p_lo[m];
        }
        Dpp_hi += ab0 * (__int128)p2pp_hi[m];
    }

    int32_t k_lo = 1;
    if (m >= M_p2) {
        int64_t k_min = (m - M_p2) / S_sub + 1;
        if (k_min > k_lo) k_lo = (int32_t)k_min;
    }
    int64_t k_max64 = (m + M_p2) / S_sub;
    int32_t k_hi = (k_max64 < K) ? (int32_t)k_max64 : K;

    for (int32_t k = k_lo; k <= k_hi; ++k) {
        int64_t bk = b_int[k];
        if (bk == 0) continue;
        __int128 bk_128 = (__int128)bk;
        __int128 abk = abs128(bk_128);
        int64_t sh = (int64_t)k * (int64_t)S_sub;

        /* 1) Kernel(alpha - k*omega) */
        if (m >= sh) {
            int64_t d = m - sh;
            if (d < M_p2) {
                if (bk_128 >= 0) {
                    D_lo  += bk_128 * (__int128)p2_lo[d];
                    D_hi  += bk_128 * (__int128)p2_hi[d];
                    Dp_lo += bk_128 * (__int128)p2p_lo[d];
                    Dp_hi += bk_128 * (__int128)p2p_hi[d];
                } else {
                    D_lo  += bk_128 * (__int128)p2_hi[d];
                    D_hi  += bk_128 * (__int128)p2_lo[d];
                    Dp_lo += bk_128 * (__int128)p2p_hi[d];
                    Dp_hi += bk_128 * (__int128)p2p_lo[d];
                }
                Dpp_hi += abk * (__int128)p2pp_hi[d];
            }
        } else {
            int64_t d = sh - m - 1;
            if (d < M_p2) {
                if (bk_128 >= 0) {
                    D_lo  += bk_128 * (__int128)p2_lo[d];
                    D_hi  += bk_128 * (__int128)p2_hi[d];
                    Dp_lo -= bk_128 * (__int128)p2p_hi[d];
                    Dp_hi -= bk_128 * (__int128)p2p_lo[d];
                } else {
                    D_lo  += bk_128 * (__int128)p2_hi[d];
                    D_hi  += bk_128 * (__int128)p2_lo[d];
                    Dp_lo -= bk_128 * (__int128)p2p_lo[d];
                    Dp_hi -= bk_128 * (__int128)p2p_hi[d];
                }
                Dpp_hi += abk * (__int128)p2pp_hi[d];
            }
        }

        /* 2) Kernel(alpha + k*omega) */
        int64_t d2 = m + sh;
        if (d2 < M_p2) {
            if (bk_128 >= 0) {
                D_lo  += bk_128 * (__int128)p2_lo[d2];
                D_hi  += bk_128 * (__int128)p2_hi[d2];
                Dp_lo += bk_128 * (__int128)p2p_lo[d2];
                Dp_hi += bk_128 * (__int128)p2p_hi[d2];
            } else {
                D_lo  += bk_128 * (__int128)p2_hi[d2];
                D_hi  += bk_128 * (__int128)p2_lo[d2];
                Dp_lo += bk_128 * (__int128)p2p_hi[d2];
                Dp_hi += bk_128 * (__int128)p2p_lo[d2];
            }
            Dpp_hi += abk * (__int128)p2pp_hi[d2];
        }
    }

    *out_D_lo = D_lo;
    *out_D_hi = D_hi;
    *out_Dp_lo = Dp_lo;
    *out_Dp_hi = Dp_hi;
    *out_Dpp_hi = Dpp_hi;
}

/* Helper: combine P_2 jet (from b_int) and Q_2 jet (from c_int) into exact __int128 jet */
static inline void eval_delta_2env_jet_int128(
    int64_t m,
    int32_t S_sub,
    int32_t K,
    int64_t M_p2,
    const int64_t *b_int,
    const int64_t *c_int,
    const int64_t *p2_lo,
    const int64_t *p2_hi,
    const int64_t *p2p_lo,
    const int64_t *p2p_hi,
    const int64_t *p2pp_hi,
    const int64_t *q2_lo,
    const int64_t *q2_hi,
    const int64_t *q2p_lo,
    const int64_t *q2p_hi,
    const int64_t *q2pp_hi,
    __int128 *out_D_lo,
    __int128 *out_D_hi,
    __int128 *out_Dp_lo,
    __int128 *out_Dp_hi,
    __int128 *out_Dpp_hi
) {
    __int128 Dp_v_lo, Dp_v_hi, Dpp_v_lo, Dpp_v_hi, Dppp_v_hi;
    __int128 Dq_v_lo, Dq_v_hi, Dqp_v_lo, Dqp_v_hi, Dqpp_v_hi;
    eval_delta_jet_int128(m, S_sub, K, M_p2, b_int, p2_lo, p2_hi, p2p_lo, p2p_hi, p2pp_hi,
                          &Dp_v_lo, &Dp_v_hi, &Dpp_v_lo, &Dpp_v_hi, &Dppp_v_hi);
    eval_delta_jet_int128(m, S_sub, K, M_p2, c_int, q2_lo, q2_hi, q2p_lo, q2p_hi, q2pp_hi,
                          &Dq_v_lo, &Dq_v_hi, &Dqp_v_lo, &Dqp_v_hi, &Dqpp_v_hi);
    *out_D_lo = Dp_v_lo + Dq_v_lo;
    *out_D_hi = Dp_v_hi + Dq_v_hi;
    *out_Dp_lo = Dpp_v_lo + Dqp_v_lo;
    *out_Dp_hi = Dpp_v_hi + Dqp_v_hi;
    *out_Dpp_hi = Dppp_v_hi + Dqpp_v_hi;
}

/*
 * KERNEL 2: ZERO-FLOAT __int128 VERIFIER FOR SCALAR TWO-ENVELOPE Delta(alpha) >= 0
 *           ON [0, A_max - omega].
 */
EXPORT_API
int fourier_audit_Delta_2env_int128_chunk(
    int64_t m_begin,
    int64_t m_end,
    int32_t N_div,
    int32_t S_sub,
    int32_t K,
    int64_t B_SCALE,
    int64_t P_SCALE,
    const int64_t *b_int,
    const int64_t *c_int,
    const int64_t *p2_lo,
    const int64_t *p2_hi,
    const int64_t *p2p_lo,
    const int64_t *p2p_hi,
    const int64_t *p2pp_hi,
    const int64_t *q2_lo,
    const int64_t *q2_hi,
    const int64_t *q2p_lo,
    const int64_t *q2p_hi,
    const int64_t *q2pp_hi,
    FourierAuditResult *res_out
) {
    if (m_begin < 0 || N_div <= 0 || S_sub <= 0 || K < 1 || B_SCALE <= 0 || P_SCALE <= 0 ||
        b_int == NULL || c_int == NULL ||
        p2_lo == NULL || p2_hi == NULL || p2p_lo == NULL || p2p_hi == NULL || p2pp_hi == NULL ||
        q2_lo == NULL || q2_hi == NULL || q2p_lo == NULL || q2p_hi == NULL || q2pp_hi == NULL ||
        res_out == NULL) {
        return -1;
    }
    if (m_begin >= m_end) {
        res_out->extreme_val_1e12 = 0;
        res_out->worst_idx = -1;
        res_out->n_checked = 0;
        res_out->n_fail = 0;
        return 0;
    }

    const int64_t M_p2 = (int64_t)N_div * (int64_t)S_sub;
    const __int128 div1 = (__int128)(2 * M_p2);
    const __int128 div2 = (__int128)8 * (__int128)M_p2 * (__int128)M_p2;

    __int128 min_D_lo = (((__int128)1) << 120);
    int64_t worst_m = -1;
    int64_t n_checked = 0;
    int64_t n_fail = 0;

    for (int64_t m = m_begin; m < m_end; ++m) {
        __int128 D_lo, D_hi, Dp_lo, Dp_hi, Dpp_hi;
        eval_delta_2env_jet_int128(
            m, S_sub, K, M_p2, b_int, c_int,
            p2_lo, p2_hi, p2p_lo, p2p_hi, p2pp_hi,
            q2_lo, q2_hi, q2p_lo, q2p_hi, q2pp_hi,
            &D_lo, &D_hi, &Dp_lo, &Dp_hi, &Dpp_hi
        );
        __int128 abs_lo = abs128(Dp_lo);
        __int128 abs_hi = abs128(Dp_hi);
        __int128 abs_Dp = (abs_lo > abs_hi) ? abs_lo : abs_hi;

        __int128 term1_hi = (abs_Dp + div1 - 1) / div1;
        __int128 term2_hi = (Dpp_hi + div2 - 1) / div2;
        __int128 box_lo = D_lo - term1_hi - term2_hi;

        n_checked++;
        if (box_lo < 0) {
            n_fail++;
        }
        if (box_lo < min_D_lo) {
            min_D_lo = box_lo;
            worst_m = m;
        }
    }

    __int128 out_scaled = floor_div_pos128(min_D_lo, (__int128)B_SCALE);
    if (out_scaled < -(((__int128)1) << 62) || out_scaled > (((__int128)1) << 62)) {
        return -3;
    }
    res_out->extreme_val_1e12 = (int64_t)out_scaled;
    res_out->worst_idx = worst_m;
    res_out->n_checked = n_checked;
    res_out->n_fail = n_fail;
    return 0;
}

/*
 * KERNEL 3: ZERO-FLOAT __int128 VERIFIER FOR 2x2 SYMMETRIC TWO-ENVELOPE MATRIX
 *           D(alpha) = D^(p)(alpha) + D^(q)(alpha) > 0 ON [0, A_max - omega].
 *   Uses wrapping-free 2-endpoint affine Taylor expansion + Gershgorin 2nd-order
 *   remainder E_2 + concavity of lambda_min + Sylvester's criterion.
 */
EXPORT_API
int fourier_audit_Delta2x2_2env_int128_chunk(
    int64_t m_begin,
    int64_t m_end,
    int32_t N_div,
    int32_t S_sub,
    int32_t K,
    int64_t B_SCALE,
    int64_t P_SCALE,
    const int64_t *b11_int,
    const int64_t *b12_int,
    const int64_t *b22_int,
    const int64_t *c11_int,
    const int64_t *c12_int,
    const int64_t *c22_int,
    const int64_t *p2_lo,
    const int64_t *p2_hi,
    const int64_t *p2p_lo,
    const int64_t *p2p_hi,
    const int64_t *p2pp_hi,
    const int64_t *q2_lo,
    const int64_t *q2_hi,
    const int64_t *q2p_lo,
    const int64_t *q2p_hi,
    const int64_t *q2pp_hi,
    Matrix2x2AuditResult *res_out
) {
    if (m_begin < 0 || N_div <= 0 || S_sub <= 0 || K < 1 || B_SCALE <= 0 || P_SCALE <= 0 ||
        b11_int == NULL || b12_int == NULL || b22_int == NULL ||
        c11_int == NULL || c12_int == NULL || c22_int == NULL ||
        p2_lo == NULL || p2_hi == NULL || p2p_lo == NULL || p2p_hi == NULL || p2pp_hi == NULL ||
        q2_lo == NULL || q2_hi == NULL || q2p_lo == NULL || q2p_hi == NULL || q2pp_hi == NULL ||
        res_out == NULL) {
        return -1;
    }
    if (m_begin >= m_end) {
        res_out->min_lam_lo_1e12 = 0;
        res_out->min_d11_lo_1e12 = 0;
        res_out->min_d22_lo_1e12 = 0;
        res_out->worst_idx = -1;
        res_out->n_checked = 0;
        res_out->n_fail = 0;
        return 0;
    }

    const int64_t M_p2 = (int64_t)N_div * (int64_t)S_sub;
    const __int128 div1 = (__int128)(2 * M_p2);
    const __int128 div2 = (__int128)8 * (__int128)M_p2 * (__int128)M_p2;
    const __int128 bs = (__int128)B_SCALE;
    const __int128 safe_lim = (__int128)1000000000000000LL; /* 1e15 => product <= 1e30 << 1.7e38 */

    __int128 min_lam_lo = (((__int128)1) << 120);
    __int128 min_d11_lo = (((__int128)1) << 120);
    __int128 min_d22_lo = (((__int128)1) << 120);
    int64_t worst_m = -1;
    int64_t n_checked = 0;
    int64_t n_fail = 0;

    for (int64_t m = m_begin; m < m_end; ++m) {
        __int128 D11_lo, D11_hi, Dp11_lo, Dp11_hi, Dpp11_hi;
        __int128 D12_lo, D12_hi, Dp12_lo, Dp12_hi, Dpp12_hi;
        __int128 D22_lo, D22_hi, Dp22_lo, Dp22_hi, Dpp22_hi;

        eval_delta_2env_jet_int128(
            m, S_sub, K, M_p2, b11_int, c11_int,
            p2_lo, p2_hi, p2p_lo, p2p_hi, p2pp_hi,
            q2_lo, q2_hi, q2p_lo, q2p_hi, q2pp_hi,
            &D11_lo, &D11_hi, &Dp11_lo, &Dp11_hi, &Dpp11_hi
        );
        eval_delta_2env_jet_int128(
            m, S_sub, K, M_p2, b12_int, c12_int,
            p2_lo, p2_hi, p2p_lo, p2p_hi, p2pp_hi,
            q2_lo, q2_hi, q2p_lo, q2p_hi, q2pp_hi,
            &D12_lo, &D12_hi, &Dp12_lo, &Dp12_hi, &Dpp12_hi
        );
        eval_delta_2env_jet_int128(
            m, S_sub, K, M_p2, b22_int, c22_int,
            p2_lo, p2_hi, p2p_lo, p2p_hi, p2pp_hi,
            q2_lo, q2_hi, q2p_lo, q2p_hi, q2pp_hi,
            &D22_lo, &D22_hi, &Dp22_lo, &Dp22_hi, &Dpp22_hi
        );

        __int128 e11 = ceil_div_pos128(Dpp11_hi, div2 * bs);
        __int128 e12 = ceil_div_pos128(Dpp12_hi, div2 * bs);
        __int128 e22 = ceil_div_pos128(Dpp22_hi, div2 * bs);
        __int128 g1 = e11 + e12;
        __int128 g2 = e22 + e12;
        __int128 E2 = (g1 > g2) ? g1 : g2;

        __int128 box_lam_lo = (((__int128)1) << 120);
        bool box_failed = false;

        for (int sgn = -1; sgn <= 1; sgn += 2) {
            __int128 L11_lo_raw, L11_hi_raw, L12_lo_raw, L12_hi_raw, L22_lo_raw, L22_hi_raw;
            if (sgn > 0) {
                L11_lo_raw = D11_lo + floor_div_pos128(Dp11_lo, div1);
                L11_hi_raw = D11_hi + ceil_div_pos128(Dp11_hi, div1);
                L12_lo_raw = D12_lo + floor_div_pos128(Dp12_lo, div1);
                L12_hi_raw = D12_hi + ceil_div_pos128(Dp12_hi, div1);
                L22_lo_raw = D22_lo + floor_div_pos128(Dp22_lo, div1);
                L22_hi_raw = D22_hi + ceil_div_pos128(Dp22_hi, div1);
            } else {
                L11_lo_raw = D11_lo - ceil_div_pos128(Dp11_hi, div1);
                L11_hi_raw = D11_hi - floor_div_pos128(Dp11_lo, div1);
                L12_lo_raw = D12_lo - ceil_div_pos128(Dp12_hi, div1);
                L12_hi_raw = D12_hi - floor_div_pos128(Dp12_lo, div1);
                L22_lo_raw = D22_lo - ceil_div_pos128(Dp22_hi, div1);
                L22_hi_raw = D22_hi - floor_div_pos128(Dp22_lo, div1);
            }

            __int128 m11_lo = floor_div_pos128(L11_lo_raw, bs) - E2;
            __int128 m11_hi = ceil_div_pos128(L11_hi_raw, bs);
            __int128 m22_lo = floor_div_pos128(L22_lo_raw, bs) - E2;
            __int128 m22_hi = ceil_div_pos128(L22_hi_raw, bs);

            __int128 a12_lo = abs128(L12_lo_raw);
            __int128 a12_hi = abs128(L12_hi_raw);
            __int128 a12_max = (a12_lo > a12_hi) ? a12_lo : a12_hi;
            __int128 l12_abs = ceil_div_pos128(a12_max, bs);

            if (abs128(m11_lo) > safe_lim || abs128(m11_hi) > safe_lim ||
                abs128(m22_lo) > safe_lim || abs128(m22_hi) > safe_lim ||
                l12_abs > safe_lim) {
                return -4;
            }

            if (m11_lo < min_d11_lo) min_d11_lo = m11_lo;
            if (m22_lo < min_d22_lo) min_d22_lo = m22_lo;

            __int128 ep_lam;
            if (m11_lo <= 0 || m22_lo <= 0) {
                box_failed = true;
                ep_lam = (m11_lo < m22_lo) ? m11_lo : m22_lo;
            } else {
                __int128 det = m11_lo * m22_lo - l12_abs * l12_abs;
                __int128 tr_hi = m11_hi + m22_hi;
                if (det <= 0) {
                    box_failed = true;
                    ep_lam = (tr_hi > 0) ? floor_div_pos128(det, tr_hi) : -1;
                } else {
                    if (tr_hi <= 0) return -5;
                    ep_lam = det / tr_hi;
                }
            }
            if (ep_lam < box_lam_lo) box_lam_lo = ep_lam;
        }

        n_checked++;
        if (box_failed) {
            n_fail++;
        }
        if (box_lam_lo < min_lam_lo) {
            min_lam_lo = box_lam_lo;
            worst_m = m;
        }
    }

    if (min_lam_lo < -(((__int128)1) << 62) || min_lam_lo > (((__int128)1) << 62) ||
        min_d11_lo < -(((__int128)1) << 62) || min_d11_lo > (((__int128)1) << 62) ||
        min_d22_lo < -(((__int128)1) << 62) || min_d22_lo > (((__int128)1) << 62)) {
        return -3;
    }

    res_out->min_lam_lo_1e12 = (int64_t)min_lam_lo;
    res_out->min_d11_lo_1e12 = (int64_t)min_d11_lo;
    res_out->min_d22_lo_1e12 = (int64_t)min_d22_lo;
    res_out->worst_idx = worst_m;
    res_out->n_checked = n_checked;
    res_out->n_fail = n_fail;
    return 0;
}
