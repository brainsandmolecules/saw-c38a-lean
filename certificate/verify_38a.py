#!/usr/bin/env python3
"""Standalone zero-float, zero-assert exact-integer verifier for Constant 38a
(Square-lattice SAW connective constant mu_{Z^2} lower bound).

Combines:
  1. Pinned Sonny (01008c85) q0 base lower and upper enclosures (I_hi[1..17],
     F_hi[1..17], V_hi[4..16], KU_hi[1..12]) and pinned fresh_v2 q1 enclosures
     (W=17, E=12, WV=16), all SHA-256 verified,
  2. Exact two-point convexity lower transport for all power-series entries
     available at both q0 and q1:
       g(q2) >= floor(((q0 - q2) * g_lo(q1) - (q1 - q2) * g_hi(q0)) / (q0 - q1)),
     taken elementwise max with exact 96-bit downward directed-power length
     transport under audited strip/kernel caps,
  3. Exact analytic w=1 cross-check (4,097 cross-multiplied integer inequalities),
  4. All 4,096 strict componentwise subsolution and finite-stage contraction
     inequalities plus the constructive zero-K_hi finite-stage slack lift and
     resolvent correction:
       b_k >= (1 - r^k) * w + (1 - r^{k-1}) * e,
       [b_k, H] >= (1 - r^k) * [w, H]
                 + (1 - r^{k-L}) * [e, max(0, (1 - r^L)*w + (1 - r^{L-1})*e - F_hi[4..18])],
     using exact bc_18_hi at q1 (SHA-256 verified) to form F_hi[18] via exact
     nonnegative C_lo[1..17] reconstruction,
  5. Exact h=1 non-seam end-and-middle refilling extension on V_18.

Pure Python 3 stdlib (int + Fraction only). Zero floats, zero asserts, zero `/`.
"""
from __future__ import annotations

import hashlib
import json
import os
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

SCALE_BITS = 56
S = 1 << SCALE_BITS
FUG_BITS = 64
FUG_DEN = 1 << FUG_BITS
G = 64
N = G * G
M_B = 19
M_C = 18
S_SEAM = 4
D_MAX = 14
POW_UNIT = 1 << 96
TIR2026_V2_Q = 7005132100000000000


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def require_exact_int(val: Any, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"{name} must be an exact int, got {type(val).__name__}")
    return val


def int_pow(base: int, exp: int) -> int:
    """Exact non-negative integer exponentiation without variable `**`."""
    require(exp >= 0, f"Negative exponent {exp}")
    res = 1
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res *= b
        b *= b
        e >>= 1
    return res


def mul_S_lo(a: int, b: int) -> int:
    return (a * b) >> SCALE_BITS


def mul_q_lo(a: int, q: int) -> int:
    return (a * q) >> FUG_BITS


def sub_lo(a_lo: int, b_hi: int) -> int:
    d = a_lo - b_hi
    return d if d > 0 else 0


def pair_dot_lo(u_v: list[int], v_v: list[int]) -> int:
    acc = 0
    for a in range(G):
        ag = a * G
        for b in range(G):
            acc += u_v[ag + b] * v_v[b * G + a]
    return (2 * acc) >> SCALE_BITS


def strip_cap(w: int, g: int) -> int:
    return 80 * w * w + (241 + g) * w + 8


def kernel_cap(d: int) -> int:
    return 120 * d * d + (496 + 8 * G) * d + 12


def pow_down(q_num: int, q_den: int, exp: int) -> int:
    """Downward-sound lower bound <= floor((q_num / q_den)^exp * 2^96) via binary exponentiation."""
    if q_num == q_den:
        return POW_UNIT
    x = (q_num * POW_UNIT) // q_den
    y = POW_UNIT
    e = exp
    while e > 0:
        if e & 1:
            y = (y * x) // POW_UNIT
        x = (x * x) // POW_UNIT
        e >>= 1
    return y


def check_analytic_w1(q: int, B1_lo: int, B1_hi: int, C1_lo: list[int], C1_hi: list[int]) -> int:
    """Exact cross-multiplied integer check of B_1(x) and all 4096 entries of C_1(x; a, b)."""
    D = FUG_DEN
    num_B = S * q * (D + q)
    den_B = D * (D - q)
    require(B1_lo * den_B <= num_B, "Analytic w=1 failed: B1_lo > exact B_1")
    require(B1_hi * den_B >= num_B, "Analytic w=1 failed: B1_hi < exact B_1")

    max_p = 2 * G + 3
    qp = [1] * max_p
    dp = [1] * max_p
    for k in range(1, max_p):
        qp[k] = qp[k - 1] * q
        dp[k] = dp[k - 1] * D

    for a in range(1, G + 1):
        factor_a = dp[a] + q * dp[a - 1] - qp[a]
        for b in range(1, G + 1):
            num_c = S * qp[b + 2] * factor_a
            den_c = dp[a + b + 1] * (D - q)
            idx = (a - 1) * G + (b - 1)
            require(C1_lo[idx] * den_c <= num_c, f"Analytic w=1 failed: C1_lo({a},{b}) > exact")
            require(C1_hi[idx] * den_c >= num_c, f"Analytic w=1 failed: C1_hi({a},{b}) < exact")
    return G * G + 1


def verify_non_seam_extension_h1(
    q: int,
    B1_hi: int,
    F_lo: dict[int, list[int]],
    F_hi: dict[int, list[int]],
    V_MC_lo: list[int],
    w_stage: list[int],
    lam_num: int,
    lam_den: int,
) -> dict[str, int]:
    """Exact zero-float verification of the h=1 non-seam end-and-middle refilling extension."""
    require(M_C - S_SEAM == D_MAX, "Non-seam extension requires M_C - s == D")
    require(lam_num > 0 and lam_den > 0, "Invalid non-seam lambda")
    D_fug = FUG_DEN

    # Sec 4.1(a): 2 * x^3 / (1 - x) >= lambda
    require(
        2 * (q**3) * lam_den >= lam_num * (D_fug**2) * (D_fug - q),
        "Non-seam Sec 4.1(a) failed: 2 x^3 / (1 - x) < lambda",
    )

    # Sec 4.1(b): F_2^lo(a, 1) >= lambda * F_1^hi(a, 1) for all 1 <= a <= G
    for a in range(1, G + 1):
        idx = (a - 1) * G
        require(
            F_lo[2][idx] * lam_den >= lam_num * F_hi[1][idx],
            f"Non-seam Sec 4.1(b) failed at a={a}",
        )

    # Sec 4.1(c): x^2 * L(x)^2 + 2 * sum_{i,j=1..3} D(i,j) * D(j,i) >= lambda * B_1^hi(x)
    num_L = q * (D_fug**3) + 2 * (q**2) * (D_fug**2) + 2 * (q**3) * D_fug + 2 * (q**4)
    term1_num = (q**2) * (num_L**2) * (D_fug**4)
    D_num: dict[tuple[int, int], int] = {}
    for i in range(1, 4):
        for j in range(1, 4):
            acc = 0
            for v in range(-3, i):
                e = j + 2 + abs(v)
                acc += int_pow(q, e) * int_pow(D_fug, 8 - e)
            D_num[(i, j)] = acc
    term2_num = 0
    for i in range(1, 4):
        for j in range(1, 4):
            term2_num += 2 * D_num[(i, j)] * D_num[(j, i)]
    lhs_c_num = term1_num * (D_fug**2) + term2_num
    require(
        lhs_c_num * S * lam_den >= lam_num * B1_hi * (D_fug**16),
        "Non-seam Sec 4.1(c) failed: large-a bound < lambda * B_1^hi",
    )

    beta1_S = (S * lam_num) // lam_den
    beta2_S = (S * lam_num * lam_num) // (lam_den * lam_den)

    x_pow_lo = [0] * (G + 2)
    x_pow_lo[0] = S
    for m in range(1, G + 2):
        x_pow_lo[m] = mul_q_lo(x_pow_lo[m - 1], q)

    def compute_eta_exact(g_vec: list[int]) -> int:
        q_tab: dict[tuple[int, int], int] = {}
        tot = 0
        for a in range(2, G):
            for bp in range(1, G - a + 1):
                g_val = g_vec[(bp - 1) * G + (a - 1)]
                qv = mul_S_lo(x_pow_lo[bp + 1], g_val)
                q_tab[(a, bp)] = qv
                tot += qv
        row_sums = [0] * (G + 1)
        for (a, bp), qv in q_tab.items():
            for rp in range(a - 1, a + bp + 1):
                row_sums[rp] += qv
        for rp in range(1, G + 1):
            rhs = g_vec[(rp - 1) * G]
            require(row_sums[rp] <= rhs, f"Non-seam Sec 4.2 row inequality (12) failed at r'={rp}")
        return 2 * tot

    betas: dict[int, int] = {1: beta1_S, 2: beta2_S}
    for k in range(3, D_MAX + 1):
        betas[k] = compute_eta_exact(F_lo[k])

    g_mid = [0] * N
    for p in range(D_MAX + 1, M_C + 1):
        for idx in range(N):
            g_mid[idx] += F_lo[p][idx]
    beta_star = compute_eta_exact(g_mid)

    pref_F_hi: dict[int, list[int]] = {S_SEAM: [0] * N}
    for m in range(S_SEAM + 1, M_C + 1):
        prev = pref_F_hi[m - 1]
        pref_F_hi[m] = [prev[idx] + F_hi[m - 1][idx] for idx in range(N)]

    def b_ge_lo(m: int) -> list[int]:
        pf = pref_F_hi[m]
        return [sub_lo(w_stage[idx], pf[idx]) for idx in range(N)]

    d_end_once = mul_S_lo(betas[1], pair_dot_lo(V_MC_lo, F_lo[S_SEAM]))
    d_end_double = 0
    for k in range(1, D_MAX + 1):
        m = S_SEAM + k
        if m <= M_C:
            term = mul_S_lo(betas[k], pair_dot_lo(V_MC_lo, b_ge_lo(m)))
            d_end_double += 2 * term
    d_mid = mul_S_lo(beta_star, pair_dot_lo(V_MC_lo, b_ge_lo(M_C)))
    return {
        "d_end_once_lo": d_end_once,
        "d_end_double_lo": d_end_double,
        "d_mid_lo": d_mid,
        "d_ext_total_lo": d_end_once + d_end_double + d_mid,
    }


def resolve_sidecar(cert_path: Path, filename: str) -> Path:
    require(
        isinstance(filename, str) and len(filename) > 0 and "/" not in filename and "\\" not in filename,
        f"Invalid sidecar filename: {filename!r}",
    )
    cand1 = Path(os.path.join(str(cert_path.parent), filename))
    if cand1.is_file():
        return cand1
    cand2 = Path(os.path.join(str(Path(__file__).resolve().parent), filename))
    if cand2.is_file():
        return cand2
    raise ValueError(f"Sidecar table not found: {filename}")


def load_verified_json(cert_path: Path, filename: str, expected_sha: str) -> dict[str, Any]:
    fp = resolve_sidecar(cert_path, filename)
    raw = fp.read_bytes()
    got_sha = hashlib.sha256(raw).hexdigest()
    require(got_sha == expected_sha, f"SHA-256 mismatch for {filename}: {got_sha} != {expected_sha}")
    obj = json.loads(raw.decode("utf-8"))
    require(isinstance(obj, dict), f"Sidecar {filename} must be JSON object")
    return obj


def fmt_dec(frac: Fraction) -> str:
    scale = 10**12
    v = (frac.numerator * scale) // frac.denominator
    return f"{v // scale}.{v % scale:012d}"


def require_nonneg_int(val: Any, name: str) -> int:
    v = require_exact_int(val, name)
    require(v >= 0, f"{name} must be nonnegative, got {v}")
    return v


def require_exact_int_keys(d: Any, expected: set[int], name: str) -> dict[int, Any]:
    require(isinstance(d, dict), f"{name} must be a JSON object")
    got = {int(k): v for k, v in d.items()}
    require(set(got.keys()) == expected, f"{name} keys mismatch: got {sorted(got.keys())}, expected {sorted(expected)}")
    return got


def require_nonneg_vec(row: Any, name: str) -> list[int]:
    require(isinstance(row, list) and len(row) == N, f"Bad {name} length")
    return [require_nonneg_int(x, f"{name}[{i}]") for i, x in enumerate(row)]


def verify_certificate(cert_path: Path) -> dict[str, Any]:
    t0 = time.monotonic()
    raw_bytes = cert_path.read_bytes()
    cert_sha = hashlib.sha256(raw_bytes).hexdigest()
    cert = json.loads(raw_bytes.decode("utf-8"))
    require(isinstance(cert, dict), "Certificate root must be JSON object")

    base = load_verified_json(cert_path, cert.get("base_file", ""), str(cert.get("base_sha256", "")))
    fresh = load_verified_json(cert_path, cert.get("fresh_file", ""), str(cert.get("fresh_sha256", "")))
    shi = load_verified_json(cert_path, cert.get("sonny_hi_file", ""), str(cert.get("sonny_hi_sha256", "")))
    bc18_hi_obj: dict[str, Any] | None = None
    if "bc18_hi_file" in cert:
        bc18_hi_obj = load_verified_json(
            cert_path, cert.get("bc18_hi_file", ""), str(cert.get("bc18_hi_sha256", ""))
        )

    q0 = require_exact_int(base.get("q"), "base.q")
    q0_hi = require_exact_int(shi.get("q"), "sonny_hi.q")
    q1 = require_exact_int(fresh.get("q"), "fresh.q")
    q2 = require_exact_int(cert.get("q_new"), "cert.q_new")
    W = require_exact_int(fresh.get("w"), "fresh.w")
    E = require_exact_int(fresh.get("e"), "fresh.e")
    WV = require_exact_int(fresh.get("wv"), "fresh.wv")
    require(require_exact_int(base.get("G", G), "base.G") == G, "base.G != 64")
    require(q0 == q0_hi, "sonny_hi.q != base.q")
    require(0 < q2 <= q1 < q0, f"Require 0 < q_new <= q1 < q0, got ({q2}, {q1}, {q0})")
    require(q2 < TIR2026_V2_Q, f"q_new={q2} does not strictly beat [Tir2026-38a-v2] q={TIR2026_V2_Q}")
    require(W == 17 and E == 12 and WV == 16, f"Unexpected fresh horizons ({W}, {E}, {WV})")

    # Exact key-set validation on all sidecars (prevents injected extra widths/distances)
    base_I_raw = require_exact_int_keys(base.get("I_lo"), set(range(1, M_B + 1)), "base.I_lo")
    base_F_raw = require_exact_int_keys(base.get("F_lo"), set(range(1, M_C + 1)), "base.F_lo")
    base_V_raw = require_exact_int_keys(base.get("V_lo"), set(range(S_SEAM, M_C + 1)), "base.V_lo")
    base_K_raw = require_exact_int_keys(base.get("KU_lo"), set(range(1, D_MAX + 1)), "base.KU_lo")
    fresh_I_raw = require_exact_int_keys(fresh.get("I_lo"), set(range(1, W + 1)), "fresh.I_lo")
    fresh_F_raw = require_exact_int_keys(fresh.get("F_lo"), set(range(1, W + 1)), "fresh.F_lo")
    fresh_Fhi_raw = require_exact_int_keys(fresh.get("F_hi"), set(range(1, W + 1)), "fresh.F_hi")
    fresh_V_raw = require_exact_int_keys(fresh.get("V_lo"), set(range(S_SEAM, WV + 1)), "fresh.V_lo")
    fresh_K_raw = require_exact_int_keys(fresh.get("KU_lo"), set(range(1, E + 1)), "fresh.KU_lo")
    shi_I_raw = require_exact_int_keys(shi.get("I_hi"), set(range(1, W + 1)), "shi.I_hi")
    shi_F_raw = require_exact_int_keys(shi.get("F_hi"), set(range(1, W + 1)), "shi.F_hi")
    shi_V_raw = require_exact_int_keys(shi.get("V_hi"), set(range(S_SEAM, WV + 1)), "shi.V_hi")
    shi_K_raw = require_exact_int_keys(shi.get("KU_hi"), set(range(1, E + 1)), "shi.KU_hi")

    lb_pair = cert.get("claimed_lb")
    require(isinstance(lb_pair, list) and len(lb_pair) == 2, "claimed_lb must be [num, den]")
    lb_num = require_exact_int(lb_pair[0], "claimed_lb[0]")
    lb_den = require_exact_int(lb_pair[1], "claimed_lb[1]")
    require(lb_num > 0 and lb_den > 0, "claimed_lb must be positive")
    lb = Fraction(lb_num, lb_den)
    require(FUG_DEN * lb_den > q2 * lb_num, f"2^64 / {q2} not strictly > {lb}")
    require(lb > Fraction(FUG_DEN, TIR2026_V2_Q), f"claimed_lb {lb} does not strictly beat [Tir2026-38a-v2]")

    f = require_exact_int(cert.get("f"), "cert.f")
    r_num = require_exact_int(cert.get("r_num"), "cert.r_num")
    r_den = require_exact_int(cert.get("r_den"), "cert.r_den")
    k_stage = require_exact_int(cert.get("k_stage"), "cert.k_stage")
    l_res = require_exact_int(cert.get("L_res", 0), "cert.L_res")
    lam_pair = cert.get("non_seam_lambda")
    require(isinstance(lam_pair, list) and len(lam_pair) == 2, "non_seam_lambda must be [num, den]")
    lam_num = require_exact_int(lam_pair[0], "non_seam_lambda[0]")
    lam_den = require_exact_int(lam_pair[1], "non_seam_lambda[1]")
    require(
        f > 0 and 0 < r_num < r_den and k_stage >= M_C - S_SEAM + 1,
        "Invalid renewal parameters (require f>0, 0<r<1, k_stage>=15)",
    )
    if bc18_hi_obj is not None:
        require(2 <= l_res < k_stage, f"Invalid L_res={l_res} for k_stage={k_stage}")

    # Analytic w=1 cross-check at q1
    w1_checks = check_analytic_w1(
        q1,
        require_nonneg_int(fresh_I_raw[1], "fresh.I_lo[1]"),
        require_nonneg_int(fresh["B1_hi"], "fresh.B1_hi"),
        require_nonneg_vec(fresh_F_raw[1], "fresh.F_lo[1]"),
        require_nonneg_vec(fresh_Fhi_raw[1], "fresh.F_hi[1]"),
    )

    cache0: dict[int, int] = {}
    cache1: dict[int, int] = {}

    def sc0(m: int, n: int) -> int:
        if n not in cache0:
            cache0[n] = pow_down(q2, q0, n)
        return (m * cache0[n]) // POW_UNIT

    def sc1(m: int, n: int) -> int:
        if q2 == q1:
            return m
        if n not in cache1:
            cache1[n] = pow_down(q2, q1, n)
        return (m * cache1[n]) // POW_UNIT

    dq_base = q0 - q1
    dq_tot = q0 - q2
    dq_step = q1 - q2

    def two_point_lo(g1_lo: int, g0_hi: int, g0_lo: int, cap: int) -> int:
        """Exact downward-sound max of two-point convexity and directed-power transport."""
        require(g0_hi >= g0_lo, "Invalid upper bound at q0: g0_hi < g0_lo")
        c_val = (dq_tot * g1_lo - dq_step * g0_hi) // dq_base
        if c_val < 0:
            c_val = 0
        d_val = sc1(g1_lo, cap)
        return c_val if c_val >= d_val else d_val

    I: dict[int, int] = {}
    for w, a in base_I_raw.items():
        a_int = require_nonneg_int(a, f"base.I_lo[{w}]")
        if w <= W:
            I[w] = two_point_lo(
                require_nonneg_int(fresh_I_raw[w], f"fresh.I_lo[{w}]"),
                require_nonneg_int(shi_I_raw[w], f"shi.I_hi[{w}]"),
                a_int,
                strip_cap(w, 0),
            )
        else:
            I[w] = sc0(a_int, strip_cap(w, 0))

    F: dict[int, list[int]] = {}
    for w, row in base_F_raw.items():
        b_row = require_nonneg_vec(row, f"base.F_lo[{w}]")
        if w <= W:
            frow = require_nonneg_vec(fresh_F_raw[w], f"fresh.F_lo[{w}]")
            hrow = require_nonneg_vec(shi_F_raw[w], f"shi.F_hi[{w}]")
            F[w] = [
                two_point_lo(
                    frow[t],
                    hrow[t],
                    b_row[t],
                    strip_cap(w, 2 + (t // G) + (t % G)),
                )
                for t in range(N)
            ]
        else:
            F[w] = [
                sc0(b_row[t], strip_cap(w, 2 + (t // G) + (t % G)))
                for t in range(N)
            ]

    F_hi: dict[int, list[int]] = {}
    for w in range(1, W + 1):
        fh_row = require_nonneg_vec(fresh_Fhi_raw[w], f"fresh.F_hi[{w}]")
        fl_row = require_nonneg_vec(fresh_F_raw[w], f"fresh.F_lo[{w}]")
        for idx in range(N):
            require(fh_row[idx] >= fl_row[idx], f"fresh.F_hi[{w}][{idx}] < fresh.F_lo[{w}][{idx}]")
        F_hi[w] = fh_row
    B1_hi = require_nonneg_int(fresh["B1_hi"], "fresh.B1_hi")

    if bc18_hi_obj is not None:
        q_bc18 = require_exact_int(bc18_hi_obj.get("q"), "bc18_hi.q")
        require(q_bc18 == q1, f"bc18_hi.q={q_bc18} != fresh.q={q1}")
        require(require_exact_int(bc18_hi_obj.get("w"), "bc18_hi.w") == M_C, "bc18_hi.w != 18")
        require(require_exact_int(bc18_hi_obj.get("mode"), "bc18_hi.mode") == 1, "bc18_hi.mode != 1")
        require(require_exact_int(bc18_hi_obj.get("G"), "bc18_hi.G") == G, "bc18_hi.G != 64")
        c18_hi = require_nonneg_vec(bc18_hi_obj.get("C_hi"), "bc18_hi.C_hi")
        # Exact downward-sound reconstruction of C_lo[1..17] at q1 from fresh I_lo and F_lo:
        # C_1 = F_1, C_w = F_w + sum_{j=1}^{w-1} I_j * C_{w-j} (all nonnegative!).
        i_lo_q1 = {w: require_nonneg_int(fresh_I_raw[w], f"fresh.I_lo[{w}]") for w in range(1, W + 1)}
        f_lo_q1 = {w: require_nonneg_vec(fresh_F_raw[w], f"fresh.F_lo[{w}]") for w in range(1, W + 1)}
        c_lo_q1: dict[int, list[int]] = {1: list(f_lo_q1[1])}
        for w_idx in range(2, W + 1):
            cw = list(f_lo_q1[w_idx])
            for j in range(1, w_idx):
                ij = i_lo_q1[j]
                cmj = c_lo_q1[w_idx - j]
                for idx in range(N):
                    cw[idx] += mul_S_lo(ij, cmj[idx])
            c_lo_q1[w_idx] = cw
        # Rigorous upper bound F_hi[18](q1) = C_18_hi(q1) - sum_{j=1}^{17} floor(I_lo(q1)[j] * C_lo(q1)[18-j] / S)
        f18_hi: list[int] = list(c18_hi)
        for j in range(1, M_C):
            ij = i_lo_q1[j]
            cmj = c_lo_q1[M_C - j]
            for idx in range(N):
                f18_hi[idx] -= mul_S_lo(ij, cmj[idx])
        for idx in range(N):
            require(f18_hi[idx] >= F[M_C][idx], f"Inconsistent F_hi[18] < F_lo[18] at {idx}")
        F_hi[M_C] = f18_hi

    V: dict[int, list[int]] = {}
    for w, row in base_V_raw.items():
        b_row = require_nonneg_vec(row, f"base.V_lo[{w}]")
        if w <= WV:
            vrow = require_nonneg_vec(fresh_V_raw[w], f"fresh.V_lo[{w}]")
            hrow = require_nonneg_vec(shi_V_raw[w], f"shi.V_hi[{w}]")
            V[w] = [
                two_point_lo(
                    vrow[t],
                    hrow[t],
                    b_row[t],
                    strip_cap(w, 2 + (t // G) + (t % G)),
                )
                for t in range(N)
            ]
        else:
            V[w] = [
                sc0(b_row[t], strip_cap(w, 2 + (t // G) + (t % G)))
                for t in range(N)
            ]

    K: dict[int, list[int]] = {}
    for d, row in base_K_raw.items():
        b_row = require_nonneg_vec(row, f"base.KU_lo[{d}]")
        if d <= E:
            krow = require_nonneg_vec(fresh_K_raw[d], f"fresh.KU_lo[{d}]")
            hrow = require_nonneg_vec(shi_K_raw[d], f"shi.KU_hi[{d}]")
            K[d] = [
                two_point_lo(
                    krow[t],
                    hrow[t],
                    b_row[t],
                    kernel_cap(d),
                )
                for t in range(N)
            ]
        else:
            K[d] = [sc0(b_row[t], kernel_cap(d)) for t in range(N)]

    U = require_nonneg_vec(base.get("U"), "base.U")

    v = [sum(row[i] for row in V.values()) for i in range(N)]
    ku = [sum(row[i] for row in K.values()) for i in range(N)]

    min_slack: int | None = None
    e_lo: list[int] = [0] * N
    for i in range(N):
        require(U[i] > 0, f"Non-positive trial vector U[{i}]")
        slack = S * v[i] + f * ku[i] - f * U[i]
        require(slack > 0, f"Subsolution failed at state {i}: slack={slack}")
        if min_slack is None or slack < min_slack:
            min_slack = slack
        e_lo[i] = slack // S
        require(
            (r_den - r_num) * f * U[i] <= r_den * S * v[i],
            f"Contraction failed at state {i}",
        )

    def suf(c: int) -> list[int]:
        return [sum(F[j][t] for j in range(c, M_C + 1)) for t in range(N)]

    m_lo = sum(I.values()) + sum(pair_dot_lo(V[i], suf(M_B - i + 1)) for i in V)
    z_lo = sum(pair_dot_lo(K[d], suf(M_C - d + 1)) for d in K)

    rk_num = int_pow(r_num, k_stage)
    rk_den = int_pow(r_den, k_stage)
    rk1_num = int_pow(r_num, k_stage - 1)
    rk1_den = int_pow(r_den, k_stage - 1)

    # Constructive zero-K_hi finite-stage lower bound:
    # b_k >= (1 - r^k) * w + (1 - r^{k-1}) * e  entrywise!
    w_stage = [
        ((rk_den - rk_num) * f * U[idx]) // (rk_den * S)
        + ((rk1_den - rk1_num) * e_lo[idx]) // rk1_den
        for idx in range(N)
    ]

    # Constructive zero-K_hi finite-stage resolvent correction with slack lift:
    # [b_k, H] >= (1 - r^k)*[w, H]
    #           + (1 - r^{k-L})*[e, max(0, (1 - r^L)*w + (1 - r^{L-1})*e - F_hi[4..18])]
    corr_lo = 0
    if bc18_hi_obj is not None:
        rL_num = int_pow(r_num, l_res)
        rL_den = int_pow(r_den, l_res)
        rL1_num = int_pow(r_num, l_res - 1)
        rL1_den = int_pow(r_den, l_res - 1)
        k_rem = k_stage - l_res
        rRem_num = int_pow(r_num, k_rem)
        rRem_den = int_pow(r_den, k_rem)
        f_hi_4_18 = [sum(F_hi[w_i][idx] for w_i in range(S_SEAM, M_C + 1)) for idx in range(N)]
        rem_l = [
            sub_lo(
                ((rL_den - rL_num) * f * U[idx]) // (rL_den * S)
                + ((rL1_den - rL1_num) * e_lo[idx]) // rL1_den,
                f_hi_4_18[idx],
            )
            for idx in range(N)
        ]
        raw_corr = pair_dot_lo(e_lo, rem_l)
        corr_lo = ((rRem_den - rRem_num) * raw_corr) // rRem_den

    ext_res = verify_non_seam_extension_h1(q2, B1_hi, F, F_hi, V[M_C], w_stage, lam_num, lam_den)
    ext_lo = ext_res["d_ext_total_lo"]

    total_lhs = (m_lo + ext_lo + corr_lo) * S * rk_den + (rk_den - rk_num) * f * z_lo
    total_rhs = S * S * rk_den
    surplus = total_lhs - total_rhs
    require(surplus > 0, f"Combined finite-stage renewal surplus <= 0: {surplus}")

    total_mass = Fraction(total_lhs, total_rhs)
    mu_exact = Fraction(FUG_DEN, q2)
    elapsed_ms = int((time.monotonic() - t0) * 1000)

    return {
        "VALID": True,
        "problem": "38a",
        "cert_sha256": cert_sha,
        "q_new": q2,
        "w1_analytic_checks": w1_checks,
        "min_slack": min_slack,
        "m_lo": m_lo,
        "z_lo": z_lo,
        "ext_lo": ext_lo,
        "corr_lo": corr_lo,
        "combined_mass_floor": fmt_dec(total_mass),
        "surplus_positive": True,
        "mu_exact_floor": fmt_dec(mu_exact),
        "claimed_lb_num": lb_num,
        "claimed_lb_den": lb_den,
        "claimed_lb_floor": fmt_dec(lb),
        "beats_tir2026_v2": True,
        "elapsed_ms": elapsed_ms,
    }


def main(argv: list[str]) -> int:
    if len(argv) != 2:
        print(json.dumps({"VALID": False, "error": "Usage: verify_38a.py <cert_38a.json>"}))
        return 2
    try:
        res = verify_certificate(Path(argv[1]))
    except Exception as exc:
        print(json.dumps({"VALID": False, "error": str(exc)}))
        return 1
    print(json.dumps(res))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
