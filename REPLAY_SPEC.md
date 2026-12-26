# Clean-Room Replay Specification — Constant 38a ($\mu_{\mathbb{Z}^2} > 2.63332443$)

This standalone document specifies the exact file formats, SHA-256 anchors, inherited-input boundary, and exact integer inequalities required to independently verify the `[Kamieth2026-38a]` lower bound **without reading or running `certificate/verify_38a.py`**.

---

## 1. Immutable Anchors & Inherited-Input Boundary

- **Zenodo archive (`v1.0.0`, exact certificates & Lean proof):** [doi:10.5281/zenodo.25665530](https://doi.org/10.5281/zenodo.25665530)

### A. Inherited upstream raw strip/kernel tables (NOT regenerated here)
| File (`certificate/`) | Bytes | Provenance | Exact SHA-256 |
|---|---:|---|---|
| `base_q0.json` | 2,824,865 | `[Son2026-38a]` (`@ 01008c85`) / `[Tir2026-38a-v2]` `gunzip(base.json.gz)`, $q_0 = 7005181359400581633$ | `4e3762b5204a8d2f83805c69f70f869df6ea802b506182af479eebefb1f256ef` |
| `sonny_q0_hi.json` | 2,284,997 | `[Son2026-38a]` (`@ 01008c85`) upper enclosures at $q_0$ ($W = 17, E = 12, WV = 16$) | `1f68c805e61c2a812374abad8d1260c3589e8e0b05670110796929c9cd91c53d` |
| `fresh_q1.json` | 3,176,940 | `[Tir2026-38a-v2]` (`@ 05916375`) `fresh_v2` enclosures at $q_1 = 7005132500000000000$ ($W = 17, E = 12, WV = 16$) | `8f1f9bb6174b399eba1874d6d694187a5ec5b09388e77f31ad1c8f422b4c723c` |

### B. Newly computed input, certificate, and reference oracle
| File (`certificate/`) | Bytes | Provenance | Exact SHA-256 |
|---|---:|---|---|
| `bc18_hi_q1.json` | 62,881 | Exact $w = 18$ upper enclosure at $q_1$ from Sonny's unmodified `strip_bc_exact.cpp` (`@ 01008c85`, engine SHA-256 `90cb05eb9f1dbd7926603c21cec3a44a6dd8987e5f0c243f03842c192b172468`, CLI `./strip_bc_exact 18 64 7005132500000000000 1 bc_18_hi_q1.txt 12 0 tmp_w18`) | `c24f5cb3e174f51de50a0228b6d87d3099921cda089726ef3a5569cdcb8885f5` |
| `bc_18_hi_q1.txt` | 94,106 | Raw text output file written by `strip_bc_exact.cpp` (arg 5) | `337f26a05bd1b1b03bec57299c840d8c7ba3197bbd9f1553daf943c114ced6cc` |
| `cert_38a.json` | 853 | Scalar parameters & sidecar SHA-256 pins | `4eaa2bf24366667c877c0b250cb18ac4560c3cf1a66c2da43979431670c8bf9e` |
| `PROVENANCE.md` | 2,216 | Exact engine build/CLI provenance for `bc18_hi_q1.json` | `f38edc2ed000d5110904648bb3a83b46366a09869adeed102aea3867dc2f3f42` |
| `verify_38a.py` | 24,493 | Reference verifier (do not need to read for clean-room replay) | `3dd7adf75bb94c1788df73067cede6446e11454dc6f3728cb8840297fa8e0b00` |

**Replay scope boundary:** A clean-room transport/renewal replay checks Steps 1–7 below directly from `cert_38a.json` + the 4 pinned JSON tables (`~2–4 s` in pure integer Python) without re-running the upstream C++ strip/kernel engines. Independently regenerating `bc18_hi_q1.json` from Sonny's unmodified `strip_bc_exact.cpp` takes ~38 min (see `certificate/PROVENANCE.md`).

---

## 2. Exact Constants & JSON Schema

- Scale $S = 2^{56} = 72057594037927936$; fugacity denominator $D_{\mathrm{fug}} = 2^{64} = 18446744073709551616$; power-transport fixed-point unit $P_{\mathrm{unit}} = 2^{96}$.
- Seam geometry: $(M_B, M_C, s, D, G) = (19, 18, 4, 14, 64)$, state count $N = G^2 = 4096$.
- State index convention: gap pair $(a, b) \in \{1, \dots, 64\}^2$ maps to index $t = (a - 1) \cdot 64 + (b - 1)$, with reversal pairing $\bar{t} = (b - 1) \cdot 64 + (a - 1)$ and bilinear pairing
  $$[u, v]_{\mathrm{lo}} := \left\lfloor \frac{2 \sum_{a=0}^{63}\sum_{b=0}^{63} u_{64a+b} \, v_{64b+a}}{S} \right\rfloor.$$
- Target fugacity $q_2 = 7005116370000000000$ (key `"q_new"` in `cert_38a.json`; $x_2 = q_2 / 2^{64}$), reference $q_1 = 7005132500000000000$, base $q_0 = 7005181359400581633$ ($0 < q_2 \le q_1 < q_0$).
- Certificate parameters in `cert_38a.json`:
  - `q_new = 7005116370000000000`, `f = 65602298971385613`, `r_num = 944292`, `r_den = 1000000` ($r = r_{\mathrm{num}}/r_{\mathrm{den}}$)
  - `k_stage = 500`, `L_res = 250`, `non_seam_lambda = [16313, 100000]`
  - `claimed_lb = [263332443, 100000000]`
- Sidecar keys (scalar metadata `q`, `G`, `w`, `e`, `wv`, `mode` are unscaled exact integers; all table values in `U`, `B1_hi`, `C_hi`, `I_*`, `F_*`, `V_*`, `KU_*` are nonnegative integers scaled by $S$, with vectors of length $4096$; exact key sets are enforced on the nested width/distance dicts below, while top-level JSON objects also include informational/provenance fields such as `m_lo`, `z_lo`, `f_cert`, `source_commit`, `engine_*`, `cli_command`, `raw_txt_sha256`):
  - `base_q0.json`: `q = q_0`, `G = 64`, `U` (len 4096, all $> 0$), `I_lo` (`"1".."19"`), `F_lo` (`"1".."18"`), `V_lo` (`"4".."18"`), `KU_lo` (`"1".."14"`).
  - `fresh_q1.json`: `q = q_1`, `w = 17`, `e = 12`, `wv = 16`, `B1_hi`, `I_lo` (`"1".."17"`), `F_lo` (`"1".."17"`), `F_hi` (`"1".."17"`), `V_lo` (`"4".."16"`), `KU_lo` (`"1".."12"`).
  - `sonny_q0_hi.json`: `q = q_0`, `I_hi` (`"1".."17"`), `F_hi` (`"1".."17"`), `V_hi` (`"4".."16"`), `KU_hi` (`"1".."12"`).
  - `bc18_hi_q1.json`: `q = q_1`, `w = 18`, `mode = 1`, `G = 64`, `C_hi` (len 4096; `B_hi` is also present for provenance and unused in Steps 1–7).

---

## 3. Exact Mathematical Checks (Zero Floats)

1. **Analytic $w = 1$ cross-check at $q_1$ (4,097 exact cross-multiplied integer inequalities):**
   Verify `fresh.I_lo["1"]` $\le S \cdot \frac{q_1(D_{\mathrm{fug}} + q_1)}{D_{\mathrm{fug}}(D_{\mathrm{fug}} - q_1)} \le$ `fresh.B1_hi`, and for all $1 \le a, b \le 64$,
   $$\text{fresh.F\_lo}[1]_{64(a-1)+b-1} \le S \cdot \frac{q_1^{b+2}(D_{\mathrm{fug}}^a + q_1 D_{\mathrm{fug}}^{a-1} - q_1^a)}{D_{\mathrm{fug}}^{a+b+1}(D_{\mathrm{fug}} - q_1)} \le \text{fresh.F\_hi}[1]_{64(a-1)+b-1}.$$

2. **Two-point convexity & directed-power transport to $q_2$:**
   With audited degree caps $\mathrm{strip\_cap}(w, g) = 80w^2 + (241 + g)w + 8$ (where $g = 0$ for $I_w$ and $g = 2 + \lfloor t/64\rfloor + (t \bmod 64)$ for $F_w, V_w$) and $\mathrm{kernel\_cap}(d) = 120d^2 + (496 + 8G)d + 12$:
   - Define downward-sound 96-bit binary exponentiation $\mathrm{pow\_down}(a, b, e)$ for $0 < a \le b$: initialize $x = \lfloor a \cdot 2^{96} / b \rfloor$, $y = 2^{96}$; while $e > 0$, if $e$ is odd set $y = \lfloor y \cdot x / 2^{96} \rfloor$, then $x = \lfloor x^2 / 2^{96} \rfloor$, $e = \lfloor e / 2 \rfloor$; scale an integer $m$ by $\lfloor m \cdot y / 2^{96} \rfloor$. (Any tighter downward floor $\le m (a/b)^e$ is mathematically valid; this exact 96-bit rule reproduces every integer in Section 4 bit-for-bit.)
   - Check consistency $g_{\mathrm{hi}}(q_0) \ge g_{\mathrm{lo}}(q_0)$ on all shared entries ($I_{1..17}, F_{1..17}, V_{4..16}, KU_{1..12}$) and `fresh.F_hi[w][i]` $\ge$ `fresh.F_lo[w][i]` for $1 \le w \le 17$.
   - For the shared horizons $I_{1..17}, F_{1..17}, V_{4..16}, KU_{1..12}$ (pairing `fresh_q1` lower enclosures at $q_1$ with `sonny_q0_hi` upper enclosures at $q_0$), take
     $$g_{\mathrm{lo}}(q_2) = \max\!\left(0,\; \left\lfloor \frac{(q_0 - q_2)\,g_{\mathrm{lo}}(q_1) - (q_1 - q_2)\,g_{\mathrm{hi}}(q_0)}{q_0 - q_1} \right\rfloor,\; \left\lfloor \frac{g_{\mathrm{lo}}(q_1) \cdot \mathrm{pow\_down}(q_2, q_1, \mathrm{cap})}{2^{96}} \right\rfloor\right).$$
   - For remaining entries ($I_{18..19}, F_{18}, V_{17..18}, KU_{13..14}$), transport downward from `base_q0` by $\lfloor g_{\mathrm{lo}}(q_0) \cdot \mathrm{pow\_down}(q_2, q_0, \mathrm{cap}) / 2^{96} \rfloor$.
   - Define suffix sums $\mathrm{suf}(c)_t := \sum_{j=c}^{18} F_{j,t}$, aggregated seam vector $V_{\mathrm{lo}} := \sum_{w=4}^{18} V_w$, aggregated kernel vector $KU_{\mathrm{lo}} := \sum_{d=1}^{14} KU_d$, and:
     $$m_{\mathrm{lo}} := \sum_{w=1}^{19} I_w + \sum_{i=4}^{18} [V_i,\; \mathrm{suf}(20 - i)]_{\mathrm{lo}}, \qquad z_{\mathrm{lo}} := \sum_{d=1}^{14} [KU_d,\; \mathrm{suf}(19 - d)]_{\mathrm{lo}}.$$

3. **Exact $F_{18}^{\mathrm{hi}}(q_1)$ reconstruction:**
   From `fresh_q1`, compute $C^{\mathrm{lo}}_1 = F^{\mathrm{lo}}_1$ and $C^{\mathrm{lo}}_w = F^{\mathrm{lo}}_w + \sum_{j=1}^{w-1} \lfloor I^{\mathrm{lo}}_j C^{\mathrm{lo}}_{w-j} / S \rfloor$ for $w = 2 \dots 17$. Then
   $$F^{\mathrm{hi}}_{18}(q_1) = C^{\mathrm{hi}}_{18}(q_1) - \sum_{j=1}^{17} \left\lfloor \frac{I^{\mathrm{lo}}_j(q_1)\, C^{\mathrm{lo}}_{18-j}(q_1)}{S} \right\rfloor \ge F_{18}(q_1) \ge F_{18}(q_2),$$
   and verify $F^{\mathrm{hi}}_{18,i}(q_1) \ge F_{18,i}(q_2)$ for all $0 \le i < 4096$.

4. **All 4,096 componentwise subsolution & contraction inequalities:**
   For every $i \in \{0, \dots, 4095\}$, verify $U_i > 0$ and:
   - $\mathrm{slack}_i := S \cdot V_{\mathrm{lo},i} + f \cdot KU_{\mathrm{lo},i} - f \cdot U_i > 0$,
   - Define the integer slack floor $e_i := \lfloor \mathrm{slack}_i / S \rfloor \ge 0$ (note $\min_i \mathrm{slack}_i < S$, so $e_i = 0$ is valid and expected on low-slack states),
   - $(r_{\mathrm{den}} - r_{\mathrm{num}}) \cdot f \cdot U_i \le r_{\mathrm{den}} \cdot S \cdot V_{\mathrm{lo},i}$.

5. **Constructive zero-$K_{\mathrm{hi}}$ finite-stage resolvent correction with slack lift ($(k, L) = (500, 250)$):**
   With $F^{\mathrm{hi}}_{4..18} = \sum_{w=4}^{18} F^{\mathrm{hi}}_w(q_1)$ (using `fresh_q1.F_hi` for $w = 4 \dots 17$ and reconstructed $F^{\mathrm{hi}}_{18}(q_1)$ from Step 3, all valid upper bounds at $q_2 \le q_1$ by monotonicity),
   $$\mathrm{rem}_i := \max\!\left(0,\; \left\lfloor \frac{(r_{\mathrm{den}}^L - r_{\mathrm{num}}^L) f U_i}{r_{\mathrm{den}}^L S} \right\rfloor + \left\lfloor \frac{(r_{\mathrm{den}}^{L-1} - r_{\mathrm{num}}^{L-1}) e_i}{r_{\mathrm{den}}^{L-1}} \right\rfloor - F^{\mathrm{hi}}_{4..18,i}\right),$$
   $$\mathrm{corr}_{\mathrm{lo}} := \left\lfloor \frac{(r_{\mathrm{den}}^{k-L} - r_{\mathrm{num}}^{k-L}) [e, \mathrm{rem}]_{\mathrm{lo}}}{r_{\mathrm{den}}^{k-L}} \right\rfloor.$$

6. **Exact $h = 1$ non-seam refilling extension (`ext_lo`):**
   With $\lambda = \lambda_{\mathrm{num}} / \lambda_{\mathrm{den}} = 16313 / 100000$, $B_1^{\mathrm{hi}} = \text{fresh.B1\_hi}$ ($\ge B_1(q_2)$), and stage-$k$ lower bound
   $$w_{\mathrm{stage}, i} := \left\lfloor \frac{(r_{\mathrm{den}}^k - r_{\mathrm{num}}^k) f U_i}{r_{\mathrm{den}}^k S} \right\rfloor + \left\lfloor \frac{(r_{\mathrm{den}}^{k-1} - r_{\mathrm{num}}^{k-1}) e_i}{r_{\mathrm{den}}^{k-1}} \right\rfloor,$$
   verify the three Sec 4.1 inequalities at $q_2$:
   - **Sec 4.1(a):** $2 q_2^3 \lambda_{\mathrm{den}} \ge \lambda_{\mathrm{num}} D_{\mathrm{fug}}^2 (D_{\mathrm{fug}} - q_2)$.
   - **Sec 4.1(b):** $F_{2, 64(a-1)}(q_2) \cdot \lambda_{\mathrm{den}} \ge \lambda_{\mathrm{num}} \cdot F^{\mathrm{hi}}_{1, 64(a-1)}(q_1)$ for all $1 \le a \le 64$.
   - **Sec 4.1(c):** Let $L_{\mathrm{num}} = q_2 D_{\mathrm{fug}}^3 + 2 q_2^2 D_{\mathrm{fug}}^2 + 2 q_2^3 D_{\mathrm{fug}} + 2 q_2^4$, $\mathrm{term}_1 = q_2^2 L_{\mathrm{num}}^2 D_{\mathrm{fug}}^6$, $D_{\mathrm{num}}(i,j) = \sum_{v=-3}^{i-1} q_2^{j+2+|v|} D_{\mathrm{fug}}^{8-(j+2+|v|)}$ for $1 \le i, j \le 3$, and $\mathrm{term}_2 = 2 \sum_{i=1}^3 \sum_{j=1}^3 D_{\mathrm{num}}(i,j) D_{\mathrm{num}}(j,i)$. Verify $(\mathrm{term}_1 + \mathrm{term}_2) \cdot S \cdot \lambda_{\mathrm{den}} \ge \lambda_{\mathrm{num}} \cdot B_1^{\mathrm{hi}} \cdot D_{\mathrm{fug}}^{16}$.

   Compute the Sec 4.2 coefficients:
   - Define $x_{\mathrm{pow}}[0] = S$ and $x_{\mathrm{pow}}[m] = \lfloor x_{\mathrm{pow}}[m-1] \cdot q_2 / D_{\mathrm{fug}} \rfloor$ for $1 \le m \le 65$.
   - For any length-4096 vector $g$, define $q_g(a, b') := \lfloor x_{\mathrm{pow}}[b'+1] \cdot g_{64(b'-1)+(a-1)} / S \rfloor$ for $2 \le a \le 63$ and $1 \le b' \le 64 - a$, verify the 64 row inequalities (12)
     $$\sum_{\substack{2 \le a \le 63,\; 1 \le b' \le 64 - a \\ a - 1 \le r' \le a + b'}} q_g(a, b') \le g_{64(r'-1)} \qquad \forall\, 1 \le r' \le 64,$$
     and set $\eta(g) := 2 \sum_{a=2}^{63} \sum_{b'=1}^{64-a} q_g(a, b')$.
   - Set $\beta_1 = \lfloor S \lambda_{\mathrm{num}} / \lambda_{\mathrm{den}} \rfloor$, $\beta_2 = \lfloor S \lambda_{\mathrm{num}}^2 / \lambda_{\mathrm{den}}^2 \rfloor$, $\beta_k = \eta(F_k)$ for $k = 3 \dots 14$, and $\beta_\star = \eta(\sum_{p=15}^{18} F_p)$.
   - With $b_{\ge m, i} := \max(0, w_{\mathrm{stage}, i} - \sum_{j=4}^{m-1} F^{\mathrm{hi}}_{j,i}(q_1))$ (using `fresh_q1.F_hi` for $4 \le j \le 17$; $b_{\ge 4} = w_{\mathrm{stage}}$), compute:
     $$\mathrm{ext}_{\mathrm{lo}} := \left\lfloor \frac{\beta_1 [V_{18}, F_4]_{\mathrm{lo}}}{S} \right\rfloor + 2 \sum_{k=1}^{14} \left\lfloor \frac{\beta_k [V_{18}, b_{\ge 4+k}]_{\mathrm{lo}}}{S} \right\rfloor + \left\lfloor \frac{\beta_\star [V_{18}, b_{\ge 18}]_{\mathrm{lo}}}{S} \right\rfloor.$$

7. **Stage-500 strict renewal surplus & headline inequality:**
   $$S^2 r_{\mathrm{den}}^k < (m_{\mathrm{lo}} + \mathrm{ext}_{\mathrm{lo}} + \mathrm{corr}_{\mathrm{lo}}) S r_{\mathrm{den}}^k + (r_{\mathrm{den}}^k - r_{\mathrm{num}}^k) f z_{\mathrm{lo}},$$
   and $2^{64} \cdot 10^8 > 263332443 \cdot q_2$.

---

## 4. Exact Expected Intermediate Values

| Quantity | Exact Integer Value (scale $S = 2^{56}$) | Downward-Truncated Decimal / Note |
|---|---|---|
| `min_slack` ($\min_i (S V_{\mathrm{lo},i} + f KU_{\mathrm{lo},i} - f U_i)$) | `363950327460099` | $> 0$ across all 4,096 states |
| `m_lo` | `71497531071717491` | `0.992227564995...` |
| `z_lo` | `571834634457914` | `0.007935799718...` |
| `ext_lo` ($h = 1$ non-seam refilling) | `5526677542219` | `+0.000076698058...` |
| `corr_lo` (stage-500 resolvent lift) | `33943714786072` | `+0.000471063671...` |
| Combined stage-500 mass floor | — | `1.000000196118... > 1` |
| Exact $\mu_{\mathbb{Z}^2}$ lower bound | $2^{64} / 7005116370000000000$ | `2.633324430227... > 2.63332443` |

---

## 5. Local Workstation Replay for the Lean 4 Renewal Core

- **Toolchain:** `leanprover/lean4:v4.37.1` (zero Mathlib, zero external dependencies).
- **Measured workstation footprint:** **1.21 GB peak RSS**, **27.2 s** wall-clock (`63/63` build jobs, `0` errors, `0` warnings, `0` `sorry` in `Solution.lean`, `0` `native_decide`).
- **Scope:** Formally proves two-point convexity, rational-denominator floor soundness, all `4,097/4,097` analytic $w = 1$ checks (`4,096` $C_1(a,b)$ checks in `Challenge.lean` + $B_1$ check in `Verify.lean`), Sec 4.1(a)/(c) $\lambda$ checks, and the end-to-end rational-scaled finite-stage resolvent reduction (`C38aSAW.c38a_saw_lower_bound`) across all `4,096` states conditional on the explicit strip/kernel table hypotheses (see `README.md` for the two external bridges: combinatorial $\mathbb{Z}^2$ SAW/Kesten bridge and raw strip/kernel table soundness).
- **One-line replay & axiom audit:**
  ```bash
  lake build Challenge Solution && lake env lean AxiomAudit.lean
  ```
  `AxiomAudit.lean` enforces `#print axioms C38aSAW.c38a_saw_lower_bound` = `[propext, Classical.choice, Quot.sound]` via `#guard_msgs`.
