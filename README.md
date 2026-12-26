# Constant 38a — Square-Lattice SAW Connective Constant Renewal Core (`μ_{ℤ^2} > 2.63332443`)

Zero-Mathlib Lean 4.37.1 pure-kernel formalization (`decide +kernel`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) of the algebraic renewal,
two-point convexity, and constructive zero-`K_hi` finite-stage resolvent reduction core for
`teorth/optimizationproblems` Constant 38a, bundled with the complete standalone zero-float
Python certificate, tables, and provenance.

## Certified Result
- Exact dyadic lower bound: **`μ_{ℤ^2} > 2^64 / 7005116370000000000 = 2.633324430227... > 263332443 / 100000000 = 2.63332443`**
- Strictly beats `[Tir2026-38a-v2]` (`2^64 / 7005132100000000000 = 2.633318517107...`, unrefereed)
  by `+5.913 × 10⁻⁶`, and verified `[Num2026]` (`2.6273856`, Numaro, 2026).
- Combines:
  1. Two-point power-series convexity between `[Son2026-38a]` (`01008c85`) `q0` upper enclosures and `[Tir2026-38a-v2]` `q1` lower enclosures,
  2. Exact `bc_18_hi` at `q1 = 7005132500000000000` via Sonny's unmodified zero-float C++17 `strip_bc_exact.cpp` engine (`certificate/bc_18_hi_q1.txt`, `certificate/bc18_hi_q1.json`), yielding exact `F_hi[18]`,
  3. **Rational-scaled constructive zero-`K_hi` finite-stage resolvent correction with slack lift** (`k = 500`, `L = 250 ≥ 2`, `corr_lo = 33943714786072`), requiring zero upper bound on `K` and zero spectral-radius assumption,
  4. Tightened exact `h = 1` non-seam refilling (`λ = 16313/100000`, `ext_lo = 5526677542219`).
- Certificate SHA-256 (`certificate/cert_38a.json`): `4eaa2bf24366667c877c0b250cb18ac4560c3cf1a66c2da43979431670c8bf9e`
- Standalone zero-float verifier SHA-256 (`certificate/verify_38a.py`): `3dd7adf75bb94c1788df73067cede6446e11454dc6f3728cb8840297fa8e0b00`

## Scope & Verification Boundary
- **Proved in Lean 4.37.1 pure kernel (`Solution.lean`, zero `sorry`, zero `native_decide`):**
  1. Two-point power-series convexity and rational-denominator floor soundness.
  2. Decoupled-width and `h = 1` non-seam disjointness inequalities.
  3. All `4,097/4,097` exact analytic `w = 1` cross-checks at `q1`, Sec 4.1(a)/(c) non-seam `λ` checks, and strict headline inequalities beating `[Tir2026-38a-v2]`.
  4. End-to-end compositional stage-`500` renewal surplus theorem instantiating `finite_stage_resolvent_correction` (for arbitrary rational-scaled operators `K / D`, `D > 0`) across all `4,096` states to conclude strict combined renewal mass `(m + ext) + [b_500, H] > 1`.
- **External to Lean (two explicit bridges):**
  1. Combinatorial `ℤ^2` SAW/bridge definitions and Kesten concatenation lifting finite-set renewal mass `> 1` at `q_new / 2^64` to `μ_{ℤ^2} > 2^64 / q_new`.
  2. Soundness of the precomputed strip/kernel interval tables bundled in `certificate/` (see `certificate/PROVENANCE.md`), independently checked by `certificate/verify_38a.py` (`python -B -O -W error`, `12/12` tamper controls, `0` AST violations).

## Independent Replay
```sh
# 1. Pure-kernel Lean 4.37.1 build + #guard_msgs axiom check
lake build

# 2. Standalone zero-float exact-integer verification (< 1 s, Python 3 stdlib only)
python3 -B -O -W error certificate/verify_38a.py certificate/cert_38a.json
```
