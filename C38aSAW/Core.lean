module

/-!
# C38aSAW.Core: Rational-Scaled Algebraic Renewal, Two-Point Convexity, and Constructive Zero-K_hi Resolvent Proofs

Zero-Mathlib Lean 4.37.1 algebraic core for `teorth/optimizationproblems` Constant 38a
(Square-lattice self-avoiding walk connective constant `μ_{ℤ^2}`):

1. **Exact Power-Series Two-Point Convexity (`power_series_two_point_convexity`, `two_point_floor_sound`)**:
   Proves unconditionally for every finite nonnegative-coefficient polynomial/power-series
   truncation `g(q) = ∑ a_n * q^n` and `0 ≤ q2 ≤ q1 ≤ q0` that
   `(q0 - q1) * (g q1 - g q2) ≤ (q1 - q2) * (g q0 - g q1)`, and for any positive rational
   denominator `den > 0` that the exact integer floor
   `((q0 - q2) * g1_lo - (q1 - q2) * g0_hi) / (q0 - q1)` is a rigorous lower bound for `g2_num / den`.
2. **Rational-Scaled Constructive Zero-`K_hi` Finite-Stage Resolvent Correction with Slack Lift
   (`SeamOperator`, `bNum_lower_with_slack`, `bNum_slack_lift`, `finite_stage_resolvent_correction`)**:
   For ANY nonnegative self-adjoint rational linear operator `K_real = op.K / op.D` with arbitrary
   positive integer denominator `op.D > 0` (covering contracting rational SAW seam operators where
   `K_real U < U`), proves by pure finite induction from `op.D * (w + e) ≤ op.D * V + op.K w`,
   `(q - p) * w ≤ q * V`, and the exact last-seam identity `op.D * (H + F) = op.D * V + op.K F`
   that for every finite stage `k = r + L + 1` with `L ≥ 2` and `r ≥ 0`:
   `op.D ^ k * ((q ^ k - p ^ k) * [w, H] + (q ^ (r + 1) - p ^ (r + 1)) * [e, rem]) ≤ q ^ k * [bNum op V k, H]`
   where `rem i = max 0 ((q ^ L - p ^ L) * w i + q * (q ^ (L - 1) - p ^ (L - 1)) * e i - q ^ L * F_hi i)`,
   with ZERO upper bound on `K` and ZERO spectral-radius assumption.
3. **End-to-End Compositional Renewal Reduction (`renewal_surplus_from_tables`)**:
   Instantiates `finite_stage_resolvent_correction` directly on verified concrete certificate
   vectors `(U_c, V_c, KU_c, F_hi_c)` and external rational-table enclosures (scaled by arbitrary
   `M_ext > 0`), proving strict stage-`k` combined renewal mass `(m + ext) + [b_k, H] > 1`.
4. **Decoupled-Width & Non-Seam Disjointness + Verified Binary Exponentiation (`powIntFuel_eq_pow`)**.
-/

@[expose] public section

namespace C38aSAW

private theorem mul_ediv_le_self {a b : Int} (hb : 0 < b) : b * (a / b) ≤ a := by
  have hm := Int.emod_add_mul_ediv a b
  have hr : 0 ≤ a % b := Int.emod_nonneg a (by omega)
  omega

private theorem ediv_mul_le_self {a b : Int} (hb : 0 < b) : (a / b) * b ≤ a := by
  rw [Int.mul_comm]
  exact mul_ediv_le_self hb

/-! ## 1. Power-Series Two-Point Convexity (Exact Integer & Rational-Denominator Proof) -/

/-- Exact telescoping identity `(a - b) * ∑_{j < n} a^j * b^(n-1-j) = a^n - b^n`. -/
def geomSum (a b : Int) : Nat → Int
  | 0 => 0
  | n + 1 => a ^ n + b * geomSum a b n

theorem geomSum_mul_sub (a b : Int) : ∀ n : Nat, (a - b) * geomSum a b n = a ^ n - b ^ n
  | 0 => by simp [geomSum]
  | n + 1 => by
    have ih := geomSum_mul_sub a b n
    simp only [geomSum]
    have hpow : a ^ (n + 1) = a * a ^ n := by rw [Int.pow_succ, Int.mul_comm]
    have hpowb : b ^ (n + 1) = b * b ^ n := by rw [Int.pow_succ, Int.mul_comm]
    calc
      (a - b) * (a ^ n + b * geomSum a b n)
          = (a - b) * a ^ n + b * ((a - b) * geomSum a b n) := by
              rw [Int.mul_add]; congr 1; ac_rfl
      _ = (a - b) * a ^ n + b * (a ^ n - b ^ n) := by rw [ih]
      _ = a * a ^ n - b * b ^ n := by rw [Int.sub_mul, Int.mul_sub]; omega
      _ = a ^ (n + 1) - b ^ (n + 1) := by rw [← hpow, ← hpowb]

private theorem int_pow_nonneg {x : Int} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ x ^ n
  | 0 => by simp
  | n + 1 => by rw [Int.pow_succ]; exact Int.mul_nonneg (int_pow_nonneg hx n) hx

theorem int_pow_pos {x : Int} (hx : 0 < x) : ∀ n : Nat, 0 < x ^ n
  | 0 => by simp
  | n + 1 => by rw [Int.pow_succ]; exact Int.mul_pos (int_pow_pos hx n) hx

private theorem int_pow_le_pow {x y : Int} (hx : 0 ≤ x) (hxy : x ≤ y) : ∀ n : Nat, x ^ n ≤ y ^ n
  | 0 => by simp
  | n + 1 => by
    have hy : 0 ≤ y := Int.le_trans hx hxy
    have ih := int_pow_le_pow hx hxy n
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.le_trans
      (Int.mul_le_mul_of_nonneg_right ih hx)
      (Int.mul_le_mul_of_nonneg_left hxy (int_pow_nonneg hy n))

theorem geomSum_mono {q2 q1 q0 : Int} (hq2 : 0 ≤ q2) (h21 : q2 ≤ q1) (h10 : q1 ≤ q0) :
    ∀ n : Nat, geomSum q1 q2 n ≤ geomSum q0 q1 n
  | 0 => by simp [geomSum]
  | n + 1 => by
    have hq1 : 0 ≤ q1 := Int.le_trans hq2 h21
    have ih := geomSum_mono hq2 h21 h10 n
    have hpow : q1 ^ n ≤ q0 ^ n := int_pow_le_pow hq1 h10 n
    have hg0 : 0 ≤ geomSum q1 q2 n := by
      clear ih hpow
      induction n with
      | zero => simp [geomSum]
      | succ k ihk =>
        simp only [geomSum]
        exact Int.add_nonneg (int_pow_nonneg hq1 k) (Int.mul_nonneg hq2 ihk)
    have hmul1 : q2 * geomSum q1 q2 n ≤ q1 * geomSum q1 q2 n :=
      Int.mul_le_mul_of_nonneg_right h21 hg0
    have hmul2 : q1 * geomSum q1 q2 n ≤ q1 * geomSum q0 q1 n :=
      Int.mul_le_mul_of_nonneg_left ih hq1
    simp only [geomSum]
    exact Int.add_le_add hpow (Int.le_trans hmul1 hmul2)

/-- Convexity secant inequality for every monomial `x ↦ x^n` on `0 ≤ q2 ≤ q1 ≤ q0`. -/
theorem monomial_convexity {q2 q1 q0 : Int} (hq2 : 0 ≤ q2) (h21 : q2 ≤ q1) (h10 : q1 ≤ q0)
    (n : Nat) :
    (q0 - q1) * (q1 ^ n - q2 ^ n) ≤ (q1 - q2) * (q0 ^ n - q1 ^ n) := by
  have hd1 : 0 ≤ q0 - q1 := Int.sub_nonneg.mpr h10
  have hd2 : 0 ≤ q1 - q2 := Int.sub_nonneg.mpr h21
  have hgm := geomSum_mono hq2 h21 h10 n
  have hmul := Int.mul_le_mul_of_nonneg_left hgm (Int.mul_nonneg hd1 hd2)
  have hl : (q0 - q1) * (q1 - q2) * geomSum q1 q2 n = (q0 - q1) * (q1 ^ n - q2 ^ n) := by
    rw [Int.mul_assoc, geomSum_mul_sub]
  have hr : (q0 - q1) * (q1 - q2) * geomSum q0 q1 n = (q1 - q2) * (q0 ^ n - q1 ^ n) := by
    rw [Int.mul_comm (q0 - q1) (q1 - q2), Int.mul_assoc, geomSum_mul_sub]
  rw [← hl, ← hr]
  exact hmul

/-- Nonnegative-coefficient polynomial evaluation. -/
def evalPoly (coeffs : List Nat) (x : Int) : Int :=
  (coeffs.zipIdx).foldl (fun acc (c, n) => acc + (c : Int) * x ^ n) 0

private theorem foldl_poly_convex {q2 q1 q0 : Int} (hq2 : 0 ≤ q2) (h21 : q2 ≤ q1) (h10 : q1 ≤ q0)
    (l : List (Nat × Nat)) (acc2 acc1 acc0 : Int)
    (hacc : (q0 - q1) * (acc1 - acc2) ≤ (q1 - q2) * (acc0 - acc1)) :
    (q0 - q1) *
      (l.foldl (fun a p => a + (p.1 : Int) * q1 ^ p.2) acc1 -
       l.foldl (fun a p => a + (p.1 : Int) * q2 ^ p.2) acc2) ≤
    (q1 - q2) *
      (l.foldl (fun a p => a + (p.1 : Int) * q0 ^ p.2) acc0 -
       l.foldl (fun a p => a + (p.1 : Int) * q1 ^ p.2) acc1) := by
  induction l generalizing acc2 acc1 acc0 with
  | nil => exact hacc
  | cons hd tl ih =>
    apply ih
    have hm := monomial_convexity hq2 h21 h10 hd.2
    have hc : (0 : Int) ≤ (hd.1 : Int) := Int.natCast_nonneg hd.1
    have hcm := Int.mul_le_mul_of_nonneg_left hm hc
    have hl : (q0 - q1) * ((acc1 + (hd.1 : Int) * q1 ^ hd.2) - (acc2 + (hd.1 : Int) * q2 ^ hd.2)) =
        (q0 - q1) * (acc1 - acc2) + (hd.1 : Int) * ((q0 - q1) * (q1 ^ hd.2 - q2 ^ hd.2)) := by
      have h1 : (acc1 + (hd.1 : Int) * q1 ^ hd.2) - (acc2 + (hd.1 : Int) * q2 ^ hd.2) =
          (acc1 - acc2) + (hd.1 : Int) * (q1 ^ hd.2 - q2 ^ hd.2) := by
        rw [Int.mul_sub]; omega
      rw [h1, Int.mul_add]; congr 1; ac_rfl
    have hr : (q1 - q2) * ((acc0 + (hd.1 : Int) * q0 ^ hd.2) - (acc1 + (hd.1 : Int) * q1 ^ hd.2)) =
        (q1 - q2) * (acc0 - acc1) + (hd.1 : Int) * ((q1 - q2) * (q0 ^ hd.2 - q1 ^ hd.2)) := by
      have h1 : (acc0 + (hd.1 : Int) * q0 ^ hd.2) - (acc1 + (hd.1 : Int) * q1 ^ hd.2) =
          (acc0 - acc1) + (hd.1 : Int) * (q0 ^ hd.2 - q1 ^ hd.2) := by
        rw [Int.mul_sub]; omega
      rw [h1, Int.mul_add]; congr 1; ac_rfl
    rw [hl, hr]
    exact Int.add_le_add hacc hcm

/-- Every finite nonnegative-coefficient power-series truncation satisfies the two-point secant
convexity inequality on `0 ≤ q2 ≤ q1 ≤ q0`. -/
theorem power_series_two_point_convexity (coeffs : List Nat)
    {q2 q1 q0 : Int} (hq2 : 0 ≤ q2) (h21 : q2 ≤ q1) (h10 : q1 ≤ q0) :
    (q0 - q1) * (evalPoly coeffs q1 - evalPoly coeffs q2) ≤
    (q1 - q2) * (evalPoly coeffs q0 - evalPoly coeffs q1) := by
  unfold evalPoly
  exact foldl_poly_convex hq2 h21 h10 coeffs.zipIdx 0 0 0 (by simp)

/-- Soundness of exact integer-floor two-point convexity transport for arbitrary rational
values `g2_num / den`, `g1_num / den`, `g0_num / den` (`0 < den`). -/
theorem two_point_floor_sound {q2 q1 q0 den g2_num g1_num g0_num g1_lo g0_hi : Int}
    (hden : 0 < den) (h21 : q2 ≤ q1) (h10 : q1 < q0)
    (hconv : (q0 - q1) * (g1_num - g2_num) ≤ (q1 - q2) * (g0_num - g1_num))
    (hlo : g1_lo * den ≤ g1_num) (hhi : g0_num ≤ g0_hi * den) :
    ((q0 - q2) * g1_lo - (q1 - q2) * g0_hi) / (q0 - q1) * den ≤ g2_num := by
  have hd_pos : 0 < q0 - q1 := by omega
  have htot_nn : 0 ≤ q0 - q2 := by omega
  have hstep_nn : 0 ≤ q1 - q2 := by omega
  have hnum_le : ((q0 - q2) * g1_lo - (q1 - q2) * g0_hi) * den ≤ (q0 - q1) * g2_num := by
    have h1 := Int.mul_le_mul_of_nonneg_left hlo htot_nn
    have h2 := Int.mul_le_mul_of_nonneg_left hhi hstep_nn
    have h3 : (q0 - q2) * g1_num - (q1 - q2) * g0_num ≤ (q0 - q1) * g2_num := by
      have hid1 : (q0 - q1) * (g1_num - g2_num) = (q0 - q1) * g1_num - (q0 - q1) * g2_num := Int.mul_sub ..
      have hid2 : (q1 - q2) * (g0_num - g1_num) = (q1 - q2) * g0_num - (q1 - q2) * g1_num := Int.mul_sub ..
      have hid3 : (q0 - q2) * g1_num = (q0 - q1) * g1_num + (q1 - q2) * g1_num := by
        rw [← Int.add_mul]; congr 1; omega
      omega
    rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
    omega
  have hdiv : ((q0 - q2) * g1_lo - (q1 - q2) * g0_hi) / (q0 - q1) * (q0 - q1) ≤
      (q0 - q2) * g1_lo - (q1 - q2) * g0_hi := ediv_mul_le_self hd_pos
  have hcomb := Int.le_trans (Int.mul_le_mul_of_nonneg_right hdiv (Int.le_of_lt hden)) hnum_le
  have hre : ((q0 - q2) * g1_lo - (q1 - q2) * g0_hi) / (q0 - q1) * (q0 - q1) * den =
      (q0 - q1) * (((q0 - q2) * g1_lo - (q1 - q2) * g0_hi) / (q0 - q1) * den) := by ac_rfl
  rw [hre] at hcomb
  exact Int.le_of_mul_le_mul_left hcomb hd_pos

/-! ## 2. Structural Binary Exponentiation Soundness -/

/-- Structural-fuel binary exponentiation (reduces cleanly inside `decide +kernel`). -/
def powIntFuel (base : Int) : Nat → Nat → Int
  | 0, _ => 1
  | _, 0 => 1
  | fuel + 1, e =>
    let half := powIntFuel base fuel (e / 2)
    if e % 2 == 0 then half * half else base * half * half

def powInt (base : Int) (exp : Nat) : Int :=
  powIntFuel base 16 exp

theorem powIntFuel_eq_pow (base : Int) :
    ∀ (fuel e : Nat), e < 2 ^ fuel → powIntFuel base fuel e = base ^ e
  | 0, e, he => by
    have : e = 0 := by omega
    subst this; simp [powIntFuel]
  | fuel + 1, 0, _ => by simp [powIntFuel]
  | fuel + 1, e + 1, he => by
    have hlt : (e + 1) / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ 2 fuel
      omega
    have ih := powIntFuel_eq_pow base fuel ((e + 1) / 2) hlt
    simp only [powIntFuel, ih]
    by_cases heven : (e + 1) % 2 = 0
    · simp only [heven, beq_self_eq_true, ↓reduceIte]
      rw [← Int.pow_add]
      congr 1; omega
    · have hne : ((e + 1) % 2 == 0) = false := beq_false_of_ne heven
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [Int.mul_assoc, ← Int.pow_add, ← Int.pow_succ']
      congr 1; omega

theorem powInt_eq_pow (base : Int) {e : Nat} (he : e < 65536) :
    powInt base e = base ^ e :=
  powIntFuel_eq_pow base 16 e he

/-! ## 3. Rational-Scaled Constructive Zero-`K_hi` Finite-Stage Resolvent Correction -/

/-- Rational-scaled `N`-state seam operator: represents a nonnegative self-adjoint rational
linear operator `K_real = (1 / D) * K` with arbitrary positive integer common denominator `D > 0`
(covering contracting rational SAW seam operators where `K_real U < U`). -/
structure SeamOperator (N : Nat) where
  D : Int
  D_pos : 0 < D
  K : (Fin N → Int) → (Fin N → Int)
  pair : (Fin N → Int) → (Fin N → Int) → Int
  K_add : ∀ u v i, K (fun j => u j + v j) i = K u i + K v i
  K_smul : ∀ (c : Int) u i, K (fun j => c * u j) i = c * K u i
  K_mono : ∀ u v, (∀ i, u i ≤ v i) → ∀ i, K u i ≤ K v i
  K_zero : ∀ i, K (fun _ => 0) i = 0
  pair_add_left : ∀ u v w, pair (fun j => u j + v j) w = pair u w + pair v w
  pair_add_right : ∀ u v w, pair u (fun j => v j + w j) = pair u v + pair u w
  pair_smul_left : ∀ (c : Int) u v, pair (fun j => c * u j) v = c * pair u v
  pair_smul_right : ∀ (c : Int) u v, pair u (fun j => c * v j) = c * pair u v
  pair_mono_left : ∀ u v w, (∀ i, 0 ≤ w i) → (∀ i, u i ≤ v i) → pair u w ≤ pair v w
  pair_mono_right : ∀ u v w, (∀ i, 0 ≤ u i) → (∀ i, v i ≤ w i) → pair u v ≤ pair u w
  pair_self_adj : ∀ u v, pair (K u) v = pair u (K v)

def vecLe {N : Nat} (u v : Fin N → Int) : Prop := ∀ i, u i ≤ v i
def vecNonneg {N : Nat} (u : Fin N → Int) : Prop := ∀ i, 0 ≤ u i

def kPow {N : Nat} (op : SeamOperator N) : Nat → (Fin N → Int) → (Fin N → Int)
  | 0, u => u
  | m + 1, u => op.K (kPow op m u)

/-- Cleared-denominator finite-stage seam-chain vector `bNum op V k = D^k * b_k`. -/
def bNum {N : Nat} (op : SeamOperator N) (V : Fin N → Int) : Nat → (Fin N → Int)
  | 0 => fun _ => 0
  | k + 1 => fun i => op.D ^ (k + 1) * V i + op.K (bNum op V k) i

/-- Cleared-denominator finite geometric sum `kSumD op u L = D^L * ∑_{m=0}^{L-1} (K / D)^m u`. -/
def kSumD {N : Nat} (op : SeamOperator N) (u : Fin N → Int) : Nat → (Fin N → Int)
  | 0 => fun _ => 0
  | L + 1 => fun i => op.D ^ (L + 1) * u i + op.K (kSumD op u L) i

/-- Cleared-denominator weighted slack series (scaled by `D^(k+1)`). -/
def slackSeriesD {N : Nat} (op : SeamOperator N) (p q : Int) (e : Fin N → Int) :
    Nat → (Fin N → Int)
  | 0 => fun _ => 0
  | k + 1 =>
    fun i =>
      op.D ^ (k + 2) * q * (q ^ (k + 1) - p ^ (k + 1)) * e i + q * op.K (slackSeriesD op p q e k) i

theorem kPow_nonneg {N : Nat} (op : SeamOperator N) {u : Fin N → Int} (hu : vecNonneg u) :
    ∀ m, vecNonneg (kPow op m u)
  | 0 => hu
  | m + 1 => fun i => by
    change 0 ≤ op.K (kPow op m u) i
    have h0 := op.K_zero i
    have hm := op.K_mono (fun _ => 0) (kPow op m u) (kPow_nonneg op hu m) i
    omega

theorem kSumD_nonneg {N : Nat} (op : SeamOperator N) {u : Fin N → Int} (hu : vecNonneg u) :
    ∀ L, vecNonneg (kSumD op u L)
  | 0 => fun _ => Int.le_refl 0
  | L + 1 => fun i => by
    change 0 ≤ op.D ^ (L + 1) * u i + op.K (kSumD op u L) i
    have hD : 0 ≤ op.D ^ (L + 1) := Int.le_of_lt (int_pow_pos op.D_pos (L + 1))
    have h0 := op.K_zero i
    have hm := op.K_mono (fun _ => 0) (kSumD op u L) (kSumD_nonneg op hu L) i
    exact Int.add_nonneg (Int.mul_nonneg hD (hu i)) (by omega)

theorem bNum_smul {N : Nat} (op : SeamOperator N) (c : Int) (V : Fin N → Int) :
    ∀ k i, bNum op (fun j => c * V j) k i = c * bNum op V k i
  | 0, _ => by simp [bNum]
  | k + 1, i => by
    change op.D ^ (k + 1) * (c * V i) + op.K (bNum op (fun j => c * V j) k) i =
      c * (op.D ^ (k + 1) * V i + op.K (bNum op V k) i)
    have hfun : bNum op (fun j => c * V j) k = fun j => c * bNum op V k j := by
      funext j; exact bNum_smul op c V k j
    rw [hfun, op.K_smul, Int.mul_add]
    congr 1; ac_rfl

theorem pair_kSumD_self_adj {N : Nat} (op : SeamOperator N) (u v : Fin N → Int) :
    ∀ L, op.pair (kSumD op u L) v = op.pair u (kSumD op v L)
  | 0 => by
    have hz1 : op.pair (fun _ => 0) v = 0 := by
      have h := op.pair_smul_left 0 (fun _ => 0) v
      have hfn : (fun _ : Fin N => (0 : Int) * 0) = (fun _ => 0) := by funext _; rfl
      rw [hfn, Int.zero_mul] at h; exact h
    have hz2 : op.pair u (fun _ => 0) = 0 := by
      have h := op.pair_smul_right 0 u (fun _ => 0)
      have hfn : (fun _ : Fin N => (0 : Int) * 0) = (fun _ => 0) := by funext _; rfl
      rw [hfn, Int.zero_mul] at h; exact h
    exact hz1.trans hz2.symm
  | L + 1 => by
    have hK_comm : ∀ m (x : Fin N → Int), op.K (kSumD op x m) = kSumD op (op.K x) m := by
      intro m
      induction m with
      | zero => intro x; funext i; exact op.K_zero i
      | succ s ihs =>
        intro x; funext i
        change op.K (fun j => op.D ^ (s + 1) * x j + op.K (kSumD op x s) j) i =
          op.D ^ (s + 1) * op.K x i + op.K (kSumD op (op.K x) s) i
        rw [op.K_add, op.K_smul, ihs x]
    change op.pair (fun j => op.D ^ (L + 1) * u j + op.K (kSumD op u L) j) v =
      op.pair u (fun j => op.D ^ (L + 1) * v j + op.K (kSumD op v L) j)
    rw [op.pair_add_left, op.pair_add_right, op.pair_smul_left, op.pair_smul_right,
        op.pair_self_adj, pair_kSumD_self_adj op u (op.K v) L, hK_comm L v]

/-- **Core Constructive Zero-`K_hi` Finite-Stage Induction (Rational-Scaled Operator `K / D`)**. -/
theorem bNum_lower_with_slack {N : Nat} (op : SeamOperator N)
    {p q : Int} (hp : 0 ≤ p) (hpq : p ≤ q)
    {V w e : Fin N → Int}
    (hsub : ∀ i, op.D * (w i + e i) ≤ op.D * V i + op.K w i)
    (hcon : ∀ i, (q - p) * w i ≤ q * V i) :
    ∀ k : Nat, ∀ i : Fin N,
      op.D ^ (k + 1) * (q ^ (k + 1) - p ^ (k + 1)) * w i + slackSeriesD op p q e k i ≤
        q ^ (k + 1) * bNum op V (k + 1) i
  | 0, i => by
    simp only [Nat.zero_add, Int.pow_one, slackSeriesD, bNum, op.K_zero, Int.add_zero]
    have h1 := Int.mul_le_mul_of_nonneg_left (hcon i) (Int.le_of_lt op.D_pos)
    have hl : op.D * ((q - p) * w i) = op.D * (q - p) * w i := by ac_rfl
    have hr : op.D * (q * V i) = q * (op.D * V i) := by ac_rfl
    rw [hl, hr] at h1
    exact h1
  | k + 1, i => by
    have hq : 0 ≤ q := Int.le_trans hp hpq
    have hDk1_nn : 0 ≤ op.D ^ (k + 1) := Int.le_of_lt (int_pow_pos op.D_pos (k + 1))
    have hDk2_nn : 0 ≤ op.D ^ (k + 2) := Int.le_of_lt (int_pow_pos op.D_pos (k + 2))
    have hdiff_nn : 0 ≤ q ^ (k + 1) - p ^ (k + 1) := Int.sub_nonneg.mpr (int_pow_le_pow hp hpq (k + 1))
    have hpk_nn : 0 ≤ p ^ (k + 1) := int_pow_nonneg hp (k + 1)
    have ih := bNum_lower_with_slack op hp hpq hsub hcon k
    have hK_ih :
        op.K (fun j => op.D ^ (k + 1) * (q ^ (k + 1) - p ^ (k + 1)) * w j + slackSeriesD op p q e k j) i ≤
        op.K (fun j => q ^ (k + 1) * bNum op V (k + 1) j) i :=
      op.K_mono _ _ ih i
    rw [op.K_add, op.K_smul, op.K_smul] at hK_ih
    have hqK := Int.mul_le_mul_of_nonneg_left hK_ih hq
    have hcon_p := Int.mul_le_mul_of_nonneg_left (hcon i) (Int.mul_nonneg hDk2_nn hpk_nn)
    have hsub_d := Int.mul_le_mul_of_nonneg_left (hsub i)
      (Int.mul_nonneg hDk1_nn (Int.mul_nonneg hq hdiff_nn))
    have hpow_q : q ^ (k + 2) = q * q ^ (k + 1) := by rw [Int.pow_succ, Int.mul_comm]
    have hpow_p : p ^ (k + 2) = p * p ^ (k + 1) := by rw [Int.pow_succ, Int.mul_comm]
    have hpow_D : op.D ^ (k + 2) = op.D ^ (k + 1) * op.D := Int.pow_succ op.D (k + 1)
    change op.D ^ (k + 2) * (q ^ (k + 2) - p ^ (k + 2)) * w i +
        (op.D ^ (k + 2) * q * (q ^ (k + 1) - p ^ (k + 1)) * e i + q * op.K (slackSeriesD op p q e k) i) ≤
        q ^ (k + 2) * (op.D ^ (k + 2) * V i + op.K (bNum op V (k + 1)) i)
    have hlhs :
        op.D ^ (k + 2) * (q ^ (k + 2) - p ^ (k + 2)) * w i +
        op.D ^ (k + 2) * q * (q ^ (k + 1) - p ^ (k + 1)) * e i =
        op.D ^ (k + 2) * p ^ (k + 1) * ((q - p) * w i) +
        op.D ^ (k + 1) * (q * (q ^ (k + 1) - p ^ (k + 1))) * (op.D * (w i + e i)) := by
      have hA : op.D ^ (k + 1) * (q * (q ^ (k + 1) - p ^ (k + 1))) * (op.D * (w i + e i)) =
          op.D ^ (k + 2) * (q * (q ^ (k + 1) - p ^ (k + 1)) * (w i + e i)) := by rw [hpow_D]; ac_rfl
      have hB : op.D ^ (k + 2) * p ^ (k + 1) * ((q - p) * w i) =
          op.D ^ (k + 2) * (p ^ (k + 1) * ((q - p) * w i)) := by ac_rfl
      have hC : op.D ^ (k + 2) * (q ^ (k + 2) - p ^ (k + 2)) * w i +
          op.D ^ (k + 2) * q * (q ^ (k + 1) - p ^ (k + 1)) * e i =
          op.D ^ (k + 2) * ((q ^ (k + 2) - p ^ (k + 2)) * w i + q * (q ^ (k + 1) - p ^ (k + 1)) * e i) := by
        rw [Int.mul_add]; congr 1 <;> ac_rfl
      rw [hA, hB, hC, ← Int.mul_add]
      congr 1
      rw [hpow_q, hpow_p, Int.sub_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub,
          Int.sub_mul, Int.sub_mul]
      have ha : q * (q ^ (k + 1) * w i) = q * q ^ (k + 1) * w i := by ac_rfl
      have hb : p ^ (k + 1) * (q * w i) = q * p ^ (k + 1) * w i := by ac_rfl
      have hc : p ^ (k + 1) * (p * w i) = p * p ^ (k + 1) * w i := by ac_rfl
      omega
    have hrhs_v :
        q ^ (k + 2) * (op.D ^ (k + 2) * V i) =
        op.D ^ (k + 2) * p ^ (k + 1) * (q * V i) +
        op.D ^ (k + 1) * (q * (q ^ (k + 1) - p ^ (k + 1))) * (op.D * V i) := by
      have hA : op.D ^ (k + 1) * (q * (q ^ (k + 1) - p ^ (k + 1))) * (op.D * V i) =
          op.D ^ (k + 2) * (q * (q ^ (k + 1) - p ^ (k + 1)) * V i) := by rw [hpow_D]; ac_rfl
      have hB : op.D ^ (k + 2) * p ^ (k + 1) * (q * V i) =
          op.D ^ (k + 2) * (p ^ (k + 1) * (q * V i)) := by ac_rfl
      have hC : q ^ (k + 2) * (op.D ^ (k + 2) * V i) = op.D ^ (k + 2) * (q ^ (k + 2) * V i) := by ac_rfl
      rw [hA, hB, hC, ← Int.mul_add]
      congr 1
      rw [hpow_q, Int.mul_sub, Int.sub_mul]
      have h1 : p ^ (k + 1) * (q * V i) = q * p ^ (k + 1) * V i := by ac_rfl
      omega
    have hsub_split :
        op.D ^ (k + 1) * (q * (q ^ (k + 1) - p ^ (k + 1))) * (op.D * V i + op.K w i) =
        op.D ^ (k + 1) * (q * (q ^ (k + 1) - p ^ (k + 1))) * (op.D * V i) +
        q * (op.D ^ (k + 1) * (q ^ (k + 1) - p ^ (k + 1)) * op.K w i) := by
      rw [Int.mul_add]; congr 1; ac_rfl
    have hmul_sum :
        q ^ (k + 2) * (op.D ^ (k + 2) * V i + op.K (bNum op V (k + 1)) i) =
        q ^ (k + 2) * (op.D ^ (k + 2) * V i) + q * (q ^ (k + 1) * op.K (bNum op V (k + 1)) i) := by
      rw [Int.mul_add, hpow_q]; congr 1; ac_rfl
    rw [hmul_sum, hrhs_v]
    have h1 := Int.add_le_add hcon_p hsub_d
    rw [hsub_split] at h1
    rw [Int.mul_add] at hqK
    omega

theorem slackSeriesD_nonneg {N : Nat} (op : SeamOperator N)
    {p q : Int} (hp : 0 ≤ p) (hpq : p ≤ q)
    {e : Fin N → Int} (he : vecNonneg e) :
    ∀ r, vecNonneg (slackSeriesD op p q e r)
  | 0 => fun _ => Int.le_refl 0
  | s + 1 => fun j => by
    have hq : 0 ≤ q := Int.le_trans hp hpq
    have hD : 0 ≤ op.D ^ (s + 2) := Int.le_of_lt (int_pow_pos op.D_pos (s + 2))
    have hdiff : 0 ≤ q ^ (s + 1) - p ^ (s + 1) := Int.sub_nonneg.mpr (int_pow_le_pow hp hpq (s + 1))
    have h0 := op.K_zero j
    have hm := op.K_mono (fun _ => 0) _ (slackSeriesD_nonneg op hp hpq he s) j
    exact Int.add_nonneg
      (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hD hq) hdiff) (he j))
      (Int.mul_nonneg hq (by omega))

/-- Corollary 1 (Rational-scaled finite-stage slack lift). -/
theorem bNum_slack_lift {N : Nat} (op : SeamOperator N)
    {p q : Int} (hp : 0 ≤ p) (hpq : p ≤ q)
    {V w e : Fin N → Int} (he : vecNonneg e)
    (hsub : ∀ i, op.D * (w i + e i) ≤ op.D * V i + op.K w i)
    (hcon : ∀ i, (q - p) * w i ≤ q * V i) (k : Nat) :
    ∀ i, op.D ^ (k + 2) * (q ^ (k + 2) - p ^ (k + 2)) * w i +
        op.D ^ (k + 2) * q * (q ^ (k + 1) - p ^ (k + 1)) * e i ≤
      q ^ (k + 2) * bNum op V (k + 2) i := by
  have hq : 0 ≤ q := Int.le_trans hp hpq
  intro i
  have hmain := bNum_lower_with_slack op hp hpq hsub hcon (k + 1) i
  have h0 := op.K_zero i
  have hm := op.K_mono (fun _ => 0) _ (slackSeriesD_nonneg op hp hpq he k) i
  have hqK_nn : 0 ≤ q * op.K (slackSeriesD op p q e k) i := Int.mul_nonneg hq (by omega)
  change op.D ^ (k + 2) * (q ^ (k + 2) - p ^ (k + 2)) * w i +
      (op.D ^ (k + 2) * q * (q ^ (k + 1) - p ^ (k + 1)) * e i + q * op.K (slackSeriesD op p q e k) i) ≤
      q ^ (k + 2) * bNum op V (k + 2) i at hmain
  omega

/-- Lower bound `slackSeriesD op p q e (r + L)` by `D^(r+1) * q^L * (q^(r+1) - p^(r+1)) * kSumD op e L`. -/
theorem slackSeriesD_ge_kSumD {N : Nat} (op : SeamOperator N)
    {p q : Int} (hp : 0 ≤ p) (hpq : p ≤ q)
    {e : Fin N → Int} (he : vecNonneg e) :
    ∀ (r L : Nat) (i : Fin N),
      op.D ^ (r + 1) * q ^ L * (q ^ (r + 1) - p ^ (r + 1)) * kSumD op e L i ≤
        slackSeriesD op p q e (r + L) i
  | r, 0, i => by
    simp only [Nat.add_zero, kSumD, Int.mul_zero]
    exact slackSeriesD_nonneg op hp hpq he r i
  | r, L + 1, i => by
    have hq : 0 ≤ q := Int.le_trans hp hpq
    have hD_rL2 : 0 ≤ op.D ^ (r + L + 2) := Int.le_of_lt (int_pow_pos op.D_pos (r + L + 2))
    have ih := slackSeriesD_ge_kSumD op hp hpq he r L
    have hrL : r + (L + 1) = (r + L) + 1 := by omega
    rw [hrL]
    change op.D ^ (r + 1) * q ^ (L + 1) * (q ^ (r + 1) - p ^ (r + 1)) *
        (op.D ^ (L + 1) * e i + op.K (kSumD op e L) i) ≤
      op.D ^ (r + L + 2) * q * (q ^ (r + L + 1) - p ^ (r + L + 1)) * e i +
      q * op.K (slackSeriesD op p q e (r + L)) i
    rw [Int.mul_add]
    have hcoeff : q ^ (L + 1) * (q ^ (r + 1) - p ^ (r + 1)) ≤ q * (q ^ (r + L + 1) - p ^ (r + L + 1)) := by
      have h1 : q ^ (L + 1) * q ^ (r + 1) = q * q ^ (r + L + 1) := by
        rw [← Int.pow_add, ← Int.pow_succ']; congr 1; omega
      have h2 : q * p ^ (r + L + 1) ≤ q ^ (L + 1) * p ^ (r + 1) := by
        have hpL : p ^ L ≤ q ^ L := int_pow_le_pow hp hpq L
        have hpr : 0 ≤ p ^ (r + 1) := int_pow_nonneg hp (r + 1)
        have hmul := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right hpL hpr) hq
        have hl : q * (p ^ L * p ^ (r + 1)) = q * p ^ (r + L + 1) := by
          rw [← Int.pow_add]; congr 2; omega
        have hr : q * (q ^ L * p ^ (r + 1)) = q ^ (L + 1) * p ^ (r + 1) := by
          rw [← Int.mul_assoc, ← Int.pow_succ']
        rw [← hl, ← hr]
        exact hmul
      rw [Int.mul_sub, Int.mul_sub, h1]
      omega
    have hterm1 :
        op.D ^ (r + 1) * q ^ (L + 1) * (q ^ (r + 1) - p ^ (r + 1)) * (op.D ^ (L + 1) * e i) ≤
        op.D ^ (r + L + 2) * q * (q ^ (r + L + 1) - p ^ (r + L + 1)) * e i := by
      have hDpow : op.D ^ (r + 1) * op.D ^ (L + 1) = op.D ^ (r + L + 2) := by
        rw [← Int.pow_add]; congr 1; omega
      have hl : op.D ^ (r + 1) * q ^ (L + 1) * (q ^ (r + 1) - p ^ (r + 1)) * (op.D ^ (L + 1) * e i) =
          op.D ^ (r + L + 2) * (q ^ (L + 1) * (q ^ (r + 1) - p ^ (r + 1))) * e i := by
        rw [← hDpow]; ac_rfl
      have hr : op.D ^ (r + L + 2) * q * (q ^ (r + L + 1) - p ^ (r + L + 1)) * e i =
          op.D ^ (r + L + 2) * (q * (q ^ (r + L + 1) - p ^ (r + L + 1))) * e i := by ac_rfl
      rw [hl, hr]
      exact Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left hcoeff hD_rL2) (he i)
    have hK_ih :
        op.K (fun j => op.D ^ (r + 1) * q ^ L * (q ^ (r + 1) - p ^ (r + 1)) * kSumD op e L j) i ≤
        op.K (slackSeriesD op p q e (r + L)) i :=
      op.K_mono _ _ ih i
    rw [op.K_smul] at hK_ih
    have hterm2 := Int.mul_le_mul_of_nonneg_left hK_ih hq
    have hpowL : q ^ (L + 1) = q * q ^ L := by rw [Int.pow_succ, Int.mul_comm]
    have hre : op.D ^ (r + 1) * q ^ (L + 1) * (q ^ (r + 1) - p ^ (r + 1)) * op.K (kSumD op e L) i =
        q * (op.D ^ (r + 1) * q ^ L * (q ^ (r + 1) - p ^ (r + 1)) * op.K (kSumD op e L) i) := by
      rw [hpowL]; ac_rfl
    rw [hre]
    exact Int.add_le_add hterm1 hterm2

/-- Exact telescoping identity from the rational-scaled last-seam equation `D*(H + F) = D*V + K F`. -/
theorem last_seam_telescope {N : Nat} (op : SeamOperator N)
    {V F H : Fin N → Int} (hlast : ∀ i, op.D * (H i + F i) = op.D * V i + op.K F i) :
    ∀ L i, kSumD op H L i + op.D ^ L * F i = bNum op V L i + kPow op L F i
  | 0, i => by simp [kSumD, bNum, kPow]
  | L + 1, i => by
    have ih := last_seam_telescope op hlast L
    have hK_eq :
        op.K (fun j => kSumD op H L j + op.D ^ L * F j) i =
        op.K (fun j => bNum op V L j + kPow op L F j) i := by
      congr 1; funext j; exact ih j
    rw [op.K_add, op.K_add, op.K_smul] at hK_eq
    have hpowD : op.D ^ (L + 1) = op.D ^ L * op.D := Int.pow_succ op.D L
    have hlast_L : op.D ^ (L + 1) * H i + op.D ^ (L + 1) * F i =
        op.D ^ (L + 1) * V i + op.D ^ L * op.K F i := by
      have h := congrArg (fun x => op.D ^ L * x) (hlast i)
      rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc, ← hpowD] at h
      rw [Int.mul_add, ← Int.mul_assoc, ← hpowD] at h
      exact h
    change (op.D ^ (L + 1) * H i + op.K (kSumD op H L) i) + op.D ^ (L + 1) * F i =
      (op.D ^ (L + 1) * V i + op.K (bNum op V L) i) + op.K (kPow op L F) i
    omega

/-- **Main Theorem (Rational-Scaled Constructive Zero-`K_hi` Finite-Stage Resolvent Correction with Slack Lift)**. -/
theorem finite_stage_resolvent_correction {N : Nat} (op : SeamOperator N)
    {p q : Int} (hp : 0 ≤ p) (hpq : p ≤ q) (hq_pos : 0 < q)
    {V F F_hi H w e : Fin N → Int}
    (he : vecNonneg e) (hH : vecNonneg H) (hF : vecNonneg F)
    (hFhi : vecLe F F_hi)
    (hsub : ∀ i, op.D * (w i + e i) ≤ op.D * V i + op.K w i)
    (hcon : ∀ i, (q - p) * w i ≤ q * V i)
    (hlast : ∀ i, op.D * (H i + F i) = op.D * V i + op.K F i)
    (r L : Nat) (hL : 2 ≤ L) :
    let k := r + L + 1
    let rem : Fin N → Int :=
      fun i => max 0 ((q ^ L - p ^ L) * w i + q * (q ^ (L - 1) - p ^ (L - 1)) * e i - q ^ L * F_hi i)
    op.D ^ k * ((q ^ k - p ^ k) * op.pair w H + (q ^ (r + 1) - p ^ (r + 1)) * op.pair e rem) ≤
      q ^ k * op.pair (bNum op V k) H := by
  intro k rem
  have hqL_nn : 0 ≤ q ^ L := Int.le_of_lt (int_pow_pos hq_pos L)
  have hDL_nn : 0 ≤ op.D ^ L := Int.le_of_lt (int_pow_pos op.D_pos L)
  have hDr1_nn : 0 ≤ op.D ^ (r + 1) := Int.le_of_lt (int_pow_pos op.D_pos (r + 1))
  have hdiff_r : 0 ≤ q ^ (r + 1) - p ^ (r + 1) := Int.sub_nonneg.mpr (int_pow_le_pow hp hpq (r + 1))
  have hbk : ∀ i,
      op.D ^ k * (q ^ k - p ^ k) * w i +
        op.D ^ (r + 1) * q ^ L * (q ^ (r + 1) - p ^ (r + 1)) * kSumD op e L i ≤
      q ^ k * bNum op V k i := fun i => by
    have h1 := bNum_lower_with_slack op hp hpq hsub hcon (r + L) i
    have h2 := slackSeriesD_ge_kSumD op hp hpq he r L i
    exact Int.le_trans (Int.add_le_add_left h2 _) h1
  have hpair1 := op.pair_mono_left _ _ H hH hbk
  rw [op.pair_add_left, op.pair_smul_left, op.pair_smul_left, op.pair_smul_left] at hpair1
  rw [pair_kSumD_self_adj op e H L] at hpair1
  have hrem_le : ∀ i, op.D ^ L * rem i ≤ q ^ L * kSumD op H L i := by
    intro i
    have hksum_nn : 0 ≤ q ^ L * kSumD op H L i := Int.mul_nonneg hqL_nn (kSumD_nonneg op hH L i)
    have htele := last_seam_telescope op hlast L i
    have hKF_nn : 0 ≤ kPow op L F i := kPow_nonneg op hF L i
    have hbL_le : bNum op V L i - op.D ^ L * F i ≤ kSumD op H L i := by omega
    have hL_ge :
        op.D ^ L * ((q ^ L - p ^ L) * w i + q * (q ^ (L - 1) - p ^ (L - 1)) * e i) ≤
          q ^ L * bNum op V L i := by
      match L, hL with
      | L' + 2, _ =>
        have h := bNum_slack_lift op hp hpq he hsub hcon L' i
        have hsub1 : L' + 2 - 1 = L' + 1 := rfl
        rw [hsub1]
        have hre : op.D ^ (L' + 2) * ((q ^ (L' + 2) - p ^ (L' + 2)) * w i +
            q * (q ^ (L' + 1) - p ^ (L' + 1)) * e i) =
            op.D ^ (L' + 2) * (q ^ (L' + 2) - p ^ (L' + 2)) * w i +
            op.D ^ (L' + 2) * q * (q ^ (L' + 1) - p ^ (L' + 1)) * e i := by
          rw [Int.mul_add]; congr 1 <;> ac_rfl
        rw [hre]; exact h
    have hmul_b := Int.mul_le_mul_of_nonneg_left hbL_le hqL_nn
    rw [Int.mul_sub] at hmul_b
    have hF_mul := Int.mul_le_mul_of_nonneg_left (hFhi i) (Int.mul_nonneg hqL_nn hDL_nn)
    have hDL_rem_part :
        op.D ^ L * ((q ^ L - p ^ L) * w i + q * (q ^ (L - 1) - p ^ (L - 1)) * e i - q ^ L * F_hi i) ≤
          q ^ L * kSumD op H L i := by
      rw [Int.mul_sub]
      have hcomm : op.D ^ L * (q ^ L * F_hi i) = q ^ L * (op.D ^ L * F_hi i) := by ac_rfl
      have hF_re : q ^ L * (op.D ^ L * F i) ≤ q ^ L * (op.D ^ L * F_hi i) := by
        rw [← Int.mul_assoc, ← Int.mul_assoc]; exact hF_mul
      omega
    have hmax_mul : op.D ^ L * rem i =
        max 0 (op.D ^ L * ((q ^ L - p ^ L) * w i + q * (q ^ (L - 1) - p ^ (L - 1)) * e i - q ^ L * F_hi i)) := by
      unfold rem
      by_cases hpos : 0 ≤ (q ^ L - p ^ L) * w i + q * (q ^ (L - 1) - p ^ (L - 1)) * e i - q ^ L * F_hi i
      · rw [Int.max_eq_right hpos, Int.max_eq_right (Int.mul_nonneg hDL_nn hpos)]
      · have hneg : (q ^ L - p ^ L) * w i + q * (q ^ (L - 1) - p ^ (L - 1)) * e i - q ^ L * F_hi i ≤ 0 := by omega
        rw [Int.max_eq_left hneg, Int.max_eq_left (Int.mul_nonpos_of_nonneg_of_nonpos hDL_nn hneg), Int.mul_zero]
    rw [hmax_mul]
    exact Int.max_le.mpr ⟨hksum_nn, hDL_rem_part⟩
  have hpair2 := op.pair_mono_right e (fun i => op.D ^ L * rem i) (fun i => q ^ L * kSumD op H L i) he hrem_le
  rw [op.pair_smul_right, op.pair_smul_right] at hpair2
  have hmul_pair2 := Int.mul_le_mul_of_nonneg_left hpair2 (Int.mul_nonneg hDr1_nn hdiff_r)
  have hDk_eq : op.D ^ (r + 1) * op.D ^ L = op.D ^ k := by rw [← Int.pow_add]; congr 1; omega
  have hl2 : op.D ^ (r + 1) * (q ^ (r + 1) - p ^ (r + 1)) * (op.D ^ L * op.pair e rem) =
      op.D ^ k * ((q ^ (r + 1) - p ^ (r + 1)) * op.pair e rem) := by rw [← hDk_eq]; ac_rfl
  have hr2 : op.D ^ (r + 1) * (q ^ (r + 1) - p ^ (r + 1)) * (q ^ L * op.pair e (kSumD op H L)) =
      op.D ^ (r + 1) * q ^ L * (q ^ (r + 1) - p ^ (r + 1)) * op.pair e (kSumD op H L) := by ac_rfl
  rw [hl2, hr2] at hmul_pair2
  rw [Int.mul_add, ← Int.mul_assoc (op.D ^ k) (q ^ k - p ^ k)]
  exact Int.le_trans (Int.add_le_add_left hmul_pair2 _) hpair1

/-! ## 4. End-to-End Compositional Renewal Reduction Theorem -/

/-- **Compositional Finite-Stage Renewal Surplus Reduction**:
Instantiates `finite_stage_resolvent_correction` directly on verified concrete certificate
vectors `(U_c, V_c, KU_c, F_hi_c)` and external rational-table enclosures `(V_t, F_t, H_t, m_ext_t)`
at common denominator `M_ext * S` (`0 < M_ext`), proving strict stage-`k` combined renewal mass
`(m + ext) + [b_k, H] > 1` in cleared-denominator exact integer arithmetic. -/
theorem renewal_surplus_from_tables {N : Nat} (op : SeamOperator N)
    {S f p q m_ext_c z_c corr_c M_ext m_ext_t : Int}
    (hS : 0 < S) (hf : 0 < f) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q) (hM : 0 < M_ext)
    (r L : Nat) (hL : 2 ≤ L)
    {U_c V_c KU_c F_hi_c V_t F_t H_t : Fin N → Int}
    (hsub_c : ∀ i, 0 < S * V_c i + f * KU_c i - f * U_c i)
    (hcon_c : ∀ i, (q - p) * f * U_c i ≤ q * S * V_c i)
    (hcorr_c :
      let e_c : Fin N → Int := fun i => (S * V_c i + f * KU_c i - f * U_c i) / S
      let rem_c : Fin N → Int := fun i =>
        max 0 (((q ^ L - p ^ L) * f * U_c i) / (q ^ L * S) +
               ((q ^ (L - 1) - p ^ (L - 1)) * e_c i) / (q ^ (L - 1)) - F_hi_c i)
      S * q ^ (r + 1) * corr_c ≤ (q ^ (r + 1) - p ^ (r + 1)) * op.pair e_c rem_c)
    (hsurp_c :
      let k := r + L + 1
      S * S * q ^ k < (m_ext_c + corr_c) * S * q ^ k + (q ^ k - p ^ k) * f * z_c)
    (hV_enc : ∀ i, M_ext * V_c i ≤ V_t i)
    (hKU_enc : ∀ i, M_ext * op.D * KU_c i ≤ op.K (fun j => M_ext * U_c j) i)
    (hF_enc : ∀ i, F_t i ≤ M_ext * F_hi_c i)
    (hlast_t : ∀ i, op.D * (H_t i + F_t i) = op.D * V_t i + op.K F_t i)
    (hH_nn : vecNonneg H_t) (hF_nn : vecNonneg F_t)
    (hz_enc : M_ext * M_ext * S * z_c ≤ op.pair (fun i => M_ext * U_c i) H_t)
    (hm_enc : M_ext * m_ext_c ≤ m_ext_t) :
    let k := r + L + 1
    op.D ^ k * q ^ k * (M_ext * S) * (M_ext * S) <
      op.D ^ k * q ^ k * (M_ext * S) * m_ext_t + q ^ k * op.pair (bNum op V_t k) H_t := by
  intro k
  let e_c : Fin N → Int := fun i => (S * V_c i + f * KU_c i - f * U_c i) / S
  let rem_c : Fin N → Int := fun i =>
    max 0 (((q ^ L - p ^ L) * f * U_c i) / (q ^ L * S) +
           ((q ^ (L - 1) - p ^ (L - 1)) * e_c i) / (q ^ (L - 1)) - F_hi_c i)
  have hS_nn : 0 ≤ S := Int.le_of_lt hS
  have hM_nn : 0 ≤ M_ext := Int.le_of_lt hM
  have hf_nn : 0 ≤ f := Int.le_of_lt hf
  have hD_nn : 0 ≤ op.D := Int.le_of_lt op.D_pos
  have hqL_pos : 0 < q ^ L := int_pow_pos hq L
  have hqL1_pos : 0 < q ^ (L - 1) := int_pow_pos hq (L - 1)
  have hDk_pos : 0 < op.D ^ k := int_pow_pos op.D_pos k
  have hqk_pos : 0 < q ^ k := int_pow_pos hq k
  have hMS_pos : 0 < M_ext * S := Int.mul_pos hM hS
  have he_c_nn : vecNonneg e_c := fun i => Int.ediv_nonneg (Int.le_of_lt (hsub_c i)) hS_nn
  let V' : Fin N → Int := fun i => S * V_t i
  let F' : Fin N → Int := fun i => S * F_t i
  let F_hi' : Fin N → Int := fun i => M_ext * S * F_hi_c i
  let H' : Fin N → Int := fun i => S * H_t i
  let w' : Fin N → Int := fun i => M_ext * f * U_c i
  let e' : Fin N → Int := fun i => M_ext * S * e_c i
  have he'_nn : vecNonneg e' := fun i => Int.mul_nonneg (Int.le_of_lt hMS_pos) (he_c_nn i)
  have hH'_nn : vecNonneg H' := fun i => Int.mul_nonneg hS_nn (hH_nn i)
  have hF'_nn : vecNonneg F' := fun i => Int.mul_nonneg hS_nn (hF_nn i)
  have hFhi' : vecLe F' F_hi' := fun i => by
    have h1 := Int.mul_le_mul_of_nonneg_left (hF_enc i) hS_nn
    have hre : S * (M_ext * F_hi_c i) = M_ext * S * F_hi_c i := by ac_rfl
    rw [hre] at h1; exact h1
  have hsub' : ∀ i, op.D * (w' i + e' i) ≤ op.D * V' i + op.K w' i := by
    intro i
    have hdiv_e : S * e_c i ≤ S * V_c i + f * KU_c i - f * U_c i := mul_ediv_le_self hS
    have h1 : f * U_c i + S * e_c i ≤ S * V_c i + f * KU_c i := by omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.mul_nonneg hD_nn hM_nn)
    have hV_s := Int.mul_le_mul_of_nonneg_left (hV_enc i) (Int.mul_nonneg hD_nn hS_nn)
    have hKU_s := Int.mul_le_mul_of_nonneg_left (hKU_enc i) hf_nn
    have hKw : op.K w' i = f * op.K (fun j => M_ext * U_c j) i := by
      have hfn : w' = fun j => f * (M_ext * U_c j) := by funext j; change M_ext * f * U_c j = _; ac_rfl
      rw [hfn, op.K_smul]
    rw [hKw]
    have hl : op.D * M_ext * (f * U_c i + S * e_c i) = op.D * (w' i + e' i) := by
      change op.D * M_ext * (f * U_c i + S * e_c i) = op.D * (M_ext * f * U_c i + M_ext * S * e_c i)
      rw [Int.mul_add, Int.mul_add]; congr 1 <;> ac_rfl
    have hr : op.D * M_ext * (S * V_c i + f * KU_c i) =
        op.D * S * (M_ext * V_c i) + f * (M_ext * op.D * KU_c i) := by
      rw [Int.mul_add]; congr 1 <;> ac_rfl
    have hV_re : op.D * S * V_t i = op.D * V' i := by change _ = op.D * (S * V_t i); ac_rfl
    rw [hl, hr] at h2
    rw [hV_re] at hV_s
    exact Int.le_trans h2 (Int.add_le_add hV_s hKU_s)
  have hcon' : ∀ i, (q - p) * w' i ≤ q * V' i := by
    intro i
    have h1 := Int.mul_le_mul_of_nonneg_left (hcon_c i) hM_nn
    have h2 := Int.mul_le_mul_of_nonneg_left (hV_enc i) (Int.mul_nonneg (Int.le_of_lt hq) hS_nn)
    have hl : M_ext * ((q - p) * f * U_c i) = (q - p) * w' i := by
      change _ = (q - p) * (M_ext * f * U_c i); ac_rfl
    have hr : M_ext * (q * S * V_c i) = q * S * (M_ext * V_c i) := by ac_rfl
    have hr2 : q * S * V_t i = q * V' i := by change _ = q * (S * V_t i); ac_rfl
    rw [hl, hr] at h1
    rw [hr2] at h2
    exact Int.le_trans h1 h2
  have hlast' : ∀ i, op.D * (H' i + F' i) = op.D * V' i + op.K F' i := by
    intro i
    have h : S * (op.D * (H_t i + F_t i)) = S * (op.D * V_t i + op.K F_t i) :=
      congrArg (fun x => S * x) (hlast_t i)
    rw [op.K_smul]
    change op.D * (S * H_t i + S * F_t i) = op.D * (S * V_t i) + S * op.K F_t i
    have hl : op.D * (S * H_t i + S * F_t i) = S * (op.D * (H_t i + F_t i)) := by
      rw [← Int.mul_add]; ac_rfl
    have hr : op.D * (S * V_t i) + S * op.K F_t i = S * (op.D * V_t i + op.K F_t i) := by
      rw [Int.mul_add]; congr 1; ac_rfl
    rw [hl, hr, h]
  have hres := finite_stage_resolvent_correction op hp hpq hq he'_nn hH'_nn hF'_nn hFhi' hsub' hcon' hlast' r L hL
  let rem' : Fin N → Int :=
    fun i => max 0 ((q ^ L - p ^ L) * w' i + q * (q ^ (L - 1) - p ^ (L - 1)) * e' i - q ^ L * F_hi' i)
  have hrem_lb : ∀ i, M_ext * S * q ^ L * rem_c i ≤ rem' i := by
    intro i
    have hqLS_pos : 0 < q ^ L * S := Int.mul_pos hqL_pos hS
    have hd1 : ((q ^ L - p ^ L) * f * U_c i) / (q ^ L * S) * (q ^ L * S) ≤ (q ^ L - p ^ L) * f * U_c i :=
      ediv_mul_le_self hqLS_pos
    have hd2 : ((q ^ (L - 1) - p ^ (L - 1)) * e_c i) / (q ^ (L - 1)) * (q ^ (L - 1)) ≤
        (q ^ (L - 1) - p ^ (L - 1)) * e_c i := ediv_mul_le_self hqL1_pos
    have hqL_eq : q ^ L = q * q ^ (L - 1) := by
      match L, hL with
      | L' + 2, _ => rw [Int.pow_succ, Int.mul_comm]; rfl
    have hpart1 : M_ext * S * q ^ L * (((q ^ L - p ^ L) * f * U_c i) / (q ^ L * S)) ≤ (q ^ L - p ^ L) * w' i := by
      have hm := Int.mul_le_mul_of_nonneg_left hd1 hM_nn
      have hl : M_ext * (((q ^ L - p ^ L) * f * U_c i) / (q ^ L * S) * (q ^ L * S)) =
          M_ext * S * q ^ L * (((q ^ L - p ^ L) * f * U_c i) / (q ^ L * S)) := by ac_rfl
      have hr : M_ext * ((q ^ L - p ^ L) * f * U_c i) = (q ^ L - p ^ L) * w' i := by
        change _ = (q ^ L - p ^ L) * (M_ext * f * U_c i); ac_rfl
      rw [hl, hr] at hm; exact hm
    have hpart2 : M_ext * S * q ^ L * (((q ^ (L - 1) - p ^ (L - 1)) * e_c i) / (q ^ (L - 1))) ≤
        q * (q ^ (L - 1) - p ^ (L - 1)) * e' i := by
      have hm := Int.mul_le_mul_of_nonneg_left hd2 (Int.mul_nonneg (Int.le_of_lt hMS_pos) (Int.le_of_lt hq))
      have hl : M_ext * S * q * (((q ^ (L - 1) - p ^ (L - 1)) * e_c i) / (q ^ (L - 1)) * q ^ (L - 1)) =
          M_ext * S * q ^ L * (((q ^ (L - 1) - p ^ (L - 1)) * e_c i) / (q ^ (L - 1))) := by
        rw [hqL_eq]; ac_rfl
      have hr : M_ext * S * q * ((q ^ (L - 1) - p ^ (L - 1)) * e_c i) =
          q * (q ^ (L - 1) - p ^ (L - 1)) * e' i := by
        change _ = q * (q ^ (L - 1) - p ^ (L - 1)) * (M_ext * S * e_c i); ac_rfl
      rw [hl, hr] at hm; exact hm
    have hpart3 : M_ext * S * q ^ L * F_hi_c i = q ^ L * F_hi' i := by
      change _ = q ^ L * (M_ext * S * F_hi_c i); ac_rfl
    have hdiff_le :
        M_ext * S * q ^ L *
          (((q ^ L - p ^ L) * f * U_c i) / (q ^ L * S) +
           ((q ^ (L - 1) - p ^ (L - 1)) * e_c i) / (q ^ (L - 1)) - F_hi_c i) ≤
        (q ^ L - p ^ L) * w' i + q * (q ^ (L - 1) - p ^ (L - 1)) * e' i - q ^ L * F_hi' i := by
      rw [Int.mul_sub, Int.mul_add, hpart3]; omega
    have hrem_nn : 0 ≤ rem' i := Int.le_max_left 0 _
    unfold rem_c
    by_cases hpos : 0 ≤ ((q ^ L - p ^ L) * f * U_c i) / (q ^ L * S) +
        ((q ^ (L - 1) - p ^ (L - 1)) * e_c i) / (q ^ (L - 1)) - F_hi_c i
    · rw [Int.max_eq_right hpos]; exact Int.le_trans hdiff_le (Int.le_max_right 0 _)
    · have hneg : ((q ^ L - p ^ L) * f * U_c i) / (q ^ L * S) +
          ((q ^ (L - 1) - p ^ (L - 1)) * e_c i) / (q ^ (L - 1)) - F_hi_c i ≤ 0 := by omega
      rw [Int.max_eq_left hneg, Int.mul_zero]; exact hrem_nn
  have hwH_lb : M_ext * M_ext * S * S * f * z_c ≤ op.pair w' H' := by
    have h1 : op.pair w' H' = f * S * op.pair (fun i => M_ext * U_c i) H_t := by
      have hw_fn : w' = fun i => f * (M_ext * U_c i) := by funext i; change M_ext * f * U_c i = _; ac_rfl
      rw [hw_fn, op.pair_smul_left, op.pair_smul_right, Int.mul_assoc]
    rw [h1]
    have hm := Int.mul_le_mul_of_nonneg_left hz_enc (Int.mul_nonneg hf_nn hS_nn)
    have hre : f * S * (M_ext * M_ext * S * z_c) = M_ext * M_ext * S * S * f * z_c := by ac_rfl
    rw [hre] at hm; exact hm
  have heRem_lb : M_ext * M_ext * S * S * S * q ^ k * corr_c ≤
      (q ^ (r + 1) - p ^ (r + 1)) * op.pair e' rem' := by
    have hpair_rem := op.pair_mono_right e' (fun i => M_ext * S * q ^ L * rem_c i) rem' he'_nn hrem_lb
    rw [op.pair_smul_right] at hpair_rem
    have he_pull : op.pair e' rem_c = M_ext * S * op.pair e_c rem_c := op.pair_smul_left (M_ext * S) e_c rem_c
    rw [he_pull] at hpair_rem
    have hdiff_r : 0 ≤ q ^ (r + 1) - p ^ (r + 1) := Int.sub_nonneg.mpr (int_pow_le_pow hp hpq (r + 1))
    have h1 := Int.mul_le_mul_of_nonneg_left hpair_rem hdiff_r
    have h2 := Int.mul_le_mul_of_nonneg_left hcorr_c
      (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hMS_pos) (Int.le_of_lt hMS_pos)) (Int.le_of_lt hqL_pos))
    have hqk_split : q ^ L * q ^ (r + 1) = q ^ k := by rw [← Int.pow_add]; congr 1; omega
    have hre_l : M_ext * S * (M_ext * S) * q ^ L * (S * q ^ (r + 1) * corr_c) =
        M_ext * M_ext * S * S * S * q ^ k * corr_c := by rw [← hqk_split]; ac_rfl
    have hre_r : M_ext * S * (M_ext * S) * q ^ L * ((q ^ (r + 1) - p ^ (r + 1)) * op.pair e_c rem_c) =
        (q ^ (r + 1) - p ^ (r + 1)) * (M_ext * S * q ^ L * (M_ext * S * op.pair e_c rem_c)) := by ac_rfl
    rw [hre_l, hre_r] at h2
    exact Int.le_trans h2 h1
  have hbH_eq : op.pair (bNum op V' k) H' = S * S * op.pair (bNum op V_t k) H_t := by
    have hb_fn : bNum op V' k = fun i => S * bNum op V_t k i := by funext i; exact bNum_smul op S V_t k i
    rw [hb_fn, op.pair_smul_left, op.pair_smul_right, Int.mul_assoc]
  have hdiff_k : 0 ≤ q ^ k - p ^ k := Int.sub_nonneg.mpr (int_pow_le_pow hp hpq k)
  have hterm_w := Int.mul_le_mul_of_nonneg_left hwH_lb hdiff_k
  have hcomb_res := Int.le_trans
    (Int.mul_le_mul_of_nonneg_left (Int.add_le_add hterm_w heRem_lb) (Int.le_of_lt hDk_pos))
    hres
  rw [hbH_eq] at hcomb_res
  have hSS_pos : 0 < S * S := Int.mul_pos hS hS
  have hcomb_clean :
      op.D ^ k * (M_ext * M_ext) * ((q ^ k - p ^ k) * f * z_c + corr_c * S * q ^ k) ≤
      q ^ k * op.pair (bNum op V_t k) H_t := by
    have hL_fac :
        op.D ^ k * ((q ^ k - p ^ k) * (M_ext * M_ext * S * S * f * z_c) +
                    M_ext * M_ext * S * S * S * q ^ k * corr_c) =
        S * S * (op.D ^ k * (M_ext * M_ext) * ((q ^ k - p ^ k) * f * z_c + corr_c * S * q ^ k)) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add]; congr 1 <;> ac_rfl
    have hR_fac : q ^ k * (S * S * op.pair (bNum op V_t k) H_t) =
        S * S * (q ^ k * op.pair (bNum op V_t k) H_t) := by ac_rfl
    rw [hL_fac, hR_fac] at hcomb_res
    exact Int.le_of_mul_le_mul_left hcomb_res hSS_pos
  have hm_term :
      op.D ^ k * (M_ext * M_ext) * (m_ext_c * S * q ^ k) ≤
      op.D ^ k * q ^ k * (M_ext * S) * m_ext_t := by
    have h1 := Int.mul_le_mul_of_nonneg_left hm_enc
      (Int.le_of_lt (Int.mul_pos (Int.mul_pos hDk_pos hqk_pos) hMS_pos))
    have hre : op.D ^ k * q ^ k * (M_ext * S) * (M_ext * m_ext_c) =
        op.D ^ k * (M_ext * M_ext) * (m_ext_c * S * q ^ k) := by ac_rfl
    rw [hre] at h1; exact h1
  have hstrict := Int.mul_lt_mul_of_pos_left hsurp_c (Int.mul_pos hDk_pos (Int.mul_pos hM hM))
  have hlhs_eq :
      op.D ^ k * (M_ext * M_ext) * (S * S * q ^ k) =
      op.D ^ k * q ^ k * (M_ext * S) * (M_ext * S) := by ac_rfl
  have hrhs_eq :
      op.D ^ k * (M_ext * M_ext) * ((m_ext_c + corr_c) * S * q ^ k + (q ^ k - p ^ k) * f * z_c) =
      op.D ^ k * (M_ext * M_ext) * (m_ext_c * S * q ^ k) +
      op.D ^ k * (M_ext * M_ext) * ((q ^ k - p ^ k) * f * z_c + corr_c * S * q ^ k) := by
    rw [← Int.mul_add]; congr 1; rw [Int.add_mul, Int.add_mul]; omega
  rw [hlhs_eq, hrhs_eq] at hstrict
  exact Int.lt_of_lt_of_le hstrict (Int.add_le_add hm_term hcomb_clean)

/-! ## 5. Concrete 4,096-State Pairing & Decoupled/Non-Seam Disjointness -/

/-- Exact 4,096-state symmetric bilinear pairing `[u, v] = 2 * ∑_{a,b < 64} u(a,b) * v(b,a)`. -/
def pair4096Row (u v : Fin 4096 → Int) (a : Nat) (ha : a < 64) : Int :=
  (List.finRange 64).foldl (fun s b =>
    s + u ⟨a * 64 + b.val, by omega⟩ * v ⟨b.val * 64 + a, by omega⟩) 0

def pair4096 (u v : Fin 4096 → Int) : Int :=
  2 * (List.finRange 64).foldl (fun s a => s + pair4096Row u v a.val a.isLt) 0

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Int) (acc : Int) :
    l.foldl (fun s x => s + f x) acc = acc + l.foldl (fun s x => s + f x) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (acc + f hd), ih (f hd)]
    omega

theorem foldl_append_sum {α : Type} (l1 l2 : List α) (f : α → Int) :
    (l1 ++ l2).foldl (fun s x => s + f x) 0 =
      l1.foldl (fun s x => s + f x) 0 + l2.foldl (fun s x => s + f x) 0 := by
  rw [List.foldl_append, foldl_add_shift]

/-- For decoupled parameters `(M_B, M_C, s, D)` with `M_C ≤ M_B ≤ M_C + s` and `M_C - s = D`,
every multi-seam chain with first seam `p0 ≥ s`, final step `d_last ∈ [1, D]`, and closing
suffix `r > M_C - d_last` has total width `W ≥ M_C + s + 1 > M_B`, strictly disjoint from
Family 0 (plain irreducible bridges of width `≤ M_B`). -/
theorem decoupled_multi_seam_disjoint {M_B M_C s p0 d_last r : Nat}
    (hMB : M_B ≤ M_C + s) (hp0 : s ≤ p0) (hr : M_C < d_last + r) :
    M_B < p0 + d_last + r := by
  omega

/-- For `h = 1` non-seam end extensions on `V_{M_C}` by `k ∈ [1, D]` glued to a right chain
of width `j ≥ s`, total width `M_C + k + j ≥ M_C + s + 1 > M_B`, strictly disjoint from
Family 0 and the seam-renewal family. -/
theorem nonseam_end_width_gt_MB {M_B M_C s k j : Nat}
    (hMB : M_B ≤ M_C + s) (hk : 1 ≤ k) (hj : s ≤ j) :
    M_B < M_C + k + j := by
  omega

/-- For `h = 1` non-seam middle extensions (left chain width `p ∈ [D+1, M_C]`, right chain
width `j ≥ M_C`), the gap right endpoint `p + M_C` exceeds the maximum end-extension seam
position `M_C + D`, certifying strict disjointness between middle and end extensions. -/
theorem nonseam_middle_disjoint_from_end {M_C D p k : Nat}
    (hp : D + 1 ≤ p) (hk : k ≤ D) :
    M_C + k < p + M_C := by
  omega

end C38aSAW
