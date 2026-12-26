module

public import C38aSAW.Verify

@[expose] public section

namespace C38aSAW

theorem c38a_saw_lower_bound :
    (∀ coeffs q2 q1 q0, 0 ≤ q2 → q2 ≤ q1 → q1 ≤ q0 →
      (q0 - q1) * (evalPoly coeffs q1 - evalPoly coeffs q2) ≤
      (q1 - q2) * (evalPoly coeffs q0 - evalPoly coeffs q1)) ∧
    (∀ (q2 q1 q0 den g2_num g1_num g0_num g1_lo g0_hi : Int),
      0 < den → q2 ≤ q1 → q1 < q0 →
      (q0 - q1) * (g1_num - g2_num) ≤ (q1 - q2) * (g0_num - g1_num) →
      g1_lo * den ≤ g1_num → g0_num ≤ g0_hi * den →
      ((q0 - q2) * g1_lo - (q1 - q2) * g0_hi) / (q0 - q1) * den ≤ g2_num) ∧
    (∀ (M_B M_C s p0 d_last r : Nat), M_B ≤ M_C + s → s ≤ p0 → M_C < d_last + r → M_B < p0 + d_last + r) ∧
    (∀ (M_B M_C s k j : Nat), M_B ≤ M_C + s → 1 ≤ k → s ≤ j → M_B < M_C + k + j) ∧
    (∀ (M_C D p k : Nat), D + 1 ≤ p → k ≤ D → M_C + k < p + M_C) ∧
    checkAnalyticC1Range 0 16 = true ∧ checkAnalyticC1Range 16 32 = true ∧
    checkAnalyticC1Range 32 48 = true ∧ checkAnalyticC1Range 48 64 = true ∧
    checkNonSeamLambda = true ∧
    (0 < certQNew ∧ certQNew ≤ certQ1 ∧ certQ1 < certQ0 ∧ certQNew < tir2026V2Q ∧
     certQNew * claimedLbNum < certFugDen * claimedLbDen ∧
     certFugDen * claimedLbDen < claimedLbNum * tir2026V2Q) ∧
    (∀ (op : SeamOperator 4096) (M_ext m_ext_t : Int) (V_t F_t H_t : Fin 4096 → Int),
      op.pair = pair4096 → 0 < M_ext →
      (∀ i, M_ext * vecVFn i ≤ V_t i) →
      (∀ i, M_ext * op.D * vecKUFn i ≤ op.K (fun j => M_ext * vecUFn j) i) →
      (∀ i, F_t i ≤ M_ext * vecFHiFn i) →
      (∀ i, op.D * (H_t i + F_t i) = op.D * V_t i + op.K F_t i) →
      vecNonneg H_t → vecNonneg F_t →
      M_ext * M_ext * certS * certZLo ≤ pair4096 (fun i => M_ext * vecUFn i) H_t →
      M_ext * (certMLo + certExtLo) ≤ m_ext_t →
      op.D ^ certKStage * certRDen ^ certKStage * (M_ext * certS) * (M_ext * certS) <
        op.D ^ certKStage * certRDen ^ certKStage * (M_ext * certS) * m_ext_t +
        certRDen ^ certKStage * pair4096 (bNum op V_t certKStage) H_t) :=
  c38a_saw_lower_bound_proof

end C38aSAW
