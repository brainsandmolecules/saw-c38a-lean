module

public import C38aSAW.CheckRes
public import C38aSAW.CheckC1
public import C38aSAW.StateShard01
public import C38aSAW.ResShard01
public import C38aSAW.C1Shard01
public import C38aSAW.StateShard02
public import C38aSAW.ResShard02
public import C38aSAW.C1Shard02
public import C38aSAW.StateShard03
public import C38aSAW.ResShard03
public import C38aSAW.C1Shard03
public import C38aSAW.StateShard04
public import C38aSAW.ResShard04
public import C38aSAW.C1Shard04

@[expose] public section

namespace C38aSAW

theorem all_4096_states_verified :
    ∀ i : Fin 4096,
      0 < vecUFn i ∧
      0 < certS * vecVFn i + certF * vecKUFn i - certF * vecUFn i ∧
      (certRDen - certRNum) * certF * vecUFn i ≤ certRDen * certS * vecVFn i := by
  have hcheck : ∀ lo hi : Nat, checkStateRange lo hi = true →
      ∀ j : Nat, lo ≤ j → j < hi →
        0 < vecGet vecU j ∧
        0 < certS * vecGet vecV j + certF * vecGet vecKU j - certF * vecGet vecU j ∧
        (certRDen - certRNum) * certF * vecGet vecU j ≤ certRDen * certS * vecGet vecV j := by
    intro lo hi h j hlo hhi
    unfold checkStateRange at h
    rw [List.all_eq_true] at h
    have hmem : j - lo ∈ List.range (hi - lo) := List.mem_range.mpr (by omega)
    have hj := h (j - lo) hmem
    have heq : lo + (j - lo) = j := by omega
    rw [heq] at hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    exact ⟨hj.1.1, hj.1.2, hj.2⟩
  intro ⟨j, hj⟩
  by_cases h0 : j < 1024
  · exact hcheck 0 1024 state_shard_01 j (by omega) h0
  by_cases h1 : j < 2048
  · exact hcheck 1024 2048 state_shard_02 j (by omega) h1
  by_cases h2 : j < 3072
  · exact hcheck 2048 3072 state_shard_03 j (by omega) h2
  exact hcheck 3072 4096 state_shard_04 j (by omega) hj

theorem pair4096_resolvent_exact :
    pair4096 eLoFn remLoFn = 2 * (shardRes01 + shardRes02 + shardRes03 + shardRes04) := by
  have hsplit : List.finRange 64 =
      (((List.finRange 64).drop 0).take 16 ++ ((List.finRange 64).drop 16).take 16) ++
      (((List.finRange 64).drop 32).take 16 ++ ((List.finRange 64).drop 48).take 16) := by
    decide +kernel
  unfold pair4096
  rw [hsplit]
  rw [foldl_append_sum, foldl_append_sum, foldl_append_sum]
  have h1 : (((List.finRange 64).drop 0).take 16).foldl
      (fun s a => s + pair4096Row eLoFn remLoFn a.val a.isLt) 0 = shardRes01 := res_shard_01
  have h2 : (((List.finRange 64).drop 16).take 16).foldl
      (fun s a => s + pair4096Row eLoFn remLoFn a.val a.isLt) 0 = shardRes02 := res_shard_02
  have h3 : (((List.finRange 64).drop 32).take 16).foldl
      (fun s a => s + pair4096Row eLoFn remLoFn a.val a.isLt) 0 = shardRes03 := res_shard_03
  have h4 : (((List.finRange 64).drop 48).take 16).foldl
      (fun s a => s + pair4096Row eLoFn remLoFn a.val a.isLt) 0 = shardRes04 := res_shard_04
  rw [h1, h2, h3, h4]
  omega

theorem resolvent_total_verified : checkResolventTotal = true := by
  decide +kernel

theorem non_seam_lambda_verified : checkNonSeamLambda = true := by
  decide +kernel

theorem surplus_and_headline_verified : checkSurplusAndHeadline = true := by
  decide +kernel

theorem cert_resolvent_ineq :
    certS * certRDen ^ (certRStage + 1) * certCorrLo ≤
      (certRDen ^ (certRStage + 1) - certRNum ^ (certRStage + 1)) * pair4096 eLoFn remLoFn := by
  have h := resolvent_total_verified
  unfold checkResolventTotal at h
  simp only [decide_eq_true_eq] at h
  rw [powInt_eq_pow certRNum (by decide +kernel),
      powInt_eq_pow certRDen (by decide +kernel)] at h
  rw [pair4096_resolvent_exact]
  exact h

theorem cert_surplus_ineq :
    certS * certS * certRDen ^ certKStage <
      (certMLo + certExtLo + certCorrLo) * certS * certRDen ^ certKStage +
      (certRDen ^ certKStage - certRNum ^ certKStage) * certF * certZLo := by
  have h := surplus_and_headline_verified
  unfold checkSurplusAndHeadline at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hs := h.2
  rw [powInt_eq_pow certRNum (by decide +kernel),
      powInt_eq_pow certRDen (by decide +kernel)] at hs
  exact hs

theorem cert_headline_beats_tir2026_v2 :
    0 < certQNew ∧ certQNew ≤ certQ1 ∧ certQ1 < certQ0 ∧ certQNew < tir2026V2Q ∧
    certQNew * claimedLbNum < certFugDen * claimedLbDen ∧
    certFugDen * claimedLbDen < claimedLbNum * tir2026V2Q := by
  decide +kernel

theorem c38a_saw_lower_bound_proof :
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
        certRDen ^ certKStage * pair4096 (bNum op V_t certKStage) H_t) := by
  refine ⟨fun coeffs _ _ _ hq2 h21 h10 => power_series_two_point_convexity coeffs hq2 h21 h10,
          fun q2 q1 q0 den g2_num g1_num g0_num g1_lo g0_hi hden h21 h10 hc hl hh =>
            @two_point_floor_sound q2 q1 q0 den g2_num g1_num g0_num g1_lo g0_hi hden h21 h10 hc hl hh,
          fun _ _ _ _ _ _ h1 h2 h3 => decoupled_multi_seam_disjoint h1 h2 h3,
          fun _ _ _ _ _ h1 h2 h3 => nonseam_end_width_gt_MB h1 h2 h3,
          fun _ _ _ _ h1 h2 => nonseam_middle_disjoint_from_end h1 h2,
          c1_shard_01, c1_shard_02, c1_shard_03, c1_shard_04,
          non_seam_lambda_verified, cert_headline_beats_tir2026_v2, ?_⟩
  intro op M_ext m_ext_t V_t F_t H_t hpair hM hV hKU hF hlast hH_nn hF_nn hz hm
  have hk_eq : certRStage + certLRes + 1 = certKStage := by decide +kernel
  have hrem_eq : remLoFn = fun i =>
      max 0 (((certRDen ^ certLRes - certRNum ^ certLRes) * certF * vecUFn i) / (certRDen ^ certLRes * certS) +
             ((certRDen ^ (certLRes - 1) - certRNum ^ (certLRes - 1)) * eLoFn i) / (certRDen ^ (certLRes - 1)) -
             vecFHiFn i) := by
    funext i
    unfold remLoFn
    rw [powInt_eq_pow certRNum (by decide +kernel),
        powInt_eq_pow certRDen (by decide +kernel),
        powInt_eq_pow certRNum (by decide +kernel),
        powInt_eq_pow certRDen (by decide +kernel)]
  have hcorr_op :
      certS * certRDen ^ (certRStage + 1) * certCorrLo ≤
        (certRDen ^ (certRStage + 1) - certRNum ^ (certRStage + 1)) *
        op.pair eLoFn (fun i =>
          max 0 (((certRDen ^ certLRes - certRNum ^ certLRes) * certF * vecUFn i) / (certRDen ^ certLRes * certS) +
                 ((certRDen ^ (certLRes - 1) - certRNum ^ (certLRes - 1)) * eLoFn i) / (certRDen ^ (certLRes - 1)) -
                 vecFHiFn i)) := by
    rw [hpair, ← hrem_eq]
    exact cert_resolvent_ineq
  have hsurp_r :
      certS * certS * certRDen ^ (certRStage + certLRes + 1) <
        ((certMLo + certExtLo) + certCorrLo) * certS * certRDen ^ (certRStage + certLRes + 1) +
        (certRDen ^ (certRStage + certLRes + 1) - certRNum ^ (certRStage + certLRes + 1)) * certF * certZLo := by
    rw [hk_eq]
    exact cert_surplus_ineq
  have hred := renewal_surplus_from_tables op
    (S := certS) (f := certF) (p := certRNum) (q := certRDen)
    (m_ext_c := certMLo + certExtLo) (z_c := certZLo) (corr_c := certCorrLo)
    (M_ext := M_ext) (m_ext_t := m_ext_t)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hM certRStage certLRes (by decide +kernel)
    (fun i => (all_4096_states_verified i).2.1)
    (fun i => (all_4096_states_verified i).2.2)
    hcorr_op hsurp_r hV hKU hF hlast hH_nn hF_nn
    (by rw [hpair]; exact hz) hm
  rw [hk_eq, hpair] at hred
  exact hred

end C38aSAW
