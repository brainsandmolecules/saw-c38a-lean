module

public import C38aSAW.CheckState
public import C38aSAW.DataFHi

@[expose] public section

namespace C38aSAW

def vecFHiFn (i : Fin 4096) : Int := vecGet vecFHi4_18 i.val

/-- Exact finite-stage resolvent remainder vector using `powInt` (proved equal to `^`). -/
def remLoFn (i : Fin 4096) : Int :=
  let rLNum := powInt certRNum certLRes
  let rLDen := powInt certRDen certLRes
  let rL1Num := powInt certRNum (certLRes - 1)
  let rL1Den := powInt certRDen (certLRes - 1)
  max 0 (((rLDen - rLNum) * certF * vecUFn i) / (rLDen * certS)
    + ((rL1Den - rL1Num) * eLoFn i) / rL1Den - vecFHiFn i)

def resolventRowFast (rLNum rLDen rL1Num rL1Den : Int) (a : Fin 64) : Int :=
  (List.finRange 64).foldl (fun s b =>
    let i : Fin 4096 := ⟨a.val * 64 + b.val, by omega⟩
    let j : Fin 4096 := ⟨b.val * 64 + a.val, by omega⟩
    let eI := eLoFn i
    let eJ := eLoFn j
    let remJ := max 0 (((rLDen - rLNum) * certF * vecUFn j) / (rLDen * certS)
      + ((rL1Den - rL1Num) * eJ) / rL1Den - vecFHiFn j)
    s + eI * remJ) 0

def resolventSliceSum (aLo aHi : Nat) : Int :=
  let rLNum := powInt certRNum certLRes
  let rLDen := powInt certRDen certLRes
  let rL1Num := powInt certRNum (certLRes - 1)
  let rL1Den := powInt certRDen (certLRes - 1)
  (((List.finRange 64).drop aLo).take (aHi - aLo)).foldl (fun s a =>
    s + resolventRowFast rLNum rLDen rL1Num rL1Den a) 0

theorem resolventRowFast_eq_pair4096Row (a : Fin 64) :
    resolventRowFast (powInt certRNum certLRes) (powInt certRDen certLRes)
      (powInt certRNum (certLRes - 1)) (powInt certRDen (certLRes - 1)) a =
    pair4096Row eLoFn remLoFn a.val a.isLt := by
  rfl

def checkResolventTotal : Bool :=
  let totalAcc := shardRes01 + shardRes02 + shardRes03 + shardRes04
  let rRemNum := powInt certRNum (certRStage + 1)
  let rRemDen := powInt certRDen (certRStage + 1)
  decide (certS * rRemDen * certCorrLo ≤ (rRemDen - rRemNum) * (2 * totalAcc))

def checkNonSeamLambda : Bool :=
  let q := certQNew
  let d := certFugDen
  -- Sec 4.1(a): 2 * q^3 / (d^2 * (d - q)) >= lam_num / lam_den
  let okA := decide (2 * powInt q 3 * certLamDen ≥ certLamNum * powInt d 2 * (d - q))
  -- Sec 4.1(c): exact large-a non-seam refilling lower bound >= lam * B1_hi
  let numL := q * powInt d 3 + 2 * powInt q 2 * powInt d 2 + 2 * powInt q 3 * d + 2 * powInt q 4
  let term1 := powInt q 2 * numL * numL * powInt d 4
  let dPair (i j : Nat) : Int :=
    (List.range (i + 3)).foldl (fun acc off =>
      let vAbs := if off < 3 then 3 - off else off - 3
      let e := j + 2 + vAbs
      acc + powInt q e * powInt d (8 - e)) 0
  let term2 :=
    (List.range 3).foldl (fun acc1 i0 =>
      (List.range 3).foldl (fun acc2 j0 =>
        acc2 + 2 * dPair (i0 + 1) (j0 + 1) * dPair (j0 + 1) (i0 + 1)) acc1) 0
  let lhsC := term1 * powInt d 2 + term2
  let okC := decide (lhsC * certS * certLamDen ≥ certLamNum * certB1Hi * powInt d 16)
  okA && okC

def checkSurplusAndHeadline : Bool :=
  let rkNum := powInt certRNum certKStage
  let rkDen := powInt certRDen certKStage
  let totalLhs := (certMLo + certExtLo + certCorrLo) * certS * rkDen + (rkDen - rkNum) * certF * certZLo
  let totalRhs := certS * certS * rkDen
  let numB1 := certS * certQ1 * (certFugDen + certQ1)
  let denB1 := certFugDen * (certFugDen - certQ1)
  decide (0 < certS) &&
  decide (0 < certF) &&
  decide (0 ≤ certRNum) &&
  decide (certRNum ≤ certRDen) &&
  decide (0 < certRDen) &&
  decide (0 < certQNew) &&
  decide (certQNew ≤ certQ1) &&
  decide (certQ1 < certQ0) &&
  decide (certQNew < tir2026V2Q) &&
  decide (15 ≤ certKStage) &&
  decide (2 ≤ certLRes) &&
  decide (certRStage + certLRes + 1 = certKStage) &&
  decide (certFugDen * claimedLbDen > certQNew * claimedLbNum) &&
  decide (claimedLbNum * tir2026V2Q > certFugDen * claimedLbDen) &&
  decide (certB1Lo * denB1 ≤ numB1) &&
  decide (numB1 ≤ certB1Hi * denB1) &&
  decide (totalRhs < totalLhs)

end C38aSAW
