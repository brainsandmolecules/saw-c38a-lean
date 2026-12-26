module

public import C38aSAW.Core
public import C38aSAW.Params
public import C38aSAW.DataC1

@[expose] public section

namespace C38aSAW

def checkAnalyticC1Row (a : Nat) : Bool :=
  let q := certQ1
  let d := certFugDen
  let qa := powInt q a
  let da := powInt d a
  let da1 := powInt d (a - 1)
  let factorA := da + q * da1 - qa
  (List.range certG).all fun b0 =>
    let b := b0 + 1
    let idx := (a - 1) * certG + b0
    let numC := certS * powInt q (b + 2) * factorA
    let denC := powInt d (a + b + 1) * (d - q)
    let lo := vecGet vecC1Lo idx
    let hi := vecGet vecC1Hi idx
    decide (lo * denC ≤ numC) && decide (numC ≤ hi * denC)

def checkAnalyticC1Range (aLo aHi : Nat) : Bool :=
  (List.range (aHi - aLo)).all fun off => checkAnalyticC1Row (aLo + off + 1)

end C38aSAW
