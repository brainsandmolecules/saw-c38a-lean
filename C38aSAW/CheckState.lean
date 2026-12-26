module

public import C38aSAW.Core
public import C38aSAW.Params
public import C38aSAW.DataU
public import C38aSAW.DataV
public import C38aSAW.DataKU

@[expose] public section

namespace C38aSAW

def vecUFn (i : Fin 4096) : Int := vecGet vecU i.val
def vecVFn (i : Fin 4096) : Int := vecGet vecV i.val
def vecKUFn (i : Fin 4096) : Int := vecGet vecKU i.val

def eLoFn (i : Fin 4096) : Int :=
  (certS * vecVFn i + certF * vecKUFn i - certF * vecUFn i) / certS

def checkStateRange (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun offset =>
    let i := lo + offset
    let ui := vecGet vecU i
    let vi := vecGet vecV i
    let kui := vecGet vecKU i
    decide (0 < ui) &&
    decide (0 < certS * vi + certF * kui - certF * ui) &&
    decide ((certRDen - certRNum) * certF * ui ≤ certRDen * certS * vi)

end C38aSAW
