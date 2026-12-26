module

/-!
# C38aSAW.Params: Scalar Certificate Constants and 12-Level Binary-Trie Lookup

Auto-generated from verified `cert_38a.json` (SHA-256 `4eaa2bf24366667c877c0b250cb18ac4560c3cf1a66c2da43979431670c8bf9e`).
-/

@[expose] public section

namespace C38aSAW

def certS : Int := 72057594037927936
def certFugDen : Int := 18446744073709551616
def certG : Nat := 64
def certN : Nat := 4096
def certQ0 : Int := 7005181359400581633
def certQ1 : Int := 7005132500000000000
def certQNew : Int := 7005116370000000000
def tir2026V2Q : Int := 7005132100000000000
def certF : Int := 65602298971385613
def certRNum : Int := 944292
def certRDen : Int := 1000000
def certKStage : Nat := 500
def certLRes : Nat := 250
def certRStage : Nat := 249
def certLamNum : Int := 16313
def certLamDen : Int := 100000
def claimedLbNum : Int := 263332443
def claimedLbDen : Int := 100000000
def certB1Lo : Int := 60870798302712478
def certB1Hi : Int := 60870798302713434
def certMLo : Int := 71497531071717491
def certZLo : Int := 571834634457914
def certExtLo : Int := 5526677542219
def certCorrLo : Int := 33943714786072
def shardRes01 : Int := 380949279761372835779002662591
def shardRes02 : Int := 459723202438565678480727855983
def shardRes03 : Int := 269508108234061713406191185704
def shardRes04 : Int := 112771350780199640902711692060

inductive VecTree where
  | leaf (v : Int)
  | node (l r : VecTree)

def vecTreeGet : VecTree → Nat → Nat → Int
  | .leaf v, _, _ => v
  | .node l _, m, 0 => vecTreeGet l m 0
  | .node l r, m, b + 1 =>
    if m.testBit b then vecTreeGet r m b else vecTreeGet l m b

def vecGet (t : VecTree) (i : Nat) : Int :=
  vecTreeGet t i 12

end C38aSAW
