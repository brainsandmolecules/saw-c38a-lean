module

public import C38aSAW.CheckC1

@[expose] public section

namespace C38aSAW

theorem c1_shard_04 : checkAnalyticC1Range 48 64 = true := by
  decide +kernel

end C38aSAW
