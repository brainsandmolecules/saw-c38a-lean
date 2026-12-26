module

public import C38aSAW.CheckC1

@[expose] public section

namespace C38aSAW

theorem c1_shard_03 : checkAnalyticC1Range 32 48 = true := by
  decide +kernel

end C38aSAW
