module

public import C38aSAW.CheckC1

@[expose] public section

namespace C38aSAW

theorem c1_shard_02 : checkAnalyticC1Range 16 32 = true := by
  decide +kernel

end C38aSAW
