module

public import C38aSAW.CheckC1

@[expose] public section

namespace C38aSAW

theorem c1_shard_01 : checkAnalyticC1Range 0 16 = true := by
  decide +kernel

end C38aSAW
