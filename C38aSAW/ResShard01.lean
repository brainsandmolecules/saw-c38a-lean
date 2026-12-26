module

public import C38aSAW.CheckRes

@[expose] public section

namespace C38aSAW

theorem res_shard_01 : resolventSliceSum 0 16 = shardRes01 := by
  decide +kernel

end C38aSAW
