module

public import C38aSAW.CheckRes
import C38aSAW.ResShard02

@[expose] public section

namespace C38aSAW

theorem res_shard_03 : resolventSliceSum 32 48 = shardRes03 := by
  decide +kernel

end C38aSAW
