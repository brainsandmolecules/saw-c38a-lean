module

public import C38aSAW.CheckRes
import C38aSAW.ResShard01

@[expose] public section

namespace C38aSAW

theorem res_shard_02 : resolventSliceSum 16 32 = shardRes02 := by
  decide +kernel

end C38aSAW
