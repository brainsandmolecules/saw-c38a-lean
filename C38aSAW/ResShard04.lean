module

public import C38aSAW.CheckRes
import C38aSAW.ResShard03

@[expose] public section

namespace C38aSAW

theorem res_shard_04 : resolventSliceSum 48 64 = shardRes04 := by
  decide +kernel

end C38aSAW
