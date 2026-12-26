module

public import C38aSAW.CheckState

@[expose] public section

namespace C38aSAW

theorem state_shard_02 : checkStateRange 1024 2048 = true := by
  decide +kernel

end C38aSAW
