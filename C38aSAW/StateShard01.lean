module

public import C38aSAW.CheckState

@[expose] public section

namespace C38aSAW

theorem state_shard_01 : checkStateRange 0 1024 = true := by
  decide +kernel

end C38aSAW
