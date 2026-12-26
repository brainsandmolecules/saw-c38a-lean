module

public import C38aSAW.CheckState

@[expose] public section

namespace C38aSAW

theorem state_shard_03 : checkStateRange 2048 3072 = true := by
  decide +kernel

end C38aSAW
