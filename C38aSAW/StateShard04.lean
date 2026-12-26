module

public import C38aSAW.CheckState

@[expose] public section

namespace C38aSAW

theorem state_shard_04 : checkStateRange 3072 4096 = true := by
  decide +kernel

end C38aSAW
