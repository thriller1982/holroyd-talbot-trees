module

public import HTTrees.PrefixFiniteArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked60_0 : prefixRankCheck 60 0 true = true := by decide +kernel

end HTTrees.ForestAnalytic
