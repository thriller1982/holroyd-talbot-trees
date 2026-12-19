module

public import HTTrees.PrefixFiniteArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked76_0 : prefixRankCheck 76 0 true = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked76_2 : prefixRankCheck 76 2 true = true := by decide +kernel

end HTTrees.ForestAnalytic
