module

public import HTTrees.PrefixFiniteArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked93_0 : prefixRankCheck 93 0 true = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked93_2 : prefixRankCheck 93 2 true = true := by decide +kernel

end HTTrees.ForestAnalytic
