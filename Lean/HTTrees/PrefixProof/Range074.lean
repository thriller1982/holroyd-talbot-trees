module

public import HTTrees.PrefixFiniteArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked74_0 : prefixRankCheck 74 0 true = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked74_2 : prefixRankCheck 74 2 true = true := by decide +kernel

end HTTrees.ForestAnalytic
