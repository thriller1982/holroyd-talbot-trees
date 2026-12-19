module

public import HTTrees.PrefixFiniteArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked135_0 : prefixRankCheck 135 0 false = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked135_1 : prefixRankCheck 135 1 false = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked135_2 : prefixRankCheck 135 2 false = true := by decide +kernel

end HTTrees.ForestAnalytic
