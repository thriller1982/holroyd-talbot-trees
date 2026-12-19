module

public import HTTrees.PrefixFiniteArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked156_0 : prefixRankCheck 156 0 false = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked156_1 : prefixRankCheck 156 1 false = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked156_2 : prefixRankCheck 156 2 false = true := by decide +kernel

end HTTrees.ForestAnalytic
