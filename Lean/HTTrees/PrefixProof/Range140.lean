module

public import HTTrees.PrefixFiniteArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked140_0 : prefixRankCheck 140 0 false = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked140_1 : prefixRankCheck 140 1 false = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked140_2 : prefixRankCheck 140 2 false = true := by decide +kernel

end HTTrees.ForestAnalytic
