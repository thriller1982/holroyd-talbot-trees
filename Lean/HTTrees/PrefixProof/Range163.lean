module

public import HTTrees.PrefixFiniteArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked163_0 : prefixRankCheck 163 0 false = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked163_1 : prefixRankCheck 163 1 false = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked163_2 : prefixRankCheck 163 2 false = true := by decide +kernel

end HTTrees.ForestAnalytic
