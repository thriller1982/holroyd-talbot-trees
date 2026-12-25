module

public import HTTrees.PrefixFiniteArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked162_0 : prefixRankCheck 162 0 false = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked162_1 : prefixRankCheck 162 1 false = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked162_2 : prefixRankCheck 162 2 false = true := by decide +kernel

end HTTrees.ForestAnalytic
