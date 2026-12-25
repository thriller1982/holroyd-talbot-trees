module

public import HTTrees.PrefixFiniteArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked63_0 : prefixRankCheck 63 0 true = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prefixChecked63_2 : prefixRankCheck 63 2 true = true := by decide +kernel

end HTTrees.ForestAnalytic
