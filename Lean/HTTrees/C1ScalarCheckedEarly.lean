module

public import HTTrees.C1ScalarReplay

@[expose] public section

namespace HTTrees.ForestAnalytic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c1_rank3_replay_kernel : c1ScalarRowReplay 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c1_rank4_replay_kernel : c1ScalarRowReplay 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c1_rank5_replay_kernel : c1ScalarRowReplay 5 = true := by decide +kernel

#print axioms c1_rank3_replay_kernel
#print axioms c1_rank4_replay_kernel
#print axioms c1_rank5_replay_kernel

end HTTrees.ForestAnalytic
