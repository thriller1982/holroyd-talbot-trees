module

public import HTTrees.C1ScalarReplay

@[expose] public section

namespace HTTrees.ForestAnalytic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem c1_rank7_replay_kernel : c1ScalarRowReplay 7 = true := by decide +kernel
#print axioms c1_rank7_replay_kernel

end HTTrees.ForestAnalytic
