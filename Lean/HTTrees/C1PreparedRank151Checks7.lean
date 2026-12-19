module
public import HTTrees.C1PreparedRank151Bounds
@[expose] public section
namespace HTTrees.ForestAnalytic.C1PreparedR151
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem good13 : ([91,92,93,94,95,96,97] : List Nat).all f=true := by
  exact c1Bucket_listAll H E L U t [91,92,93,94,95,96,97] (by decide) (by decide) bucketOK (by decide +kernel) (by decide +kernel)

end HTTrees.ForestAnalytic.C1PreparedR151
