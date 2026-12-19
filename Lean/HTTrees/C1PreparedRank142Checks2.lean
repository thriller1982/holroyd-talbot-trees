module
public import HTTrees.C1PreparedRank142Bounds
@[expose] public section
namespace HTTrees.ForestAnalytic.C1PreparedR142
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem good3 : ([21,22,23,24,25,26,27] : List Nat).all f=true := by
  exact c1Bucket_listAll H E L U t [21,22,23,24,25,26,27] (by decide) (by decide) bucketOK (by decide +kernel) (by decide +kernel)

theorem good4 : ([28,29,30,31,32,33,34] : List Nat).all f=true := by
  exact c1Bucket_listAll H E L U t [28,29,30,31,32,33,34] (by decide) (by decide) bucketOK (by decide +kernel) (by decide +kernel)

end HTTrees.ForestAnalytic.C1PreparedR142
