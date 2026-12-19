module
public import HTTrees.C1PreparedRank153Bounds
@[expose] public section
namespace HTTrees.ForestAnalytic.C1PreparedR153
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem good7 : ([49,50,51,52,53,54,55] : List Nat).all f=true := by
  exact c1Bucket_listAll H E L U t [49,50,51,52,53,54,55] (by decide) (by decide) bucketOK (by decide +kernel) (by decide +kernel)

theorem good8 : ([56,57,58,59,60,61,62] : List Nat).all f=true := by
  exact c1Bucket_listAll H E L U t [56,57,58,59,60,61,62] (by decide) (by decide) bucketOK (by decide +kernel) (by decide +kernel)

end HTTrees.ForestAnalytic.C1PreparedR153
