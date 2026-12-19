module
public import HTTrees.C1PreparedRank141Bounds
@[expose] public section
namespace HTTrees.ForestAnalytic.C1PreparedR141
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem good9 : ([63,64,65,66,67,68,69] : List Nat).all f=true := by
  exact c1Bucket_listAll H E L U t [63,64,65,66,67,68,69] (by decide) (by decide) bucketOK (by decide +kernel) (by decide +kernel)

theorem good10 : ([70,71,72,73,74,75,76] : List Nat).all f=true := by
  exact c1Bucket_listAll H E L U t [70,71,72,73,74,75,76] (by decide) (by decide) bucketOK (by decide +kernel) (by decide +kernel)

end HTTrees.ForestAnalytic.C1PreparedR141
