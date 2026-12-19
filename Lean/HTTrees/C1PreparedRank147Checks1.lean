module
public import HTTrees.C1PreparedRank147Bounds
@[expose] public section
namespace HTTrees.ForestAnalytic.C1PreparedR147
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem good1 : ([7,8,9,10,11,12,13] : List Nat).all f=true := by
  exact c1Bucket_listAll H E L U t [7,8,9,10,11,12,13] (by decide) (by decide) bucketOK (by decide +kernel) (by decide +kernel)

theorem good2 : ([14,15,16,17,18,19,20] : List Nat).all f=true := by
  exact c1Bucket_listAll H E L U t [14,15,16,17,18,19,20] (by decide) (by decide) bucketOK (by decide +kernel) (by decide +kernel)

end HTTrees.ForestAnalytic.C1PreparedR147
