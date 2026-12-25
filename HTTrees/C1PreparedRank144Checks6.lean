module
public import HTTrees.C1PreparedRank144Bounds
@[expose] public section
namespace HTTrees.ForestAnalytic.C1PreparedR144
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem good11 : ([77,78,79,80,81,82,83] : List Nat).all f=true := by
  exact c1Bucket_listAll H E L U t [77,78,79,80,81,82,83] (by decide) (by decide) bucketOK (by decide +kernel) (by decide +kernel)

theorem good12 : ([84,85,86,87,88,89,90] : List Nat).all f=true := by
  exact c1Bucket_listAll H E L U t [84,85,86,87,88,89,90] (by decide) (by decide) bucketOK (by decide +kernel) (by decide +kernel)

end HTTrees.ForestAnalytic.C1PreparedR144
