module
public import HTTrees.C1PreparedRank150Bounds
@[expose] public section
namespace HTTrees.ForestAnalytic.C1PreparedR150
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem ht : c1RowTMax 150=t := by decide +kernel
theorem good0 : ([0,1,2,3,4,5,6] : List Nat).all f=true := by
  exact c1Bucket_listAll H E L U t [0,1,2,3,4,5,6] (by decide) (by decide) bucketOK (by decide +kernel) (by decide +kernel)

end HTTrees.ForestAnalytic.C1PreparedR150
