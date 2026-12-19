module
public import HTTrees.C1ScalarPrepared
@[expose] public section
namespace HTTrees.ForestAnalytic
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def H : Array ℚ := #[(6260643/16777216),(12632243/33554432),(3185829/8388608),(6427237/16777216),(1620711/4194304),(13076925/33554432),(6594079/16777216),(3324839/8388608),(13410491/33554432),(6760767/16777216),(1704057/4194304),(13743231/33554432),(1731729/4194304),(1745529/4194304),(7037203/16777216),(1773041/4194304),(7146987/16777216),(14403321/33554432),(14512345/33554432),(14621025/33554432),(14729339/33554432),(7418633/16777216),(14944787/33554432),(7525941/16777216),(3789633/8388608),(15264721/33554432),(15370431/33554432),(7737823/16777216),(7790175/16777216),(15684531/33554432),(3947043/8388608),(7945631/16777216),(3998447/8388608),(8047869/16777216),(16197101/33554432),(16297867/33554432),(16297867/33554432),(16297867/33554432),(16297867/33554432),(16297867/33554432)]
private def E : Array ℚ := #[(11891199/33554432),(12003931/33554432),(6058461/16777216),(3057535/8388608),(48217/131072),(12457123/33554432),(12570821/33554432),(3171153/8388608),(12798463/33554432),(12912343/33554432),(6513109/16777216),(6570029/16777216),(6626915/16777216),(13367505/33554432),(3370263/8388608),(6797221/16777216),(13707645/33554432),(6910317/16777216),(13933381/33554432),(3511465/8388608),(3539511/8388608),(3567477/8388608),(14381429/33554432),(14492581/33554432),(912709/2097152),(7356847/16777216),(14823611/33554432),(7466537/16777216),(15042065/33554432),(15150565/33554432),(3814639/8388608),(15366021/33554432),(15472945/33554432),(15579313/33554432),(15685109/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432)]
private def t : ℚ := (12410475/33554432)
private theorem hH : ((List.range (max 40 (2*18))).map (c1ReplayRoot 18 1)).toArray = H := by decide +kernel
private theorem hE : ((List.range (max 40 (2*18))).map (c1ReplayRoot 18 2)).toArray = E := by decide +kernel
private theorem ht : c1RowTMax 18=t := by decide +kernel
private def f (i : Nat) : Bool := c1IntervalTest 18 (290+i) H E t
private theorem good0 : ([0,1,2,3,4,5,6] : List Nat).all f=true := by decide +kernel
private theorem good1 : ([7,8,9,10,11,12,13] : List Nat).all f=true := by decide +kernel
private theorem good2 : ([14,15,16,17,18,19,20] : List Nat).all f=true := by decide +kernel
private theorem good3 : ([21,22,23,24,25,26,27] : List Nat).all f=true := by decide +kernel
private theorem good4 : ([28,29,30,31,32,33,34] : List Nat).all f=true := by decide +kernel
private theorem good5 : ([35,36,37,38,39,40,41] : List Nat).all f=true := by decide +kernel
private theorem good6 : ([42,43,44,45,46,47,48] : List Nat).all f=true := by decide +kernel
private theorem good7 : ([49,50,51,52,53,54,55] : List Nat).all f=true := by decide +kernel
private theorem good8 : ([56,57,58,59,60,61,62] : List Nat).all f=true := by decide +kernel
private theorem good9 : ([63,64,65,66,67,68,69] : List Nat).all f=true := by decide +kernel
private theorem good10 : ([70,71,72,73,74,75,76] : List Nat).all f=true := by decide +kernel
private theorem good11 : ([77,78,79,80,81,82,83] : List Nat).all f=true := by decide +kernel
private theorem good12 : ([84,85,86,87,88,89,90] : List Nat).all f=true := by decide +kernel
private theorem good13 : ([91,92,93,94,95,96,97] : List Nat).all f=true := by decide +kernel
private theorem hCheck : (List.range 98).all f=true := by
  change ([0,1,2,3,4,5,6] ++ [7,8,9,10,11,12,13] ++ [14,15,16,17,18,19,20] ++ [21,22,23,24,25,26,27] ++ [28,29,30,31,32,33,34] ++ [35,36,37,38,39,40,41] ++ [42,43,44,45,46,47,48] ++ [49,50,51,52,53,54,55] ++ [56,57,58,59,60,61,62] ++ [63,64,65,66,67,68,69] ++ [70,71,72,73,74,75,76] ++ [77,78,79,80,81,82,83] ++ [84,85,86,87,88,89,90] ++ [91,92,93,94,95,96,97] : List Nat).all f=true
  simp only [List.all_append,good0,good1,good2,good3,good4,good5,good6,good7,good8,good9,good10,good11,good12,good13,Bool.and_self]
theorem c1_rank18_replay_prepared : c1ScalarRowReplay 18=true := c1_prepared_row H E t hH hE ht hCheck
#print axioms c1_rank18_replay_prepared
end HTTrees.ForestAnalytic
