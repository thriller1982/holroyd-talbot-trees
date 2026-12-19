module
public import HTTrees.C1ScalarPrepared
@[expose] public section
namespace HTTrees.ForestAnalytic
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def H : Array ℚ := #[(12015855/33554432),(12241307/33554432),(12467527/33554432),(3173563/8388608),(3230305/8388608),(821761/2097152),(6687435/16777216),(6800531/16777216),(1728315/4194304),(878189/2097152),(14274365/33554432),(7248173/16777216),(14716783/33554432),(7467753/16777216),(15152359/33554432),(15367197/33554432),(7789945/16777216),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432),(15790321/33554432)]
private def E : Array ℚ := #[(2670547/8388608),(10912169/33554432),(11144311/33554432),(11378309/33554432),(11613855/33554432),(11850633/33554432),(12088331/33554432),(6163317/16777216),(12565235/33554432),(1600479/4194304),(13042133/33554432),(13279857/33554432),(13516735/33554432),(214883/524288),(13986949/33554432),(7109911/16777216),(3612731/8388608),(14680065/33554432),(14680065/33554432),(14680065/33554432),(14680065/33554432),(14680065/33554432),(14680065/33554432),(14680065/33554432),(14680065/33554432),(14680065/33554432),(14680065/33554432),(14680065/33554432),(14680065/33554432),(14680065/33554432),(14680065/33554432),(14680065/33554432),(14680065/33554432),(14680065/33554432),(14680065/33554432),(14680065/33554432),(14680065/33554432),(14680065/33554432),(14680065/33554432),(14680065/33554432)]
private def t : ℚ := (11791437/33554432)
private theorem hH : ((List.range (max 40 (2*9))).map (c1ReplayRoot 9 1)).toArray = H := by decide +kernel
private theorem hE : ((List.range (max 40 (2*9))).map (c1ReplayRoot 9 2)).toArray = E := by decide +kernel
private theorem ht : c1RowTMax 9=t := by decide +kernel
private def f (i : Nat) : Bool := c1IntervalTest 9 (290+i) H E t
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
theorem c1_rank9_replay_prepared : c1ScalarRowReplay 9=true := c1_prepared_row H E t hH hE ht hCheck
#print axioms c1_rank9_replay_prepared
end HTTrees.ForestAnalytic
