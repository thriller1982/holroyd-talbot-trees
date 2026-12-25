module
public import HTTrees.C1ScalarPrepared
@[expose] public section
namespace HTTrees.ForestAnalytic
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def H : Array ℚ := #[(12329181/33554432),(12483789/33554432),(6319337/16777216),(12793751/33554432),(12948937/33554432),(6552075/16777216),(13259311/33554432),(3353585/8388608),(13569159/33554432),(13723695/33554432),(6938937/16777216),(14031625/33554432),(886555/2097152),(7168787/16777216),(3622411/8388608),(7320515/16777216),(14791675/33554432),(3735381/8388608),(15090527/33554432),(7619317/16777216),(1923225/4194304),(15531983/33554432),(15677143/33554432),(15821243/33554432),(1995531/4194304),(1006633/2097152),(1006633/2097152),(1006633/2097152),(1006633/2097152),(1006633/2097152),(1006633/2097152),(1006633/2097152),(1006633/2097152),(1006633/2097152),(1006633/2097152),(1006633/2097152),(1006633/2097152),(1006633/2097152),(1006633/2097152),(1006633/2097152)]
private def E : Array ℚ := #[(5718621/16777216),(11594833/33554432),(11753113/33554432),(2977997/8388608),(12071363/33554432),(12231143/33554432),(12391235/33554432),(12551545/33554432),(12711981/33554432),(12872451/33554432),(13032865/33554432),(824571/2097152),(13353179/33554432),(6756455/16777216),(13672249/33554432),(6915559/16777216),(13989443/33554432),(14147151/33554432),(14304175/33554432),(14460449/33554432),(14615911/33554432),(7385251/16777216),(14924169/33554432),(7538429/16777216),(7614261/16777216),(15379115/33554432),(15379115/33554432),(15379115/33554432),(15379115/33554432),(15379115/33554432),(15379115/33554432),(15379115/33554432),(15379115/33554432),(15379115/33554432),(15379115/33554432),(15379115/33554432),(15379115/33554432),(15379115/33554432),(15379115/33554432),(15379115/33554432)]
private def t : ℚ := (3043733/8388608)
private theorem hH : ((List.range (max 40 (2*13))).map (c1ReplayRoot 13 1)).toArray = H := by decide +kernel
private theorem hE : ((List.range (max 40 (2*13))).map (c1ReplayRoot 13 2)).toArray = E := by decide +kernel
private theorem ht : c1RowTMax 13=t := by decide +kernel
private def f (i : Nat) : Bool := c1IntervalTest 13 (290+i) H E t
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
theorem c1_rank13_replay_prepared : c1ScalarRowReplay 13=true := c1_prepared_row H E t hH hE ht hCheck
#print axioms c1_rank13_replay_prepared
end HTTrees.ForestAnalytic
