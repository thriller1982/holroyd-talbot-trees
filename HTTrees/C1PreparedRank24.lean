module
public import HTTrees.C1ScalarPrepared
@[expose] public section
namespace HTTrees.ForestAnalytic
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def H : Array ℚ := #[(12644619/33554432),(3181871/8388608),(12810403/33554432),(12893365/33554432),(12976357/33554432),(13059367/33554432),(6571191/16777216),(13225389/33554432),(6654189/16777216),(13391335/33554432),(1684281/4194304),(13557107/33554432),(6819949/16777216),(3430653/8388608),(3451309/8388608),(13887759/33554432),(13970171/33554432),(14052461/33554432),(7067309/16777216),(1777079/4194304),(7149247/16777216),(449381/1048576),(14461717/33554432),(14543061/33554432),(14624213/33554432),(14705165/33554432),(3696477/8388608),(14866433/33554432),(14946733/33554432),(15026799/33554432),(15106623/33554432),(7593099/16777216),(15265517/33554432),(3836143/8388608),(3855839/8388608),(1937733/4194304),(1947511/4194304),(15658023/33554432),(7867831/16777216),(1976625/4194304),(15890031/33554432),(15966751/33554432),(16043153/33554432),(8059617/16777216),(16194989/33554432),(8135207/16777216),(16345503/33554432),(8210127/16777216)]
private def E : Array ℚ := #[(6089437/16777216),(6131403/16777216),(3086713/8388608),(12430997/33554432),(12515229/33554432),(12599533/33554432),(1585487/4194304),(12768305/33554432),(12852747/33554432),(12937207/33554432),(6510837/16777216),(13106133/33554432),(13190573/33554432),(3318745/8388608),(6679671/16777216),(6721823/16777216),(1690985/4194304),(13612033/33554432),(13696091/33554432),(3445011/8388608),(1732985/4194304),(3486897/8388608),(14031157/33554432),(14114575/33554432),(14197833/33554432),(1785115/4194304),(14363825/33554432),(3611635/8388608),(7264527/16777216),(7305679/16777216),(14693443/33554432),(3693825/8388608),(14856921/33554432),(1867287/4194304),(15019419/33554432),(15100281/33554432),(7590437/16777216),(1907649/4194304),(7670613/16777216),(3855243/8388608),(15500421/33554432),(15579567/33554432),(15658405/33554432),(15736929/33554432),(15815133/33554432),(15893011/33554432),(15970559/33554432),(4011943/8388608)]
private def t : ℚ := (12561823/33554432)
private theorem hH : ((List.range (max 40 (2*24))).map (c1ReplayRoot 24 1)).toArray = H := by decide +kernel
private theorem hE : ((List.range (max 40 (2*24))).map (c1ReplayRoot 24 2)).toArray = E := by decide +kernel
private theorem ht : c1RowTMax 24=t := by decide +kernel
private def f (i : Nat) : Bool := c1IntervalTest 24 (290+i) H E t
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
theorem c1_rank24_replay_prepared : c1ScalarRowReplay 24=true := c1_prepared_row H E t hH hE ht hCheck
#print axioms c1_rank24_replay_prepared
end HTTrees.ForestAnalytic
