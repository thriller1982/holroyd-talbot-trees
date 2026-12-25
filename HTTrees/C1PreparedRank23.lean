module
public import HTTrees.C1ScalarPrepared
@[expose] public section
namespace HTTrees.ForestAnalytic
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def H : Array ℚ := #[(12628601/33554432),(3178779/8388608),(6400847/16777216),(6444159/16777216),(12974975/33554432),(13061651/33554432),(13148331/33554432),(6617501/16777216),(13321649/33554432),(13408259/33554432),(13494819/33554432),(6790657/16777216),(13667733/33554432),(13754061/33554432),(6920143/16777216),(13926397/33554432),(14012379/33554432),(7049111/16777216),(14183913/33554432),(14269441/33554432),(7177397/16777216),(7219981/16777216),(14524933/33554432),(7304849/16777216),(14694245/33554432),(7389283/16777216),(14862649/33554432),(7473243/16777216),(3757517/8388608),(7556693/16777216),(15196431/33554432),(7639597/16777216),(15361669/33554432),(7721923/16777216),(1940715/4194304),(7803641/16777216),(15688525/33554432),(3942361/8388608),(15850031/33554432),(15930281/33554432),(4002547/8388608),(8044873/16777216),(8084475/16777216),(16247795/33554432),(16326277/33554432),(16404389/33554432)]
private def E : Array ℚ := #[(758855/2097152),(12229349/33554432),(6158573/16777216),(193829/524288),(6246531/16777216),(6290575/16777216),(1583663/4194304),(3189377/8388608),(3211437/8388608),(12934009/33554432),(13022275/33554432),(13110531/33554432),(13198763/33554432),(13286957/33554432),(13375097/33554432),(13463171/33554432),(13551163/33554432),(13639061/33554432),(13726851/33554432),(13814519/33554432),(6951027/16777216),(13989441/33554432),(3519167/8388608),(3540931/8388608),(14250597/33554432),(7168637/16777216),(14423745/33554432),(7254999/16777216),(14596023/33554432),(7340905/16777216),(14767347/33554432),(14852627/33554432),(7468819/16777216),(3755593/8388608),(15106819/33554432),(3797743/8388608),(7637411/16777216),(15358361/33554432),(15441581/33554432),(15524475/33554432),(3901759/8388608),(15689257/33554432),(15771131/33554432),(15852653/33554432),(15933817/33554432),(2001827/4194304)]
private def t : ℚ := (12542161/33554432)
private theorem hH : ((List.range (max 40 (2*23))).map (c1ReplayRoot 23 1)).toArray = H := by decide +kernel
private theorem hE : ((List.range (max 40 (2*23))).map (c1ReplayRoot 23 2)).toArray = E := by decide +kernel
private theorem ht : c1RowTMax 23=t := by decide +kernel
private def f (i : Nat) : Bool := c1IntervalTest 23 (290+i) H E t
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
theorem c1_rank23_replay_prepared : c1ScalarRowReplay 23=true := c1_prepared_row H E t hH hE ht hCheck
#print axioms c1_rank23_replay_prepared
end HTTrees.ForestAnalytic
