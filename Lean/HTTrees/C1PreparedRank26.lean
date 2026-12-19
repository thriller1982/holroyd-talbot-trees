module
public import HTTrees.C1ScalarPrepared
@[expose] public section
namespace HTTrees.ForestAnalytic
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def H : Array ℚ := #[(6336455/16777216),(12749323/33554432),(6412891/16777216),(12902277/33554432),(3244699/8388608),(13055331/33554432),(13131873/33554432),(6604205/16777216),(6642467/16777216),(3340359/8388608),(13437905/33554432),(3378583/8388608),(13590709/33554432),(13667027/33554432),(13743275/33554432),(13819447/33554432),(3473883/8388608),(6985761/16777216),(14047409/33554432),(14123185/33554432),(7099421/16777216),(14274371/33554432),(14349765/33554432),(1803127/4194304),(3625029/8388608),(14575059/33554432),(14649837/33554432),(3681111/8388608),(14798871/33554432),(7436557/16777216),(3736791/8388608),(1877627/4194304),(15094665/33554432),(15168103/33554432),(3810331/8388608),(15314325/33554432),(7693549/16777216),(15459639/33554432),(7765971/16777216),(15604003/33554432),(15675817/33554432),(7873689/16777216),(3954671/8388608),(15889729/33554432),(7980255/16777216),(8015511/16777216),(16101261/33554432),(16171225/33554432),(16240909/33554432),(8155155/16777216),(16379425/33554432),(16448251/33554432)]
private def E : Array ℚ := #[(12244437/33554432),(6160887/16777216),(12399201/33554432),(3119177/8388608),(3138571/8388608),(12631919/33554432),(12709601/33554432),(6393661/16777216),(6432535/16777216),(12942835/33554432),(6510303/16777216),(6549187/16777216),(205877/524288),(13253859/33554432),(13331557/33554432),(13409211/33554432),(3371703/8388608),(13564351/33554432),(13641819/33554432),(13719205/33554432),(6898251/16777216),(13873699/33554432),(13950789/33554432),(14027763/33554432),(14104611/33554432),(7090663/16777216),(3564475/8388608),(14334325/33554432),(450331/1048576),(14486695/33554432),(14562625/33554432),(1829797/4194304),(3678485/8388608),(14789311/33554432),(7432241/16777216),(7469723/16777216),(15014197/33554432),(1886091/4194304),(7581517/16777216),(7618555/16777216),(3827737/8388608),(15384545/33554432),(7728947/16777216),(15530991/33554432),(7801915/16777216),(1959551/4194304),(15748719/33554432),(15820759/33554432),(15892523/33554432),(15964009/33554432),(4008803/8388608),(1006633/2097152)]
private def t : ℚ := (12596551/33554432)
private theorem hH : ((List.range (max 40 (2*26))).map (c1ReplayRoot 26 1)).toArray = H := by decide +kernel
private theorem hE : ((List.range (max 40 (2*26))).map (c1ReplayRoot 26 2)).toArray = E := by decide +kernel
private theorem ht : c1RowTMax 26=t := by decide +kernel
private def f (i : Nat) : Bool := c1IntervalTest 26 (290+i) H E t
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
theorem c1_rank26_replay_prepared : c1ScalarRowReplay 26=true := c1_prepared_row H E t hH hE ht hCheck
#print axioms c1_rank26_replay_prepared
end HTTrees.ForestAnalytic
