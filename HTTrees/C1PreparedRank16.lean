module
public import HTTrees.C1ScalarPrepared
@[expose] public section
namespace HTTrees.ForestAnalytic
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def H : Array ℚ := #[(6229583/16777216),(6292127/16777216),(12709499/33554432),(12834859/33554432),(12960289/33554432),(6542873/16777216),(3302797/8388608),(13336571/33554432),(420683/1048576),(6793501/16777216),(428499/1048576),(3459179/8388608),(13961209/33554432),(14085409/33554432),(14209281/33554432),(7166395/16777216),(7227951/16777216),(14578587/33554432),(3675203/8388608),(14822547/33554432),(3735941/8388608),(3766109/8388608),(1898067/4194304),(1913005/4194304),(15422923/33554432),(15541165/33554432),(7829371/16777216),(3943909/8388608),(15891827/33554432),(8003649/16777216),(16122033/33554432),(1014751/2097152),(1014751/2097152),(1014751/2097152),(1014751/2097152),(1014751/2097152),(1014751/2097152),(1014751/2097152),(1014751/2097152),(1014751/2097152)]
private def E : Array ℚ := #[(11745179/33554432),(11872427/33554432),(3000011/8388608),(3031995/8388608),(3064047/8388608),(12384619/33554432),(12513223/33554432),(6320977/16777216),(3192691/8388608),(12899605/33554432),(13028431/33554432),(3289299/8388608),(13285855/33554432),(13414365/33554432),(6771341/16777216),(3417691/8388608),(6899285/16777216),(6963031/16777216),(14053199/33554432),(7089973/16777216),(7153133/16777216),(14432125/33554432),(14557489/33554432),(14682327/33554432),(14806609/33554432),(116643/262144),(15053387/33554432),(15175831/33554432),(7648805/16777216),(7709351/16777216),(3884771/8388608),(15658735/33554432),(15658735/33554432),(15658735/33554432),(15658735/33554432),(15658735/33554432),(15658735/33554432),(15658735/33554432),(15658735/33554432),(15658735/33554432)]
private def t : ℚ := (1541785/4194304)
private theorem hH : ((List.range (max 40 (2*16))).map (c1ReplayRoot 16 1)).toArray = H := by decide +kernel
private theorem hE : ((List.range (max 40 (2*16))).map (c1ReplayRoot 16 2)).toArray = E := by decide +kernel
private theorem ht : c1RowTMax 16=t := by decide +kernel
private def f (i : Nat) : Bool := c1IntervalTest 16 (290+i) H E t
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
theorem c1_rank16_replay_prepared : c1ScalarRowReplay 16=true := c1_prepared_row H E t hH hE ht hCheck
#print axioms c1_rank16_replay_prepared
end HTTrees.ForestAnalytic
