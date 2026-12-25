module
public import HTTrees.C1ScalarPrepared
@[expose] public section
namespace HTTrees.ForestAnalytic
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def H : Array ℚ := #[(6135495/16777216),(1554849/4194304),(12606937/33554432),(6387659/16777216),(12943829/33554432),(13112365/33554432),(13280823/33554432),(13449103/33554432),(6808553/16777216),(6892369/16777216),(6975953/16777216),(14118523/33554432),(7142251/16777216),(7224881/16777216),(7307113/16777216),(14777821/33554432),(3735119/8388608),(7551063/16777216),(15262711/33554432),(15422171/33554432),(15580455/33554432),(15737513/33554432),(15893299/33554432),(4011943/8388608),(4011943/8388608),(4011943/8388608),(4011943/8388608),(4011943/8388608),(4011943/8388608),(4011943/8388608),(4011943/8388608),(4011943/8388608),(4011943/8388608),(4011943/8388608),(4011943/8388608),(4011943/8388608),(4011943/8388608),(4011943/8388608),(4011943/8388608),(4011943/8388608)]
private def E : Array ℚ := #[(11298357/33554432),(11469497/33554432),(2910379/8388608),(5907147/16777216),(2996927/8388608),(3040409/8388608),(3083989/8388608),(12510547/33554432),(1585661/4194304),(6430031/16777216),(13034753/33554432),(412789/1048576),(13383439/33554432),(13557217/33554432),(6865241/16777216),(13903135/33554432),(7037541/16777216),(7123117/16777216),(14416505/33554432),(1823227/4194304),(7377045/16777216),(7460629/16777216),(15087253/33554432),(15252015/33554432),(15252015/33554432),(15252015/33554432),(15252015/33554432),(15252015/33554432),(15252015/33554432),(15252015/33554432),(15252015/33554432),(15252015/33554432),(15252015/33554432),(15252015/33554432),(15252015/33554432),(15252015/33554432),(15252015/33554432),(15252015/33554432),(15252015/33554432),(15252015/33554432)]
private def t : ℚ := (1512955/4194304)
private theorem hH : ((List.range (max 40 (2*12))).map (c1ReplayRoot 12 1)).toArray = H := by decide +kernel
private theorem hE : ((List.range (max 40 (2*12))).map (c1ReplayRoot 12 2)).toArray = E := by decide +kernel
private theorem ht : c1RowTMax 12=t := by decide +kernel
private def f (i : Nat) : Bool := c1IntervalTest 12 (290+i) H E t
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
theorem c1_rank12_replay_prepared : c1ScalarRowReplay 12=true := c1_prepared_row H E t hH hE ht hCheck
#print axioms c1_rank12_replay_prepared
end HTTrees.ForestAnalytic
