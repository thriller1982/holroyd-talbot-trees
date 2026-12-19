module
public import HTTrees.C1ScalarPrepared
@[expose] public section
namespace HTTrees.ForestAnalytic
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def H : Array ℚ := #[(12118489/33554432),(6160395/16777216),(6261831/16777216),(12726913/33554432),(6465179/16777216),(3283453/8388608),(6668547/16777216),(6770015/16777216),(13742451/33554432),(13944193/33554432),(14145103/33554432),(1793129/4194304),(14543841/33554432),(7370699/16777216),(7468791/16777216),(7566139/16777216),(3831345/8388608),(15516793/33554432),(3926607/8388608),(15894205/33554432),(15894205/33554432),(15894205/33554432),(15894205/33554432),(15894205/33554432),(15894205/33554432),(15894205/33554432),(15894205/33554432),(15894205/33554432),(15894205/33554432),(15894205/33554432),(15894205/33554432),(15894205/33554432),(15894205/33554432),(15894205/33554432),(15894205/33554432),(15894205/33554432),(15894205/33554432),(15894205/33554432),(15894205/33554432),(15894205/33554432)]
private def E : Array ℚ := #[(683215/2097152),(11137891/33554432),(2836473/8388608),(11555225/33554432),(5882835/16777216),(11977005/33554432),(12189009/33554432),(6200731/16777216),(6307073/16777216),(400839/1048576),(50935/131072),(13251481/33554432),(13463019/33554432),(13673787/33554432),(13883609/33554432),(440385/1048576),(3574941/8388608),(7252897/16777216),(7355137/16777216),(14913081/33554432),(14913081/33554432),(14913081/33554432),(14913081/33554432),(14913081/33554432),(14913081/33554432),(14913081/33554432),(14913081/33554432),(14913081/33554432),(14913081/33554432),(14913081/33554432),(14913081/33554432),(14913081/33554432),(14913081/33554432),(14913081/33554432),(14913081/33554432),(14913081/33554432),(14913081/33554432),(14913081/33554432),(14913081/33554432),(14913081/33554432)]
private def t : ℚ := (11916949/33554432)
private theorem hH : ((List.range (max 40 (2*10))).map (c1ReplayRoot 10 1)).toArray = H := by decide +kernel
private theorem hE : ((List.range (max 40 (2*10))).map (c1ReplayRoot 10 2)).toArray = E := by decide +kernel
private theorem ht : c1RowTMax 10=t := by decide +kernel
private def f (i : Nat) : Bool := c1IntervalTest 10 (290+i) H E t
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
theorem c1_rank10_replay_prepared : c1ScalarRowReplay 10=true := c1_prepared_row H E t hH hE ht hCheck
#print axioms c1_rank10_replay_prepared
end HTTrees.ForestAnalytic
