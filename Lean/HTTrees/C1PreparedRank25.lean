module
public import HTTrees.C1ScalarPrepared
@[expose] public section
namespace HTTrees.ForestAnalytic
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def H : Array ℚ := #[(6329669/16777216),(12738847/33554432),(12818405/33554432),(6449001/16777216),(12977627/33554432),(3264317/8388608),(13136915/33554432),(3304139/8388608),(13296181/33554432),(3343945/8388608),(13455341/33554432),(13534855/33554432),(13614311/33554432),(6846849/16777216),(860813/2097152),(13852229/33554432),(1741419/4194304),(14010369/33554432),(3522317/8388608),(7084021/16777216),(1780835/4194304),(14325175/33554432),(7201759/16777216),(14481699/33554432),(454991/1048576),(14637547/33554432),(3678799/8388608),(14792653/33554432),(14869909/33554432),(7473479/16777216),(938987/2097152),(3775101/8388608),(15176787/33554432),(1906617/4194304),(15328843/33554432),(15404503/33554432),(7739955/16777216),(15555057/33554432),(15629941/33554432),(7852277/16777216),(15778893/33554432),(1981619/4194304),(7963363/16777216),(4000053/8388608),(4018351/8388608),(8073149/16777216),(16218891/33554432),(16291179/33554432),(8181579/16777216),(2054353/4194304)]
private def E : Array ℚ := #[(12213005/33554432),(12293505/33554432),(6187053/16777216),(3113699/8388608),(12535563/33554432),(3154099/8388608),(12697281/33554432),(399319/1048576),(3214791/8388608),(6470069/16777216),(13021119/33554432),(13102095/33554432),(6591527/16777216),(6631993/16777216),(13344879/33554432),(6712861/16777216),(13506505/33554432),(849201/2097152),(6833923/16777216),(13748383/33554432),(6914409/16777216),(3477285/8388608),(3497335/8388608),(14069409/33554432),(1768667/4194304),(1778639/4194304),(14308729/33554432),(14388177/33554432),(1808431/4194304),(7273267/16777216),(14625425/33554432),(14704115/33554432),(14782595/33554432),(7430429/16777216),(933681/2097152),(15016703/33554432),(15094271/33554432),(15171593/33554432),(1906083/4194304),(3831369/8388608),(1925253/4194304),(7739151/16777216),(60759/131072),(15630025/33554432),(15705459/33554432),(7890301/16777216),(15855449/33554432),(7964997/16777216),(16004235/33554432),(8039083/16777216)]
private def t : ℚ := (12579891/33554432)
private theorem hH : ((List.range (max 40 (2*25))).map (c1ReplayRoot 25 1)).toArray = H := by decide +kernel
private theorem hE : ((List.range (max 40 (2*25))).map (c1ReplayRoot 25 2)).toArray = E := by decide +kernel
private theorem ht : c1RowTMax 25=t := by decide +kernel
private def f (i : Nat) : Bool := c1IntervalTest 25 (290+i) H E t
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
theorem c1_rank25_replay_prepared : c1ScalarRowReplay 25=true := c1_prepared_row H E t hH hE ht hCheck
#print axioms c1_rank25_replay_prepared
end HTTrees.ForestAnalytic
