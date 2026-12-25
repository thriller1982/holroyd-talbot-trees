module
public import HTTrees.C1ScalarPrepared
@[expose] public section
namespace HTTrees.ForestAnalytic
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def H : Array ℚ := #[(6246045/16777216),(12609691/33554432),(12727425/33554432),(6422629/16777216),(810197/2097152),(13081073/33554432),(1649873/4194304),(6658425/16777216),(6717319/16777216),(13552313/33554432),(13669841/33554432),(1723399/4194304),(3476083/8388608),(14021231/33554432),(14137859/33554432),(14254187/33554432),(14370185/33554432),(14485827/33554432),(14601085/33554432),(14715935/33554432),(14830351/33554432),(7472155/16777216),(15057789/33554432),(15170765/33554432),(15283219/33554432),(15395131/33554432),(15506481/33554432),(15617251/33554432),(15727425/33554432),(7918493/16777216),(249155/524288),(16054211/33554432),(16161847/33554432),(1016801/2097152),(1016801/2097152),(1016801/2097152),(1016801/2097152),(1016801/2097152),(1016801/2097152),(1016801/2097152)]
private def E : Array ℚ := #[(5911333/16777216),(2985555/8388608),(6031041/16777216),(12182211/33554432),(12302569/33554432),(12423113/33554432),(6271903/16777216),(12664607/33554432),(3196369/8388608),(12906375/33554432),(13027265/33554432),(13148109/33554432),(13268869/33554432),(3347377/8388608),(13509991/33554432),(3407571/8388608),(6875175/16777216),(13870159/33554432),(3497419/8388608),(14108871/33554432),(14227713/33554432),(3586543/8388608),(7232111/16777216),(14581833/33554432),(14698981/33554432),(1851955/4194304),(14931785/33554432),(7523697/16777216),(15162445/33554432),(7638459/16777216),(1923849/4194304),(969003/2097152),(7808335/16777216),(15728641/33554432),(15728641/33554432),(15728641/33554432),(15728641/33554432),(15728641/33554432),(15728641/33554432),(15728641/33554432)]
private def t : ℚ := (12374661/33554432)
private theorem hH : ((List.range (max 40 (2*17))).map (c1ReplayRoot 17 1)).toArray = H := by decide +kernel
private theorem hE : ((List.range (max 40 (2*17))).map (c1ReplayRoot 17 2)).toArray = E := by decide +kernel
private theorem ht : c1RowTMax 17=t := by decide +kernel
private def f (i : Nat) : Bool := c1IntervalTest 17 (290+i) H E t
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
theorem c1_rank17_replay_prepared : c1ScalarRowReplay 17=true := c1_prepared_row H E t hH hE ht hCheck
#print axioms c1_rank17_replay_prepared
end HTTrees.ForestAnalytic
