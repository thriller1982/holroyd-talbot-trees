module
public import HTTrees.C1ScalarPrepared
@[expose] public section
namespace HTTrees.ForestAnalytic
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def H : Array ℚ := #[(12378853/33554432),(3130547/8388608),(6332875/16777216),(6404735/16777216),(3238321/8388608),(6548563/16777216),(3310233/8388608),(13384639/33554432),(6764093/16777216),(13671511/33554432),(13814557/33554432),(6978633/16777216),(7049791/16777216),(7120727/16777216),(3595707/8388608),(1815457/4194304),(7331945/16777216),(3700871/8388608),(14942397/33554432),(7540293/16777216),(3804503/8388608),(959665/2097152),(7745217/16777216),(7812681/16777216),(7879697/16777216),(15892501/33554432),(16024657/33554432),(8077919/16777216),(8077919/16777216),(8077919/16777216),(8077919/16777216),(8077919/16777216),(8077919/16777216),(8077919/16777216),(8077919/16777216),(8077919/16777216),(8077919/16777216),(8077919/16777216),(8077919/16777216),(8077919/16777216)]
private def E : Array ℚ := #[(5777647/16777216),(2925325/8388608),(740491/2097152),(11994887/33554432),(758895/2097152),(12290079/33554432),(12438091/33554432),(6293141/16777216),(12734579/33554432),(6441455/16777216),(3257801/8388608),(25741/65536),(13327405/33554432),(13475179/33554432),(13622647/33554432),(3442437/8388608),(13916421/33554432),(14062609/33554432),(14208255/33554432),(7176653/16777216),(7248855/16777216),(3660355/8388608),(3696097/8388608),(14926571/33554432),(15067927/33554432),(7604209/16777216),(1918501/4194304),(15486661/33554432),(15486661/33554432),(15486661/33554432),(15486661/33554432),(15486661/33554432),(15486661/33554432),(15486661/33554432),(15486661/33554432),(15486661/33554432),(15486661/33554432),(15486661/33554432),(15486661/33554432),(15486661/33554432)]
private def t : ℚ := (12235809/33554432)
private theorem hH : ((List.range (max 40 (2*14))).map (c1ReplayRoot 14 1)).toArray = H := by decide +kernel
private theorem hE : ((List.range (max 40 (2*14))).map (c1ReplayRoot 14 2)).toArray = E := by decide +kernel
private theorem ht : c1RowTMax 14=t := by decide +kernel
private def f (i : Nat) : Bool := c1IntervalTest 14 (290+i) H E t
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
theorem c1_rank14_replay_prepared : c1ScalarRowReplay 14=true := c1_prepared_row H E t hH hE ht hCheck
#print axioms c1_rank14_replay_prepared
end HTTrees.ForestAnalytic
