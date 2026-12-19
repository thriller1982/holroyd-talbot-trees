module
public import HTTrees.C1ScalarPrepared
@[expose] public section
namespace HTTrees.ForestAnalytic
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def H : Array ℚ := #[(3142691/8388608),(12670457/33554432),(6385119/16777216),(12870085/33554432),(12969975/33554432),(204217/524288),(6584901/16777216),(6634847/16777216),(13369545/33554432),(13469333/33554432),(13569037/33554432),(6834319/16777216),(3442029/8388608),(13867451/33554432),(13966625/33554432),(7032809/16777216),(3541103/8388608),(7131495/16777216),(7180667/16777216),(3614857/8388608),(14557255/33554432),(7327399/16777216),(3688011/8388608),(928061/2097152),(14945581/33554432),(3760461/8388608),(1892219/4194304),(3808323/8388608),(15328451/33554432),(7711609/16777216),(7758791/16777216),(7805765/16777216),(7852527/16777216),(7899071/16777216),(15890785/33554432),(15982975/33554432),(8037351/16777216),(16165959/33554432),(8128369/16777216),(16347031/33554432)]
private def E : Array ℚ := #[(6003483/16777216),(6054069/16777216),(12209501/33554432),(12311031/33554432),(387897/1048576),(12514497/33554432),(12616385/33554432),(1589793/4194304),(100159/262144),(807649/2097152),(6512209/16777216),(13126431/33554432),(13228399/33554432),(6665151/16777216),(3358029/8388608),(6766911/16777216),(3408849/8388608),(13736819/33554432),(13838071/33554432),(13939131/33554432),(14039981/33554432),(14140601/33554432),(7120487/16777216),(1792635/4194304),(1805113/4194304),(3635107/8388608),(14639637/33554432),(14738513/33554432),(14837043/33554432),(3733803/8388608),(15033005/33554432),(7565205/16777216),(3806853/8388608),(478875/1048576),(15420163/33554432),(969743/2097152),(3902791/8388608),(15705983/33554432),(15800333/33554432),(15894205/33554432)]
private def t : ℚ := (6235591/16777216)
private theorem hH : ((List.range (max 40 (2*20))).map (c1ReplayRoot 20 1)).toArray = H := by decide +kernel
private theorem hE : ((List.range (max 40 (2*20))).map (c1ReplayRoot 20 2)).toArray = E := by decide +kernel
private theorem ht : c1RowTMax 20=t := by decide +kernel
private def f (i : Nat) : Bool := c1IntervalTest 20 (290+i) H E t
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
theorem c1_rank20_replay_prepared : c1ScalarRowReplay 20=true := c1_prepared_row H E t hH hE ht hCheck
#print axioms c1_rank20_replay_prepared
end HTTrees.ForestAnalytic
