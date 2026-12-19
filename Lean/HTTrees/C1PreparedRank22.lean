module
public import HTTrees.C1ScalarPrepared
@[expose] public section
namespace HTTrees.ForestAnalytic
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def H : Array ℚ := #[(12611103/33554432),(6350803/16777216),(6396089/16777216),(12882803/33554432),(1621683/4194304),(816509/2097152),(3288707/8388608),(3311375/8388608),(13336143/33554432),(6713371/16777216),(6758641/16777216),(13607747/33554432),(13698123/33554432),(6894197/16777216),(6939273/16777216),(13968565/33554432),(14058437/33554432),(14148149/33554432),(7118843/16777216),(3581759/8388608),(7208093/16777216),(3626281/8388608),(14593837/33554432),(7341157/16777216),(923159/2097152),(7429257/16777216),(14946215/33554432),(3758409/8388608),(7560383/16777216),(15207597/33554432),(7647059/16777216),(480635/1048576),(15466195/33554432),(15551735/33554432),(15636931/33554432),(15721775/33554432),(3951565/8388608),(15890379/33554432),(7987063/16777216),(16057493/33554432),(8070237/16777216),(2027883/4194304),(8152629/16777216),(16387049/33554432)]
private def E : Array ℚ := #[(12100993/33554432),(6096373/16777216),(3071161/8388608),(12376669/33554432),(3117201/8388608),(12561031/33554432),(3163333/8388608),(12745689/33554432),(6419043/16777216),(1616313/4194304),(13022927/33554432),(6557669/16777216),(13207719/33554432),(6650027/16777216),(13392327/33554432),(13484521/33554432),(13576621/33554432),(13668611/33554432),(13760475/33554432),(13852199/33554432),(1742971/4194304),(438599/1048576),(882899/2097152),(14217403/33554432),(14308211/33554432),(14398795/33554432),(7244571/16777216),(14579241/33554432),(7334539/16777216),(3689661/8388608),(14847925/33554432),(933557/2097152),(15025593/33554432),(15113959/33554432),(950125/2097152),(15289707/33554432),(7688535/16777216),(966505/2097152),(7775365/16777216),(15637011/33554432),(3930729/8388608),(15808437/33554432),(248337/524288),(15978301/33554432)]
private def t : ℚ := (12520685/33554432)
private theorem hH : ((List.range (max 40 (2*22))).map (c1ReplayRoot 22 1)).toArray = H := by decide +kernel
private theorem hE : ((List.range (max 40 (2*22))).map (c1ReplayRoot 22 2)).toArray = E := by decide +kernel
private theorem ht : c1RowTMax 22=t := by decide +kernel
private def f (i : Nat) : Bool := c1IntervalTest 22 (290+i) H E t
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
theorem c1_rank22_replay_prepared : c1ScalarRowReplay 22=true := c1_prepared_row H E t hH hE ht hCheck
#print axioms c1_rank22_replay_prepared
end HTTrees.ForestAnalytic
