module
public import HTTrees.C1ScalarPrepared
@[expose] public section
namespace HTTrees.ForestAnalytic
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def H : Array ℚ := #[(12547351/33554432),(12652375/33554432),(3189375/8388608),(12862699/33554432),(3241987/8388608),(13073219/33554432),(13178489/33554432),(3320933/8388608),(3347231/8388608),(1686755/4194304),(849941/2097152),(13703949/33554432),(1726087/4194304),(13913275/33554432),(14017663/33554432),(14121839/33554432),(14225781/33554432),(7164735/16777216),(7216443/16777216),(14536009/33554432),(3659705/8388608),(7370651/16777216),(14843437/33554432),(14945207/33554432),(7523299/16777216),(1893449/4194304),(953011/2097152),(7674167/16777216),(15448053/33554432),(1943415/4194304),(15646121/33554432),(7872223/16777216),(7921141/16777216),(15939619/33554432),(8018223/16777216),(16132755/33554432),(16228535/33554432),(8161889/16777216),(8161889/16777216),(8161889/16777216)]
private def E : Array ℚ := #[(11952245/33554432),(6029443/16777216),(12165749/33554432),(6136403/16777216),(12380029/33554432),(12487389/33554432),(6297429/16777216),(12702409/33554432),(12810013/33554432),(3229411/8388608),(6512637/16777216),(3283219/8388608),(13240425/33554432),(13347893/33554432),(13455255/33554432),(13562487/33554432),(3417391/8388608),(13776461/33554432),(13883155/33554432),(1748703/4194304),(3523961/8388608),(14201795/33554432),(14307455/33554432),(14412803/33554432),(14517821/33554432),(1827811/4194304),(14726787/33554432),(14830699/33554432),(233347/524288),(15037297/33554432),(7569975/16777216),(15242153/33554432),(15343891/33554432),(7722575/16777216),(7772959/16777216),(15646181/33554432),(1968241/4194304),(15845149/33554432),(15845149/33554432),(15845149/33554432)]
private def t : ℚ := (12442453/33554432)
private theorem hH : ((List.range (max 40 (2*19))).map (c1ReplayRoot 19 1)).toArray = H := by decide +kernel
private theorem hE : ((List.range (max 40 (2*19))).map (c1ReplayRoot 19 2)).toArray = E := by decide +kernel
private theorem ht : c1RowTMax 19=t := by decide +kernel
private def f (i : Nat) : Bool := c1IntervalTest 19 (290+i) H E t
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
theorem c1_rank19_replay_prepared : c1ScalarRowReplay 19=true := c1_prepared_row H E t hH hE ht hCheck
#print axioms c1_rank19_replay_prepared
end HTTrees.ForestAnalytic
