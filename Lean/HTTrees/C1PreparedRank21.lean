module
public import HTTrees.C1ScalarPrepared
@[expose] public section
namespace HTTrees.ForestAnalytic
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def H : Array ℚ := #[(6295955/16777216),(6343393/16777216),(3195435/8388608),(12876753/33554432),(12971805/33554432),(6533439/16777216),(13161953/33554432),(13257013/33554432),(13352037/33554432),(6723505/16777216),(1692739/4194304),(13636727/33554432),(13731437/33554432),(13826025/33554432),(13920475/33554432),(14014771/33554432),(440903/1048576),(14202835/33554432),(14296573/33554432),(14390095/33554432),(14483387/33554432),(14576435/33554432),(14669225/33554432),(14761743/33554432),(14853977/33554432),(14945915/33554432),(1879693/4194304),(15128853/33554432),(7609915/16777216),(15310465/33554432),(3850187/8388608),(3872667/8388608),(1947527/4194304),(15669383/33554432),(15758159/33554432),(15846537/33554432),(15934509/33554432),(8011033/16777216),(8054601/16777216),(8097955/16777216),(2035273/4194304),(1023001/2097152)]
private def E : Array ℚ := #[(1507037/4194304),(12152529/33554432),(12248929/33554432),(12345473/33554432),(12442143/33554432),(12538917/33554432),(12635775/33554432),(1591587/4194304),(12829661/33554432),(1615831/4194304),(13023639/33554432),(6560307/16777216),(826097/2097152),(3328609/8388608),(6705623/16777216),(3376991/8388608),(6802285/16777216),(13701049/33554432),(13797381/33554432),(6946775/16777216),(6994769/16777216),(14085331/33554432),(7090455/16777216),(14276261/33554432),(14371369/33554432),(14466219/33554432),(3640199/8388608),(14655087/33554432),(14749077/33554432),(14842755/33554432),(3734027/8388608),(7514561/16777216),(3780447/8388608),(15214093/33554432),(15306027/33554432),(15397579/33554432),(3872185/8388608),(3894875/8388608),(7834925/16777216),(15759781/33554432),(7924643/16777216),(3984589/8388608)]
private def t : ℚ := (12497131/33554432)
private theorem hH : ((List.range (max 40 (2*21))).map (c1ReplayRoot 21 1)).toArray = H := by decide +kernel
private theorem hE : ((List.range (max 40 (2*21))).map (c1ReplayRoot 21 2)).toArray = E := by decide +kernel
private theorem ht : c1RowTMax 21=t := by decide +kernel
private def f (i : Nat) : Bool := c1IntervalTest 21 (290+i) H E t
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
theorem c1_rank21_replay_prepared : c1ScalarRowReplay 21=true := c1_prepared_row H E t hH hE ht hCheck
#print axioms c1_rank21_replay_prepared
end HTTrees.ForestAnalytic
