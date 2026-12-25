module
public import HTTrees.C1ScalarPrepared
@[expose] public section
namespace HTTrees.ForestAnalytic
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def H : Array ℚ := #[(12201887/33554432),(1548167/4194304),(12569221/33554432),(6376701/16777216),(3234435/8388608),(6561049/16777216),(13306341/33554432),(6745169/16777216),(6836981/16777216),(13857091/33554432),(14039605/33554432),(888837/2097152),(1800293/4194304),(7291179/16777216),(7380669/16777216),(14939191/33554432),(7557917/16777216),(7645593/16777216),(7732587/16777216),(7818865/16777216),(15808791/33554432),(15978301/33554432),(15978301/33554432),(15978301/33554432),(15978301/33554432),(15978301/33554432),(15978301/33554432),(15978301/33554432),(15978301/33554432),(15978301/33554432),(15978301/33554432),(15978301/33554432),(15978301/33554432),(15978301/33554432),(15978301/33554432),(15978301/33554432),(15978301/33554432),(15978301/33554432),(15978301/33554432),(15978301/33554432)]
private def E : Array ℚ := #[(1391577/4194304),(5659899/16777216),(11508131/33554432),(11697455/33554432),(11887607/33554432),(12078427/33554432),(6134875/16777216),(6230709/16777216),(6326635/16777216),(6422575/16777216),(6518453/16777216),(3307097/8388608),(6709727/16777216),(13609965/33554432),(3449947/8388608),(3497199/8388608),(7088435/16777216),(14363897/33554432),(1818721/4194304),(7367193/16777216),(14917657/33554432),(15099495/33554432),(15099495/33554432),(15099495/33554432),(15099495/33554432),(15099495/33554432),(15099495/33554432),(15099495/33554432),(15099495/33554432),(15099495/33554432),(15099495/33554432),(15099495/33554432),(15099495/33554432),(15099495/33554432),(15099495/33554432),(15099495/33554432),(15099495/33554432),(15099495/33554432),(15099495/33554432),(15099495/33554432)]
private def t : ℚ := (12019017/33554432)
private theorem hH : ((List.range (max 40 (2*11))).map (c1ReplayRoot 11 1)).toArray = H := by decide +kernel
private theorem hE : ((List.range (max 40 (2*11))).map (c1ReplayRoot 11 2)).toArray = E := by decide +kernel
private theorem ht : c1RowTMax 11=t := by decide +kernel
private def f (i : Nat) : Bool := c1IntervalTest 11 (290+i) H E t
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
theorem c1_rank11_replay_prepared : c1ScalarRowReplay 11=true := c1_prepared_row H E t hH hE ht hCheck
#print axioms c1_rank11_replay_prepared
end HTTrees.ForestAnalytic
