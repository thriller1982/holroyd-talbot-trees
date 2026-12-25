module
public import HTTrees.C1ScalarPrepared
@[expose] public section
namespace HTTrees.ForestAnalytic
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def H : Array ℚ := #[(12685463/33554432),(12759013/33554432),(12832605/33554432),(6453115/16777216),(12979877/33554432),(3263385/8388608),(13127209/33554432),(13200875/33554432),(6637265/16777216),(6674083/16777216),(13421773/33554432),(13495345/33554432),(1696109/4194304),(13642347/33554432),(13715761/33554432),(6894553/16777216),(1732797/4194304),(13935561/33554432),(14008655/33554432),(14081651/33554432),(3538635/8388608),(14227315/33554432),(14299971/33554432),(7186249/16777216),(3611223/8388608),(14517145/33554432),(14589251/33554432),(14661203/33554432),(3683249/8388608),(7402311/16777216),(14876077/33554432),(7473677/16777216),(15018447/33554432),(1886169/4194304),(15160063/33554432),(15230575/33554432),(7650441/16777216),(15370981/33554432),(15440865/33554432),(7755265/16777216),(15579973/33554432),(3912297/8388608),(3929543/8388608),(15786921/33554432),(15855429/33554432),(15923695/33554432),(7995857/16777216),(16059483/33554432),(16126999/33554432),(16194257/33554432),(2032657/4194304),(2040999/4194304),(16394463/33554432),(16460665/33554432)]
private def E : Array ℚ := #[(12273477/33554432),(12347889/33554432),(12422383/33554432),(3124237/8388608),(12571575/33554432),(790391/2097152),(3180245/8388608),(12795739/33554432),(12870523/33554432),(12945323/33554432),(13020129/33554432),(6547467/16777216),(13169727/33554432),(3311125/8388608),(3329811/8388608),(13393951/33554432),(3367153/8388608),(6771609/16777216),(425555/1048576),(1711529/4194304),(430207/1048576),(432529/1048576),(13915137/33554432),(6994621/16777216),(14063237/33554432),(7068557/16777216),(14210865/33554432),(14284483/33554432),(14357961/33554432),(3607823/8388608),(7252235/16777216),(14577487/33554432),(7325169/16777216),(14723015/33554432),(7397757/16777216),(3716957/8388608),(7469975/16777216),(3752969/8388608),(942725/2097152),(15155117/33554432),(15226421/33554432),(15297507/33554432),(7684185/16777216),(15439007/33554432),(15509411/33554432),(15579579/33554432),(15649507/33554432),(7859595/16777216),(15788625/33554432),(15857807/33554432),(3981683/8388608),(15995399/33554432),(8031901/16777216),(16131939/33554432)]
private def t : ℚ := (6305981/16777216)
private theorem hH : ((List.range (max 40 (2*27))).map (c1ReplayRoot 27 1)).toArray = H := by decide +kernel
private theorem hE : ((List.range (max 40 (2*27))).map (c1ReplayRoot 27 2)).toArray = E := by decide +kernel
private theorem ht : c1RowTMax 27=t := by decide +kernel
private def f (i : Nat) : Bool := c1IntervalTest 27 (290+i) H E t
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
theorem c1_rank27_replay_prepared : c1ScalarRowReplay 27=true := c1_prepared_row H E t hH hE ht hCheck
#print axioms c1_rank27_replay_prepared
end HTTrees.ForestAnalytic
