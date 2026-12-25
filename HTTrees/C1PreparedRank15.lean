module
public import HTTrees.C1ScalarPrepared
@[expose] public section
namespace HTTrees.ForestAnalytic
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def H : Array ℚ := #[(12421749/33554432),(12555341/33554432),(12689121/33554432),(12823035/33554432),(12957029/33554432),(3272763/8388608),(6612525/16777216),(13358973/33554432),(6746385/16777216),(6813197/16777216),(6879897/16777216),(6946463/16777216),(14025743/33554432),(14158201/33554432),(7145129/16777216),(901367/2097152),(3638251/8388608),(458863/1048576),(7406835/16777216),(14943133/33554432),(15071971/33554432),(15200153/33554432),(15327647/33554432),(15454427/33554432),(973779/2097152),(7852867/16777216),(15830213/33554432),(15953879/33554432),(2009589/4194304),(4049673/8388608),(4049673/8388608),(4049673/8388608),(4049673/8388608),(4049673/8388608),(4049673/8388608),(4049673/8388608),(4049673/8388608),(4049673/8388608),(4049673/8388608),(4049673/8388608)]
private def E : Array ℚ := #[(11656867/33554432),(11792857/33554432),(11929293/33554432),(12066117/33554432),(3050817/8388608),(12340687/33554432),(12478315/33554432),(12616091/33554432),(12753959/33554432),(12891859/33554432),(1628717/4194304),(3291883/8388608),(13305193/33554432),(6721333/16777216),(13579899/33554432),(13716839/33554432),(13853439/33554432),(6994825/16777216),(7062713/16777216),(7130361/16777216),(14395497/33554432),(14529709/33554432),(14663319/33554432),(7398145/16777216),(14928587/33554432),(941261/2097152),(15191025/33554432),(957569/2097152),(7725193/16777216),(3894711/8388608),(3894711/8388608),(3894711/8388608),(3894711/8388608),(3894711/8388608),(3894711/8388608),(3894711/8388608),(3894711/8388608),(3894711/8388608),(3894711/8388608),(3894711/8388608)]
private def t : ℚ := (6144199/16777216)
private theorem hH : ((List.range (max 40 (2*15))).map (c1ReplayRoot 15 1)).toArray = H := by decide +kernel
private theorem hE : ((List.range (max 40 (2*15))).map (c1ReplayRoot 15 2)).toArray = E := by decide +kernel
private theorem ht : c1RowTMax 15=t := by decide +kernel
private def f (i : Nat) : Bool := c1IntervalTest 15 (290+i) H E t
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
theorem c1_rank15_replay_prepared : c1ScalarRowReplay 15=true := c1_prepared_row H E t hH hE ht hCheck
#print axioms c1_rank15_replay_prepared
end HTTrees.ForestAnalytic
