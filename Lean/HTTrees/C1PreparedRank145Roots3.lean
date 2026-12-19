module
public import HTTrees.C1AdjacentBisection
public import HTTrees.C1PreparedRank145Core
@[expose] public section
namespace HTTrees.ForestAnalytic.C1PreparedR145
open HTTrees.Exterior
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem hE17 : ([272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287] : List Nat).map (c1ReplayRoot 145 2) = [(2056717/4194304),(16465985/33554432),(16478225/33554432),(16490455/33554432),(4125669/8388608),(2064361/4194304),(16527091/33554432),(16539285/33554432),(16551469/33554432),(4140911/8388608),(8287905/16777216),(8293983/16777216),(16600113/33554432),(16612251/33554432),(16624379/33554432),(8318249/16777216)] := by 
  have W := c1ReplayRoots_eq_tokenList (r:=145) (j:=2) (by decide) (by decide) (by decide) [16453736,16465985,16478225,16490455,16502676,16514888,16527091,16539285,16551469,16563644,16575810,16587966,16600113,16612251,16624379,16636498] 272 (by decide +kernel)
  change (List.range' 272 16).map (c1ReplayRoot 145 2) = [(2056717/4194304),(16465985/33554432),(16478225/33554432),(16490455/33554432),(4125669/8388608),(2064361/4194304),(16527091/33554432),(16539285/33554432),(16551469/33554432),(4140911/8388608),(8287905/16777216),(8293983/16777216),(16600113/33554432),(16612251/33554432),(16624379/33554432),(8318249/16777216)]
  simp only [List.length_cons,List.length_nil] at W
  rw [W]
  decide +kernel

theorem hE18 : ([288,289] : List Nat).map (c1ReplayRoot 145 2) = [(520269/1048576),(4165177/8388608)] := by 
  have W := c1ReplayRoots_eq_tokenList (r:=145) (j:=2) (by decide) (by decide) (by decide) [16648608,16660708] 288 (by decide +kernel)
  change (List.range' 288 2).map (c1ReplayRoot 145 2) = [(520269/1048576),(4165177/8388608)]
  simp only [List.length_cons,List.length_nil] at W
  rw [W]
  decide +kernel

end HTTrees.ForestAnalytic.C1PreparedR145
