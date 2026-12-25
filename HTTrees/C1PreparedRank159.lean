module
public import HTTrees.C1PreparedRank159Core
public import HTTrees.C1PreparedRank159Bounds
public import HTTrees.C1PreparedRank159Roots0
public import HTTrees.C1PreparedRank159Roots1
public import HTTrees.C1PreparedRank159Roots2
public import HTTrees.C1PreparedRank159Roots3
public import HTTrees.C1PreparedRank159Roots4
public import HTTrees.C1PreparedRank159Roots5
public import HTTrees.C1PreparedRank159Roots6
public import HTTrees.C1PreparedRank159Roots7
public import HTTrees.C1PreparedRank159Roots8
public import HTTrees.C1PreparedRank159Roots9
public import HTTrees.C1PreparedRank159Checks0
public import HTTrees.C1PreparedRank159Checks1
public import HTTrees.C1PreparedRank159Checks2
public import HTTrees.C1PreparedRank159Checks3
public import HTTrees.C1PreparedRank159Checks4
public import HTTrees.C1PreparedRank159Checks5
public import HTTrees.C1PreparedRank159Checks6
public import HTTrees.C1PreparedRank159Checks7
@[expose] public section
namespace HTTrees.ForestAnalytic
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open C1PreparedR159
private theorem hH : ((List.range (max 40 (2*159))).map (c1ReplayRoot 159 1)).toArray = H := by 
  apply congrArg List.toArray
  rw [show List.range (max 40 (2*159))=([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] ++ [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] ++ [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] ++ [48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63] ++ [64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79] ++ [80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95] ++ [96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111] ++ [112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127] ++ [128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143] ++ [144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159] ++ [160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175] ++ [176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191] ++ [192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207] ++ [208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223] ++ [224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239] ++ [240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] ++ [256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271] ++ [272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287] ++ [288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303] ++ [304,305,306,307,308,309,310,311,312,313,314,315,316,317] : List Nat) by decide +kernel]
  simp only [List.map_append,hH0,hH1,hH2,hH3,hH4,hH5,hH6,hH7,hH8,hH9,hH10,hH11,hH12,hH13,hH14,hH15,hH16,hH17,hH18,hH19]
  rfl
private theorem hE : ((List.range (max 40 (2*159))).map (c1ReplayRoot 159 2)).toArray = E := by 
  apply congrArg List.toArray
  rw [show List.range (max 40 (2*159))=([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] ++ [16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] ++ [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] ++ [48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63] ++ [64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79] ++ [80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95] ++ [96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111] ++ [112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127] ++ [128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143] ++ [144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159] ++ [160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175] ++ [176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191] ++ [192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207] ++ [208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223] ++ [224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239] ++ [240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255] ++ [256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271] ++ [272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287] ++ [288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303] ++ [304,305,306,307,308,309,310,311,312,313,314,315,316,317] : List Nat) by decide +kernel]
  simp only [List.map_append,hE0,hE1,hE2,hE3,hE4,hE5,hE6,hE7,hE8,hE9,hE10,hE11,hE12,hE13,hE14,hE15,hE16,hE17,hE18,hE19]
  rfl
private theorem hCheck : (List.range 98).all f=true := by
  change ([0,1,2,3,4,5,6] ++ [7,8,9,10,11,12,13] ++ [14,15,16,17,18,19,20] ++ [21,22,23,24,25,26,27] ++ [28,29,30,31,32,33,34] ++ [35,36,37,38,39,40,41] ++ [42,43,44,45,46,47,48] ++ [49,50,51,52,53,54,55] ++ [56,57,58,59,60,61,62] ++ [63,64,65,66,67,68,69] ++ [70,71,72,73,74,75,76] ++ [77,78,79,80,81,82,83] ++ [84,85,86,87,88,89,90] ++ [91,92,93,94,95,96,97] : List Nat).all f=true
  simp only [List.all_append,good0,good1,good2,good3,good4,good5,good6,good7,good8,good9,good10,good11,good12,good13,Bool.and_self]
theorem c1_rank159_replay_prepared : c1ScalarRowReplay 159=true := c1_prepared_row H E t hH hE ht hCheck
#print axioms c1_rank159_replay_prepared
end HTTrees.ForestAnalytic
