module

public import HTTrees.PrefixProof.Range060
public import HTTrees.PrefixProof.Range061
public import HTTrees.PrefixProof.Range062
public import HTTrees.PrefixProof.Range063
public import HTTrees.PrefixProof.Range064
public import HTTrees.PrefixProof.Range065
public import HTTrees.PrefixProof.Range066
public import HTTrees.PrefixProof.Range067
public import HTTrees.PrefixProof.Range068
public import HTTrees.PrefixProof.Range069
public import HTTrees.PrefixProof.Range070
public import HTTrees.PrefixProof.Range071
public import HTTrees.PrefixProof.Range072
public import HTTrees.PrefixProof.Range073
public import HTTrees.PrefixProof.Range074
public import HTTrees.PrefixProof.Range075
public import HTTrees.PrefixProof.Range076
public import HTTrees.PrefixProof.Range077
public import HTTrees.PrefixProof.Range078
public import HTTrees.PrefixProof.Range079
public import HTTrees.PrefixProof.Range080
public import HTTrees.PrefixProof.Range081
public import HTTrees.PrefixProof.Range082
public import HTTrees.PrefixProof.Range083
public import HTTrees.PrefixProof.Range084
public import HTTrees.PrefixProof.Range085
public import HTTrees.PrefixProof.Range086
public import HTTrees.PrefixProof.Range087
public import HTTrees.PrefixProof.Range088
public import HTTrees.PrefixProof.Range089
public import HTTrees.PrefixProof.Range090
public import HTTrees.PrefixProof.Range091
public import HTTrees.PrefixProof.Range092
public import HTTrees.PrefixProof.Range093
public import HTTrees.PrefixProof.Range094
public import HTTrees.PrefixProof.Range095
public import HTTrees.PrefixProof.Range096
public import HTTrees.PrefixProof.Range097
public import HTTrees.PrefixProof.Range098
public import HTTrees.PrefixProof.Range099
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace HTTrees.ForestAnalytic

theorem prefixRankCheck_extra_zero {k : ℕ} (hk0 : 60 ≤ k) (hk1 : k ≤ 99) :
    prefixRankCheck k 0 true = true := by
  interval_cases k
  · exact prefixChecked60_0
  · exact prefixChecked61_0
  · exact prefixChecked62_0
  · exact prefixChecked63_0
  · exact prefixChecked64_0
  · exact prefixChecked65_0
  · exact prefixChecked66_0
  · exact prefixChecked67_0
  · exact prefixChecked68_0
  · exact prefixChecked69_0
  · exact prefixChecked70_0
  · exact prefixChecked71_0
  · exact prefixChecked72_0
  · exact prefixChecked73_0
  · exact prefixChecked74_0
  · exact prefixChecked75_0
  · exact prefixChecked76_0
  · exact prefixChecked77_0
  · exact prefixChecked78_0
  · exact prefixChecked79_0
  · exact prefixChecked80_0
  · exact prefixChecked81_0
  · exact prefixChecked82_0
  · exact prefixChecked83_0
  · exact prefixChecked84_0
  · exact prefixChecked85_0
  · exact prefixChecked86_0
  · exact prefixChecked87_0
  · exact prefixChecked88_0
  · exact prefixChecked89_0
  · exact prefixChecked90_0
  · exact prefixChecked91_0
  · exact prefixChecked92_0
  · exact prefixChecked93_0
  · exact prefixChecked94_0
  · exact prefixChecked95_0
  · exact prefixChecked96_0
  · exact prefixChecked97_0
  · exact prefixChecked98_0
  · exact prefixChecked99_0

theorem prefixRankCheck_extra_two {k : ℕ} (hk0 : 62 ≤ k) (hk1 : k ≤ 99) :
    prefixRankCheck k 2 true = true := by
  interval_cases k
  · exact prefixChecked62_2
  · exact prefixChecked63_2
  · exact prefixChecked64_2
  · exact prefixChecked65_2
  · exact prefixChecked66_2
  · exact prefixChecked67_2
  · exact prefixChecked68_2
  · exact prefixChecked69_2
  · exact prefixChecked70_2
  · exact prefixChecked71_2
  · exact prefixChecked72_2
  · exact prefixChecked73_2
  · exact prefixChecked74_2
  · exact prefixChecked75_2
  · exact prefixChecked76_2
  · exact prefixChecked77_2
  · exact prefixChecked78_2
  · exact prefixChecked79_2
  · exact prefixChecked80_2
  · exact prefixChecked81_2
  · exact prefixChecked82_2
  · exact prefixChecked83_2
  · exact prefixChecked84_2
  · exact prefixChecked85_2
  · exact prefixChecked86_2
  · exact prefixChecked87_2
  · exact prefixChecked88_2
  · exact prefixChecked89_2
  · exact prefixChecked90_2
  · exact prefixChecked91_2
  · exact prefixChecked92_2
  · exact prefixChecked93_2
  · exact prefixChecked94_2
  · exact prefixChecked95_2
  · exact prefixChecked96_2
  · exact prefixChecked97_2
  · exact prefixChecked98_2
  · exact prefixChecked99_2

#print axioms prefixRankCheck_extra_zero
#print axioms prefixRankCheck_extra_two

end HTTrees.ForestAnalytic
