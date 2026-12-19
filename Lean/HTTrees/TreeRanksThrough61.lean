module

public import HTTrees.TreeLargeFiniteRanks
public import HTTrees.C1PreparedRank22
public import HTTrees.C1PreparedRank23
public import HTTrees.C1PreparedRank24
public import HTTrees.C1PreparedRank25
public import HTTrees.C1PreparedRank26
public import HTTrees.C1PreparedRank27
public import HTTrees.C1PreparedRank28
public import HTTrees.C1PreparedRank29
public import HTTrees.C1PreparedRank30
public import HTTrees.C1PreparedRank31
public import HTTrees.C1PreparedRank32
public import HTTrees.C1PreparedRank33
public import HTTrees.C1PreparedRank34
public import HTTrees.C1PreparedRank35
public import HTTrees.C1PreparedRank36
public import HTTrees.C1PreparedRank37
public import HTTrees.C1PreparedRank38
public import HTTrees.C1PreparedRank39
public import HTTrees.C1PreparedRank40
public import HTTrees.C1PreparedRank41
public import HTTrees.C1PreparedRank42
public import HTTrees.C1PreparedRank43
public import HTTrees.C1PreparedRank44
public import HTTrees.C1PreparedRank45
public import HTTrees.C1PreparedRank46
public import HTTrees.C1PreparedRank47
public import HTTrees.C1PreparedRank48
public import HTTrees.C1PreparedRank49
public import HTTrees.C1PreparedRank50
public import HTTrees.C1PreparedRank51
public import HTTrees.C1PreparedRank52
public import HTTrees.C1PreparedRank53
public import HTTrees.C1PreparedRank54
public import HTTrees.C1PreparedRank55
public import HTTrees.C1PreparedRank56
public import HTTrees.C1PreparedRank57
public import HTTrees.C1PreparedRank58
public import HTTrees.C1PreparedRank59
public import HTTrees.C1PreparedRank60
public import HTTrees.C1PreparedRank61

@[expose] public section

namespace HTTrees

open ForestAnalytic

theorem c1_replay_rank22_through61 (r : ℕ) (h₀ : 22≤r) (h₁ : r≤61) :
    c1ScalarRowReplay r=true := by
  interval_cases r
  · exact c1_rank22_replay_prepared
  · exact c1_rank23_replay_prepared
  · exact c1_rank24_replay_prepared
  · exact c1_rank25_replay_prepared
  · exact c1_rank26_replay_prepared
  · exact c1_rank27_replay_prepared
  · exact c1_rank28_replay_prepared
  · exact c1_rank29_replay_prepared
  · exact c1_rank30_replay_prepared
  · exact c1_rank31_replay_prepared
  · exact c1_rank32_replay_prepared
  · exact c1_rank33_replay_prepared
  · exact c1_rank34_replay_prepared
  · exact c1_rank35_replay_prepared
  · exact c1_rank36_replay_prepared
  · exact c1_rank37_replay_prepared
  · exact c1_rank38_replay_prepared
  · exact c1_rank39_replay_prepared
  · exact c1_rank40_replay_prepared
  · exact c1_rank41_replay_prepared
  · exact c1_rank42_replay_prepared
  · exact c1_rank43_replay_prepared
  · exact c1_rank44_replay_prepared
  · exact c1_rank45_replay_prepared
  · exact c1_rank46_replay_prepared
  · exact c1_rank47_replay_prepared
  · exact c1_rank48_replay_prepared
  · exact c1_rank49_replay_prepared
  · exact c1_rank50_replay_prepared
  · exact c1_rank51_replay_prepared
  · exact c1_rank52_replay_prepared
  · exact c1_rank53_replay_prepared
  · exact c1_rank54_replay_prepared
  · exact c1_rank55_replay_prepared
  · exact c1_rank56_replay_prepared
  · exact c1_rank57_replay_prepared
  · exact c1_rank58_replay_prepared
  · exact c1_rank59_replay_prepared
  · exact c1_rank60_replay_prepared
  · exact c1_rank61_replay_prepared

/-- Tree maximum-star bound for every rank through 61, including the
minimum-maximal independent set boundary. -/
theorem rankLESixtyOne_le_maxStar {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) {r : ℕ} (hr : 1≤r) (hr' : r≤61) (hm : 2*r≤mu G)
    {F : Finset (Finset V)} (hF : UniformIndependent G r F) (hI : Intersecting F) :
    F.card≤maxStar G r := rankLESixtyOne_of_replay_le_maxStar c1_replay_rank22_through61 hG hr hr' hm hF hI

#print axioms rankLESixtyOne_le_maxStar

end HTTrees
