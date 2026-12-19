module

public import HTTrees.ForestStarGraph
public import HTTrees.ForestComponent
public import HTTrees.DeepestStarBranches
public import HTTrees.ForestArmWeights

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- A path on four vertices, labelled in path order, with attachment
at its second vertex. Edges to the ambient domain are not constrained. -/
structure PathFourLabel (G : SimpleGraph V) (a b c d : V) : Prop where
  ab : G.Adj a b
  bc : G.Adj b c
  cd : G.Adj c d
  na : a ≠ c
  nb : b ≠ d
  nc : a ≠ d
  ac : ¬ G.Adj a c
  ad : ¬ G.Adj a d
  bd : ¬ G.Adj b d

theorem path_four_attachment_factors {a b c d : V} (h : PathFourLabel G a b c d) :
    let D : Finset V := {b,a,c,d}
    forestH G D 2 = ArmKind.path4.P ∧ forestH G (D.erase b) 2 = ArmKind.path4.R := by
  let D : Finset V := {b,a,c,d}
  let E : Finset V := {a,c,d}
  let T : Finset V := {c,d}
  have hab := h.ab.ne
  have hbc := h.bc.ne
  have hcd := h.cd.ne
  have he : D.erase b = E := by
    have H : b ∉ E := by simp [E,hab.symm,hbc,h.nb]
    exact Finset.erase_insert H
  have hxb : b ∈ D := Finset.mem_insert_self _ _
  have hx : outsideClosed G D b = {d} := by
    ext v
    rw [mem_outsideClosed]
    simp only [D,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl | rfl | rfl | rfl),hne,hno⟩
      · exact False.elim (hne rfl)
      · exact False.elim (hno h.ab.symm)
      · exact False.elim (hno h.bc)
      · rfl
    · rintro rfl
      exact ⟨Or.inr (Or.inr (Or.inr rfl)),h.nb.symm,h.bd⟩
  have hEdge : StarDomain G T c := by
    have H : T.erase c = {d} := Finset.erase_insert (by simpa using hcd)
    refine ⟨Finset.mem_insert_self _ _,?_,?_⟩
    · rw [H]
      intro u hu
      obtain rfl := Finset.mem_singleton.mp hu
      exact h.cd
    · rw [H]
      intro u hu v hv
      obtain rfl := Finset.mem_singleton.mp hu
      obtain rfl := Finset.mem_singleton.mp hv
      exact fun he => he.ne rfl
  have hEraseEdge : (T.erase c).card = 0+1 := by
    have H : T.erase c = {d} := Finset.erase_insert (by simpa using hcd)
    simp [H]
  have hET : forestH G T 1 = 1+X := by
    simpa only [pow_zero] using StarDomain.forestH_one hEdge hEraseEdge
  have hS (u : V) : forestH G {u} 1 = 1 := by
    have hh := scaleAt_nat 1
    change scaleAt 1 = (1-X : ℚ⟦X⟧)^1 at hh
    rw [forestH,hh,independenceSeries_edgeless G {u}
      (by intro a ha b hb; obtain rfl := Finset.mem_singleton.mp ha
          obtain rfl := Finset.mem_singleton.mp hb; exact fun h => h.ne rfl) ratio,
      Finset.card_singleton,one_add_ratio_eq_geom,pow_one,pow_one,q_mul_geom]
  have hET' : E = {a} ∪ T := by ext v; simp [E,T,or_left_comm]
  have hdi : Disjoint ({a} : Finset V) T := by
    simp [T,h.na,h.nc]
  have hno : ∀ u ∈ ({a} : Finset V), ∀ v ∈ T, ¬ G.Adj u v := by
    intro u hu v hv
    obtain rfl := Finset.mem_singleton.mp hu
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact h.ac
    · obtain rfl := Finset.mem_singleton.mp hv
      exact h.ad
  have hR : forestH G E 2 = 1+X := by
    rw [hET',show (2 : ℤ)=1+1 by decide,forestH_disjoint_union G hdi hno,hS,hET,one_mul]
  change forestH G D 2 = ArmKind.path4.P ∧ forestH G (D.erase b) 2 = ArmKind.path4.R
  constructor
  · rw [forestH_delete G D hxb,he,hx,show (2-1 : ℤ)=1 by decide,hS,mul_one,hR]
    rfl
  · rw [he,hR]
    rfl

/-- If no single vertex dominates a nonempty domain, all of its
maximal independent sets have at least two elements. -/
theorem admissible_two_of_no_universal {D : Finset V} (hD : D.Nonempty)
    (h : ∀ u ∈ D, ∃ v ∈ D, v ≠ u ∧ ¬ G.Adj v u) :
    IsAdmissible G D 2 := by
  intro s hs
  by_contra! hsmall
  have hc : s.card ≤ 1 := by omega
  obtain ⟨w,hw⟩ := hD
  have hs' : s.Nonempty := by
    by_cases hwS : w ∈ s
    · exact ⟨w,hwS⟩
    · obtain ⟨v,hv,_⟩ := hs.2.2 w hw hwS
      exact ⟨v,hv⟩
  obtain ⟨u,hu⟩ := hs'
  obtain ⟨v,hv,hvu,hNo⟩ := h u (hs.1 hu)
  have hvS : v ∉ s := fun hvS => hvu (Finset.card_le_one.mp hc v hvS u hu)
  obtain ⟨y,hy,hvy⟩ := hs.2.2 v hv hvS
  exact hNo ((Finset.card_le_one.mp hc y hy u hu) ▸ hvy)

/-- The four-vertex arm has an optimal maximal independent set
containing its attachment vertex, and deleting that vertex does not
lower the minimum below two. -/
theorem path_four_attachment_rank {a b c d : V} (h : PathFourLabel G a b c d) :
    let D : Finset V := {b,a,c,d}
    IsAdmissible G D 2 ∧ IsAdmissible G (D.erase b) 2 ∧
      ∃ s, MaximalIn G D s ∧ b ∈ s ∧ s.card = 2 := by
  let D : Finset V := {b,a,c,d}
  let E : Finset V := {a,c,d}
  have he : D.erase b = E := by
    have H : b ∉ E := by simp [E,h.ab.ne.symm,h.bc.ne,h.nb]
    exact Finset.erase_insert H
  have eb : b ∈ D := by simp [D]
  have ea : a ∈ D := by simp [D]
  have ec : c ∈ D := by simp [D]
  have ed : d ∈ D := by simp [D]
  change IsAdmissible G D 2 ∧ IsAdmissible G (D.erase b) 2 ∧ _
  rw [he]
  refine ⟨admissible_two_of_no_universal ⟨b,eb⟩ ?_,
    admissible_two_of_no_universal ⟨a,by simp [E]⟩ ?_,
    ⟨{b,d},⟨by simp [Finset.insert_subset_iff],?_,?_⟩,by simp,?_⟩⟩
  · intro u hu
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨d,ed,h.nb.symm,fun H => h.bd H.symm⟩
    · exact ⟨c,ec,h.na.symm,fun H => h.ac H.symm⟩
    · exact ⟨a,ea,h.na,h.ac⟩
    · exact ⟨b,eb,h.nb,h.bd⟩
  · intro u hu
    simp only [E,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨c,by simp [E],h.na.symm,fun H => h.ac H.symm⟩
    · exact ⟨a,by simp [E],h.na,h.ac⟩
    · exact ⟨a,by simp [E],h.nc,h.ad⟩
  · intro i hi j hj hn
    change i ∈ ({b,d} : Finset V) at hi
    change j ∈ ({b,d} : Finset V) at hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact False.elim (hn rfl)
    · exact h.bd
    · exact fun H => h.bd H.symm
    · exact False.elim (hn rfl)
  · intro u hu hnu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact False.elim (hnu (by simp))
    · exact ⟨b,by simp,h.ab⟩
    · exact ⟨b,by simp,h.bc.symm⟩
    · exact False.elim (hnu (by simp))
  · simp [h.nb]

/-- The exceptional deepest-leaf branch is an internally attached
four-vertex path, and only its internal root can contact its parent. -/
theorem deepest_exceptional_path {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) {r a b c d z : V}
    (hac : a ≠ c) (hb : upperNeighbors G r b = {a,c})
    (ha : upperNeighbors G r a = ∅) (hcd : upperNeighbors G r c = {d})
    (hz : G.Adj z b) (hdz : G.dist r z + 1 = G.dist r b)
    (hmax : ∀ u, G.dist r u ≤ G.dist r b + 2) :
    PathFourLabel G a b c d ∧
      ∀ u ∈ ({b,a,c,d} : Finset V), ∀ w ∉ ({b,a,c,d} : Finset V),
        G.Adj w u → u = b ∧ w = z := by
  classical
  have haB : a ∈ upperNeighbors G r b := by rw [hb]; simp
  have hcB : c ∈ upperNeighbors G r b := by rw [hb]; simp
  have hdC : d ∈ upperNeighbors G r c := by rw [hcd]; simp
  obtain ⟨hba,hlA⟩ := mem_upperNeighbors.mp haB
  obtain ⟨hbc,hlC⟩ := mem_upperNeighbors.mp hcB
  obtain ⟨hcd',hlD⟩ := mem_upperNeighbors.mp hdC
  have hbd : b ≠ d := by
    intro he
    rw [← he] at hlD
    omega
  have had : a ≠ d := by
    intro he
    rw [← he] at hlD
    omega
  have hna : ¬ G.Adj a c := fun he =>
    hG.dist_ne_of_adj r he (hlA.symm.trans hlC)
  have hnb : ¬ G.Adj b d := by
    intro he
    rcases hG.dist_eq_dist_add_one_of_adj r he with K | K <;> omega
  have hna' : ¬ G.Adj a d := by
    intro he
    have H := other_neighbor_level hG hba hlA he.symm hbd.symm
    have hda : d ∈ upperNeighbors G r a := mem_upperNeighbors.mpr ⟨he,H.symm⟩
    simp [ha] at hda
  refine ⟨⟨hba.symm,hbc,hcd',hac,hbd,had,hna,hna',hnb⟩,?_⟩
  intro u hu w hw hwu
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hw
  rcases hu with hu | hu | hu | hu <;> subst u
  · refine ⟨rfl,?_⟩
    by_contra hn
    have H := other_neighbor_level hG hz hdz hwu hn
    have hWB : w ∈ upperNeighbors G r b := mem_upperNeighbors.mpr ⟨hwu.symm,H.symm⟩
    rw [hb] at hWB
    rcases Finset.mem_insert.mp hWB with K | K
    · exact hw (Or.inr (Or.inl K))
    · exact hw (Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp K))))
  · have H := other_neighbor_level hG hba hlA hwu (fun e => hw (Or.inl e))
    have hWA : w ∈ upperNeighbors G r a := mem_upperNeighbors.mpr ⟨hwu.symm,H.symm⟩
    simp [ha] at hWA
  · have H := other_neighbor_level hG hbc hlC hwu (fun e => hw (Or.inl e))
    have hWC : w ∈ upperNeighbors G r c := mem_upperNeighbors.mpr ⟨hwu.symm,H.symm⟩
    exact False.elim (hw (Or.inr (Or.inr (Or.inr (by simpa [hcd] using hWC)))))
  · have H := (children_are_star_or_leaf hG hcB hmax).2 d hdC w hwu
    exact False.elim (hw (Or.inr (Or.inr (Or.inl H))))

#print axioms path_four_attachment_factors
#print axioms path_four_attachment_rank
#print axioms deepest_exceptional_path

end HTTrees.ForestAnalytic
