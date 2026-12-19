module

public import HTTrees.ForestLowNormalizedCoefficients
public import HTTrees.ForestIsolatedRank

@[expose] public section

namespace HTTrees.Exterior

open PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type*} [LinearOrder V] [Fintype V]
noncomputable local instance (priority := 1) fallbackDecidable (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def domainEdges (G : SimpleGraph V) (D : Finset V) : Finset (Sym2 V) := by
  exact G.edgeFinset.filter (fun z => z.toFinset⊆D)

theorem mem_domainEdges {G : SimpleGraph V} {D : Finset V} {z : Sym2 V} :
    z∈domainEdges G D ↔ z∈G.edgeSet ∧ z.toFinset⊆D := by
  simp [domainEdges]

theorem domainEdges_le {G : SimpleGraph V} (hG : G.IsAcyclic) {D : Finset V} :
    (domainEdges G D).card≤D.card-1 := by
  by_cases h : D.Nonempty
  · let inst : Nonempty (↑D : Set V) := ⟨⟨h.choose,h.choose_spec⟩⟩
    have E := G.card_filter_edgeFinset_toFinset_subset D
    have R := (hG.induce (↑D : Set V)).ncard_edgeSet_add_one_le_card
    rw [Set.ncard_eq_toFinset_card',Nat.card_eq_fintype_card] at R
    change (G.induce (↑D : Set V)).edgeFinset.card+1≤Fintype.card ↥D at R
    rw [Fintype.card_coe] at R
    unfold domainEdges
    omega
  · have H := Finset.not_nonempty_iff_eq_empty.mp h
    subst D
    have Z : domainEdges G ∅=∅ := by
      ext z
      simp only [mem_domainEdges,Finset.subset_empty,Finset.notMem_empty,iff_false]
      exact fun q => (Sym2.toFinset_ne_empty z) q.2
    rw [Z]
    exact Nat.zero_le _

theorem badDegreeFaces_card_le {G : SimpleGraph V} (D : Finset V) {k : ℕ} (hk : 2≤k) :
    (((D.powersetCard k).filter (fun s => ¬Independent G s)).card : ℕ) ≤
      (domainEdges G D).card*((D.card-2).choose (k-2)) := by
  let S (e : Sym2 V) := ((D\e.toFinset).powersetCard (k-2)).image (fun t => e.toFinset∪t)
  have covers : ((D.powersetCard k).filter (fun s => ¬Independent G s))⊆(domainEdges G D).biUnion S := by
    intro s hs
    obtain ⟨P,Q⟩ := Finset.mem_filter.mp hs
    obtain ⟨hD,hk'⟩ := Finset.mem_powersetCard.mp P
    change ¬((↑s : Set V).Pairwise (fun a b => ¬G.Adj a b)) at Q
    unfold Set.Pairwise at Q
    push Not at Q
    obtain ⟨a,ha,b,hb,hab,hAdj⟩ := Q
    have H : ({a,b} : Finset V)⊆s := Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩
    have E : ({a,b} : Finset V).card=2 := by simp [hab]
    refine Finset.mem_biUnion.mpr ⟨s(a,b),mem_domainEdges.mpr ⟨hAdj,?_⟩,?_⟩
    · simpa only [Sym2.toFinset_mk_eq] using H.trans hD
    · unfold S
      rw [Sym2.toFinset_mk_eq]
      refine Finset.mem_image.mpr ⟨s\{a,b},Finset.mem_powersetCard.mpr ⟨?_ ,?_⟩,?_⟩
      · intro w hw
        obtain ⟨hw,hnot⟩ := Finset.mem_sdiff.mp hw
        exact Finset.mem_sdiff.mpr ⟨hD hw,hnot⟩
      · rw [Finset.card_sdiff_of_subset H,E,hk']
      · exact Finset.union_sdiff_of_subset H
  have B := (Finset.card_le_card covers).trans Finset.card_biUnion_le
  apply B.trans
  calc
    _ ≤ ∑ e∈domainEdges G D, ((D.card-2).choose (k-2)) := by
      apply Finset.sum_le_sum
      intro e he
      have E := (mem_domainEdges.mp he).2
      have F : e.toFinset.card=2 := Sym2.card_toFinset_of_not_isDiag _
        (G.not_isDiag_of_mem_edgeSet (mem_domainEdges.mp he).1)
      apply Finset.card_image_le.trans_eq
      rw [Finset.card_powersetCard,Finset.card_sdiff_of_subset E,F]
    _ = _ := by simp

theorem degreeFaces_plus_bad {G : SimpleGraph V} (D : Finset V) (k : ℕ) :
    (degreeFaces G D k).card+((D.powersetCard k).filter (fun s => ¬Independent G s)).card=D.card.choose k := by
  have E : degreeFaces G D k=(D.powersetCard k).filter (Independent G) := by
    ext s
    simp only [mem_degreeFaces,Finset.mem_filter,Finset.mem_powersetCard]
    tauto
  rw [E,Finset.card_filter_add_card_filter_not,Finset.card_powersetCard]

theorem degreeFaces_two_add_domainEdges {G : SimpleGraph V} (D : Finset V) :
    (degreeFaces G D 2).card+(domainEdges G D).card=D.card.choose 2 := by
  have L := degreeFaces_plus_bad (G:=G) D 2
  have E : ((D.powersetCard 2).filter (fun s => ¬Independent G s))=(domainEdges G D).image Sym2.toFinset := by
    apply Finset.Subset.antisymm
    · intro s hs
      obtain ⟨P,Q⟩ := Finset.mem_filter.mp hs
      obtain ⟨hD,hk⟩ := Finset.mem_powersetCard.mp P
      change ¬((↑s : Set V).Pairwise (fun a b => ¬G.Adj a b)) at Q
      unfold Set.Pairwise at Q
      push Not at Q
      obtain ⟨a,ha,b,hb,hab,hAdj⟩ := Q
      have H : ({a,b} : Finset V)=s := by
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩
        · simp [hab,hk]
      refine Finset.mem_image.mpr ⟨s(a,b),mem_domainEdges.mpr ⟨hAdj,?_⟩,Sym2.toFinset_mk_eq.trans H⟩
      rw [Sym2.toFinset_mk_eq,H]
      exact hD
    · intro s hs
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hs
      induction e using Sym2.ind with
      | mk a b =>
        obtain ⟨hAdj,hD⟩ := mem_domainEdges.mp he
        rw [Sym2.toFinset_mk_eq] at hD ⊢
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hD,by simp [hAdj.ne]⟩,
          fun hi => hi (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hAdj.ne hAdj⟩
  have inj : Set.InjOn (Sym2.toFinset : Sym2 V → Finset V) ↑(domainEdges G D) :=
    (toFinset_injective_on_edges G).mono (by intro e h; exact SimpleGraph.mem_edgeFinset.mpr (mem_domainEdges.mp h).1)
  rwa [E,Finset.card_image_of_injOn inj] at L

theorem degreeFaces_three_add_domainEdges {G : SimpleGraph V} (D : Finset V) :
    D.card.choose 3≤(degreeFaces G D 3).card+(domainEdges G D).card*(D.card-2) := by
  have B := badDegreeFaces_card_le (G:=G) D (show 2≤3 by decide)
  have L := degreeFaces_plus_bad (G:=G) D 3
  norm_num at B
  omega

theorem forest_domainEdges_small_h {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {m : ℕ} (hm : MinRankOn G D m) :
    (domainEdges G D).card≤2*(D.card-m)-1 := by
  let I := isolatedOn G D
  have H := forest_card_add_isolated_ge hG hm
  have ID : I⊆D := fun x hx => (mem_isolatedOn.mp hx).1
  have eq : domainEdges G (D\I)=domainEdges G D := by
    ext z
    constructor
    · intro hz
      have E := mem_domainEdges.mp hz
      exact mem_domainEdges.mpr ⟨E.1,E.2.trans Finset.sdiff_subset⟩
    · intro hz
      obtain ⟨E,hD⟩ := mem_domainEdges.mp hz
      induction z using Sym2.ind with
      | mk a b =>
        rw [Sym2.toFinset_mk_eq] at hD
        have ha := hD (Finset.mem_insert_self _ _)
        have hb := hD (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have noA : a∉I := fun H => (mem_isolatedOn.mp H).2 b hb E
        have noB : b∉I := fun H => (mem_isolatedOn.mp H).2 a ha E.symm
        refine mem_domainEdges.mpr ⟨E,?_⟩
        rw [Sym2.toFinset_mk_eq]
        exact Finset.insert_subset_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,noA⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hb,noB⟩)⟩
  have K := domainEdges_le hG (D:=D\I)
  rw [eq,Finset.card_sdiff_of_subset ID] at K
  change 2*m≤D.card+I.card at H
  omega

theorem forestH_coeff_at_two_edges (G : SimpleGraph V) (D : Finset V) {m : ℕ} (hm : 2≤m) :
    let h := (D.card : ℚ)-m
    coeff 2 (forestH G D m)=h*(h+1)/2-(domainEdges G D).card := by
  dsimp only
  rw [forestH_coeff_at_two G D hm,Nat.cast_choose_two ℚ]
  have K := congrArg (fun x : ℕ => (x : ℚ)) (degreeFaces_two_add_domainEdges (G:=G) D)
  push_cast at K
  rw [Nat.cast_choose_two ℚ] at K
  linarith only [K]

theorem forestH_coeff_at_three_lower_edges {G : SimpleGraph V} (D : Finset V)
    {m : ℕ} (hm : 3≤m) (hD : 2≤D.card) :
    let h := (D.card : ℚ)-m
    h*(h+1)*(h+2)/6-h*(domainEdges G D).card≤coeff 3 (forestH G D m) := by
  dsimp only
  rw [forestH_coeff_at_three G D hm,Nat.cast_choose_two ℚ,rat_choose_three (by omega),
    Nat.cast_sub (by omega : 1≤m)]
  have K := congrArg (fun x : ℕ => (x : ℚ)) (degreeFaces_two_add_domainEdges (G:=G) D)
  push_cast at K
  rw [Nat.cast_choose_two ℚ] at K
  have K' : (D.card.choose 3 : ℚ)≤((degreeFaces G D 3).card : ℚ)+
        (domainEdges G D).card*((D.card-2 : ℕ) : ℚ) := by
    exact_mod_cast degreeFaces_three_add_domainEdges (G:=G) D
  rw [rat_choose_three hD,Nat.cast_sub hD] at K'
  have E := eq_sub_of_add_eq K
  rw [E]
  linarith only [K']

theorem forestH_low_coeffs_monotone_two {G : SimpleGraph V} {D : Finset V} {m : ℕ}
    (hm : 2≤m) (hh : m+5≤D.card) (he : (domainEdges G D).card≤2*(D.card-m)-1) :
    1≤coeff 1 (forestH G D m) ∧ coeff 1 (forestH G D m)≤coeff 2 (forestH G D m) := by
  let h := (D.card : ℚ)-m
  have H : 5≤h := by
    have T : (m:ℚ)+5≤D.card := by exact_mod_cast hh
    dsimp [h]
    linarith
  have E : ((domainEdges G D).card : ℚ)≤2*h-1 := by
    have Q : ((domainEdges G D).card : ℚ)≤((2*(D.card-m)-1 : ℕ) : ℚ) := by exact_mod_cast he
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_sub (by omega)] at Q
    exact Q
  rw [forestH_coeff_at_one G D (m:=m) (by omega),forestH_coeff_at_two_edges G D hm]
  change 1≤h ∧ h≤h*(h+1)/2-((domainEdges G D).card : ℚ)
  constructor
  · linarith
  · have V := mul_nonneg (show 0≤h-5 by linarith) (show 0≤h by linarith)
    nlinarith only [H,E,V]

theorem forestH_low_coeffs_monotone_three {G : SimpleGraph V} {D : Finset V} {m : ℕ}
    (hm : 3≤m) (hh : m+10≤D.card) (he : (domainEdges G D).card≤2*(D.card-m)-2) :
    coeff 2 (forestH G D m)≤coeff 3 (forestH G D m) := by
  let h := (D.card : ℚ)-m
  let e : ℚ := (domainEdges G D).card
  have H : 10≤h := by
    have T : (m:ℚ)+10≤D.card := by exact_mod_cast hh
    dsimp [h]
    linarith
  have E : e≤2*h-2 := by
    have Q : ((domainEdges G D).card : ℚ)≤((2*(D.card-m)-2 : ℕ) : ℚ) := by exact_mod_cast he
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_sub (by omega)] at Q
    exact Q
  have R : 0≤h*(h+1)/6-e := by
    have V := mul_nonneg (show 0≤h-10 by linarith) (show 0≤h-1 by linarith)
    nlinarith only [E,V]
  rw [forestH_coeff_at_two_edges G D (by omega)]
  apply le_trans _ (forestH_coeff_at_three_lower_edges D hm (by omega))
  change h*(h+1)/2-e≤h*(h+1)*(h+2)/6-h*e
  have K := mul_nonneg (show 0≤h-1 by linarith) R
  linarith only [K]

#print axioms forest_domainEdges_small_h
#print axioms forestH_low_coeffs_monotone_three

end HTTrees.Exterior
