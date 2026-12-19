module

public import HTTrees.C1SupportSurvival
public import HTTrees.C1PairMoments

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

private theorem admissible_delete_support_set {G : SimpleGraph V} {H S : Finset V} {m : ℤ}
    (hm : IsAdmissible G H m)
    (hS : ∀ w∈S,∃ y∈H,y∉S ∧ LeafAt G y w) :
    IsAdmissible G (H \ S) m := by
  induction S using Finset.induction_on with
  | empty => simpa [Finset.sdiff_empty] using hm
  | @insert w S hw ih =>
    obtain ⟨y,hy,hy',hY⟩ := hS w (Finset.mem_insert_self _ _)
    have hyNS : y∉S := fun h => hy' (Finset.mem_insert_of_mem h)
    have hR := ih (fun z hz => by
      obtain ⟨x,hx,hx',hX⟩ := hS z (Finset.mem_insert_of_mem hz)
      exact ⟨x,hx,fun h => hx' (Finset.mem_insert_of_mem h),hX⟩)
    have E : H \ insert w S=(H \ S).erase w := by ext z; simp [and_assoc,and_left_comm]
    rw [E]
    exact hR.erase_support (Finset.mem_sdiff.mpr ⟨hy,hyNS⟩) hY.1 fun z _ h => hY.2 z h

theorem tree_neighbor_support_domain_admissible {G : SimpleGraph V} {v : V} {r : ℕ}
    (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) {S : Finset V}
    (hS : ∀ w∈S, G.Adj v w ∧ ∃ y : V, LeafAt G y w ∧ y ≠ v) :
    IsAdmissible G (Finset.univ.erase v \ S) (2*(r : ℤ)-1) := by
  apply admissible_delete_support_set (hm.erase v)
  intro w hw
  obtain ⟨hvw,y,hy,hyv⟩ := hS w hw
  refine ⟨y,Finset.mem_erase.mpr ⟨hyv,Finset.mem_univ _⟩,?_,hy⟩
  intro h
  exact hvw.ne (hy.2 v (hS y h).1.symm)

noncomputable def neighborHitValue (G : SimpleGraph V) (v : V) (r : ℕ) (S : Finset V) : ℚ :=
  domainMoment G (Finset.univ.erase v) r X -
    domainMoment G (Finset.univ.erase v \ S) r X

theorem neighbor_partial_hit_le {G : SimpleGraph V} (hG : G.IsAcyclic)
    {v : V} {r : ℕ} (hr : 2≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    {S : Finset V} (hS : ∀ w∈S, G.Adj v w)
    (hR : IsAdmissible G (Finset.univ.erase v \ S) ((2*r-2 : ℕ) : ℤ)) :
    neighborHitValue G v r S≤momentL G Finset.univ r X-vertexMomentL G Finset.univ v r 1 := by
  let J := outsideClosed G Finset.univ v
  let H := (Finset.univ : Finset V).erase v
  have HJ : J⊆H \ S := by
    intro w hw
    obtain ⟨hwD,hwne,hwno⟩ := mem_outsideClosed.mp hw
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwne,hwD⟩,fun h => hwno (hS w h)⟩
  have hJ0 : IsAdmissible G J ((2*r-2 : ℕ) : ℤ) := by
    rw [show ((2*r-2 : ℕ) : ℤ)=2*(r : ℤ)-1-1 by omega]
    exact (hm.outsideClosed (Finset.mem_univ v)).lower
  have L := domainMoment_mono hG HJ (by omega : r≤2*r-2) hJ0 hR coeffNN_X
  have M : momentL G Finset.univ r X-vertexMomentL G Finset.univ v r 1=
      domainMoment G H r X-domainMoment G J r X := by
    rw [momentL_sub_vertex_eq (Finset.mem_univ v),domainMoment,domainMoment,momentSubst_X,
      ← map_sub]
    congr 1
    ring
  rw [neighborHitValue,M]
  exact sub_le_sub_left L _

theorem neighbor_hit_increment {G : SimpleGraph V} {v w : V} {r : ℕ}
    (hr : 2≤r) (hw : G.Adj v w) {S : Finset V} (hwS : w∉S) :
    neighborHitValue G v r (insert w S) = neighborHitValue G v r S+
      domainMoment G (outsideClosed G Finset.univ w \ S) (r-1) X := by
  let H := (Finset.univ : Finset V).erase v
  let D := H \ S
  let J := outsideClosed G Finset.univ w \ S
  have hD : w∈D := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hw.ne.symm,Finset.mem_univ _⟩,hwS⟩
  have E : H \ insert w S=D.erase w := by ext u; simp [D,and_assoc,and_left_comm]
  have F : outsideClosed G D w=J := by
    ext x
    simp only [D,H,J,mem_outsideClosed,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_univ,and_true,true_and]
    constructor
    · tauto
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨⟨fun h => h₂ (h.symm ▸ hw.symm),h₃⟩,h₁,h₂⟩
  have L : domainMoment G D r X = domainMoment G (D.erase w) r X + domainMoment G J (r-1) X := by
    change coeff r (independenceSeries G D (X : ℚ⟦X⟧)*momentSubst X) = _
    rw [independenceSeries_delete G D hD,F,add_mul,map_add,domainMoment,domainMoment,
      mul_assoc X, ← show r-1+1=r by omega,coeff_succ_X_mul,Nat.add_sub_cancel]
  change domainMoment G H r X-domainMoment G (H \ insert w S) r X =
    domainMoment G H r X-domainMoment G D r X+domainMoment G J (r-1) X
  rw [E,L]
  ring

theorem neighbor_support_hit_sum_lower {G : SimpleGraph V} (hG : G.IsTree)
    {v : V} {r : ℕ} (hr : 3≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (S : Finset V) (Δ : ℚ)
    (hS : ∀ w∈S, G.Adj v w ∧ (∃ y : V, LeafAt G y w ∧ y ≠ v) ∧
      Δ≤vertexMomentL G Finset.univ w r X) :
    3*(1-(2/3 : ℚ)^S.card)*Δ≤neighborHitValue G v r S := by
  induction S using Finset.induction_on with
  | empty => simp [neighborHitValue,Finset.sdiff_empty]
  | @insert w S hw ih =>
    obtain ⟨hvw,hP,hDw⟩ := hS w (Finset.mem_insert_self _ _)
    have hS' (z : V) (hz : z∈S) := hS z (Finset.mem_insert_of_mem hz)
    have L := (tree_support_prefix_survival hG hvw hr hm S (fun z hz =>
      ⟨(hS' z hz).1,fun e => hw (e ▸ hz),(hS' z hz).2.1⟩)).2
    rw [← vertexMomentL_eq_domainMoment G Finset.univ w (by omega) X] at L
    have H := mul_le_mul_of_nonneg_left hDw (show (0:ℚ)≤(2/3)^S.card by positivity)
    have I := ih hS'
    rw [neighbor_hit_increment (by omega) hvw hw,Finset.card_insert_of_notMem hw,pow_succ]
    linarith only [L,H,I]

theorem tree_neighbor_support_moment_lower {G : SimpleGraph V} (hG : G.IsTree)
    {v : V} {r : ℕ} (hr : 3≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (S : Finset V) (Δ : ℚ)
    (hS : ∀ w∈S, G.Adj v w ∧ (∃ y : V, LeafAt G y w ∧ y ≠ v) ∧
      Δ≤vertexMomentL G Finset.univ w r X) :
    3*(1-(2/3 : ℚ)^S.card)*Δ≤momentL G Finset.univ r X-vertexMomentL G Finset.univ v r 1 := by
  refine (neighbor_support_hit_sum_lower hG hr hm S Δ hS).trans
    (neighbor_partial_hit_le hG.isAcyclic (by omega) hm (fun w hw => (hS w hw).1) ?_)
  have K := tree_neighbor_support_domain_admissible hm (fun w hw => ⟨(hS w hw).1,(hS w hw).2.1⟩)
  rw [show ((2*r-2 : ℕ) : ℤ)=2*(r : ℤ)-1-1 by omega]
  exact K.lower

theorem tree_neighbor_support_plus_moment_lower {G : SimpleGraph V} (hG : G.IsTree)
    {v x : V} {r : ℕ} (hr : 3≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (S : Finset V) (Δ : ℚ) (hx : G.Adj v x) (hxS : x∉S)
    (hS : ∀ w∈S, G.Adj v w ∧ (∃ y : V, LeafAt G y w ∧ y ≠ v) ∧
      Δ≤vertexMomentL G Finset.univ w r X) :
    3*(1-(2/3 : ℚ)^S.card)*Δ+
      (2/3 : ℚ)^S.card*vertexMomentL G Finset.univ x r X ≤
      momentL G Finset.univ r X-vertexMomentL G Finset.univ v r 1 := by
  have E := neighbor_support_hit_sum_lower hG hr hm S Δ hS
  have F := (tree_support_prefix_survival hG hx hr hm S
    (fun w hw => ⟨(hS w hw).1,fun he => hxS (he ▸ hw),(hS w hw).2.1⟩)).2
  rw [← vertexMomentL_eq_domainMoment G Finset.univ x (by omega) X] at F
  have T := add_le_add E F
  rw [← neighbor_hit_increment (by omega) hx hxS] at T
  refine T.trans (neighbor_partial_hit_le hG.isAcyclic (by omega) hm (fun w hw => ?_) ?_)
  · rcases Finset.mem_insert.mp hw with rfl|hw
    · exact hx
    · exact (hS w hw).1
  · have K := (tree_neighbor_support_domain_admissible hm (fun w hw => ⟨(hS w hw).1,(hS w hw).2.1⟩)).erase x
    rw [show ((2*r-2 : ℕ) : ℤ)=2*(r : ℤ)-1-1 by omega,
      show Finset.univ.erase v \ insert x S=(Finset.univ.erase v \ S).erase x by ext z; simp [and_assoc,and_left_comm]]
    exact K

#print axioms tree_neighbor_support_moment_lower
#print axioms tree_neighbor_support_plus_moment_lower
#print axioms neighbor_partial_hit_le
#print axioms neighbor_hit_increment

end HTTrees.Exterior
