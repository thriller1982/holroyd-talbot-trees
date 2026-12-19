module

public import HTTrees.ExteriorAtomicOuter
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V]

noncomputable def supportCovector [Zero L] [One L] (C : Finset V) (x : V) : L :=
  if x∈C then 1 else 0

theorem supportCovector_insert [AddZeroClass L] [One L]
    {C : Finset V} {v : V} (hv : v∉C) :
    supportCovector (L:=L) (insert v C) =
      fun x => supportCovector C x + if x=v then 1 else 0 := by
  funext x
  rcases eq_or_ne x v with rfl|hx
  · simp [supportCovector,hv]
  · simp [supportCovector,hx,Finset.mem_insert]

theorem supportCovector_empty [Zero L] [One L] :
    supportCovector (L:=L) (∅ : Finset V) = 0 := by
  funext x
  simp [supportCovector]

/-- Initial segment thresholds need not be monotone: a first crossing
still has a previous non-large segment. -/
theorem first_large_finset_prefix (l : List V) (hl : l.Nodup) {P : Finset V → Prop}
    (h₀ : ¬P ∅) (h₁ : ∀ v,¬P {v}) :
    (∀ i   ≤   l.length, ¬P (l.take i).toFinset) ∨
    ∃ (i : ℕ) (hi : i < l.length), 0 < i ∧
      let C := (l.take i).toFinset
      let v := l[i]
      v∉C ∧ v∈l.toFinset ∧ C.Nonempty ∧
      (∀ j   ≤   i, ¬P (l.take j).toFinset) ∧ P (insert v C) := by
  classical
  by_cases H : ∃ i, i   ≤   l.length ∧ P (l.take i).toFinset
  · let m := Nat.find H
    have Hm : m  ≤  l.length ∧ P (l.take m).toFinset := Nat.find_spec H
    have hm : 0 < m := by
      by_contra h
      have E : m=0 := by omega
      exact h₀ (by simpa [E] using Hm.2)
    let i := m-1
    have hi : i < l.length := by dsimp [i]; omega
    let C := (l.take i).toFinset
    let v := l[i]
    have Em : m=i+1 := by dsimp [i]; omega
    have E : (l.take m).toFinset=insert v C := by
      rw [Em,List.take_succ_eq_append_getElem hi,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,
        Finset.insert_empty,Finset.union_singleton]
    have hi0 : 0 < i := by
      by_contra h
      have H : i=0 := by omega
      have HC : C=∅ := by simp [C,H]
      exact h₁ v (by simpa [E,HC] using Hm.2)
    have hnot : v∉C := by
      intro hx
      obtain ⟨j,hj,he⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp hx)
      have := (List.nodup_iff_injective_get.mp hl) (show l.get ⟨j,by omega⟩=l.get ⟨i,hi⟩ from he)
      have := congrArg Fin.val this
      change j=i at this
      omega
    have hC : C.Nonempty := by
      refine ⟨l[0],List.mem_toFinset.mpr (List.mem_take_iff_getElem.mpr ?_)⟩
      exact ⟨0,by omega,rfl⟩
    refine Or.inr ⟨i,hi,hi0,hnot,List.mem_toFinset.mpr (List.getElem_mem _),hC,?_,E ▸ Hm.2⟩
    intro j hj HP
    have H' := Nat.find_min' H ⟨hj.trans hi.le,HP⟩
    change m  ≤  j at H'
    omega
  · exact Or.inl (fun i hi hp => H ⟨i,hi,hp⟩)

variable [Fintype V]

noncomputable def familyContractionRank (F : Finset (Finset V)) (a : V → ℚ) : ℕ :=
  Module.finrank ℚ ↥((faceSpan F).map (contraction a))

omit [Fintype V] in
theorem familyContractionRank_singleton (F : Finset (Finset V)) (v : V) :
    familyContractionRank F (supportCovector {v}) =
      Module.finrank ℚ ↥((faceSpan F).map (coordinate ℚ v)) := by
  have E : supportCovector (L:=ℚ) {v} = fun x => if x=v then 1 else 0 := by
    funext x
    simp [supportCovector]
  have H := contraction_add_coordinate (fun _ : V => (0 : ℚ)) v
  have H0 : contraction (0 : V → ℚ)=0 := map_zero (contractionLinear (K:=ℚ) (V:=V))
  simp only [zero_add,show (fun _ : V => (0 : ℚ)) = 0 from rfl,H0] at H
  rw [familyContractionRank,E,H]

noncomputable def forestThreshold (G : SimpleGraph V) (D C : Finset V) (k : ℕ) : ℚ :=
  numeratorAtomicMass (ratSeries (imageSeries G D (supportCovector (L:=CovectorField V) C))) k k (2/3)

omit [Fintype V] in
theorem forestThreshold_empty (G : SimpleGraph V) (D : Finset V) (k : ℕ) :
    forestThreshold G D ∅ k=0 := by
  have HC : contraction (0 : V → CovectorField V)=0 := map_zero (contractionLinear (K:=CovectorField V) (V:=V))
  have E : imageSeries G D (0 : V → CovectorField V)=0 := by
    ext i
    simp [imageSeries,HC]
  rw [forestThreshold,supportCovector_empty,E,map_zero,numeratorAtomicMass_zero]

theorem forestThreshold_singleton {G : SimpleGraph V} {D : Finset V} {v : V}
    (hv : v∈D) (k : ℕ) :
    forestThreshold G D {v} k = momentL G (outsideClosed G D v) k momentR₀ := by
  let L := CovectorField V
  have E : supportCovector (L:=L) {v} = fun x => if x=v then 1 else 0 := by
    funext x
    simp [supportCovector]
  have HC := contraction_add_coordinate (fun _ : V => (0 : L)) v
  have H0 : contraction (0 : V → L)=0 := map_zero (contractionLinear (K:=L) (V:=V))
  simp only [zero_add,show (fun _ : V => (0 : L)) = 0 from rfl,H0] at HC
  have HR : imageSeries G D (supportCovector (L:=L) {v}) =
      independenceSeries G (outsideClosed G D v) (X : ℤ⟦X⟧) := by
    ext i
    rw [imageSeries,coeff_mk,coeff_independenceSeries_X,E,HC]
    change (Module.finrank L ↥((faceSpan (degreeFaces G D (i+1))).map (coordinate L v)) : ℤ) = _
    rw [coordinate_map_faceSpan]
    have HD : deletedFamily (degreeFaces G D (i+1)) v=degreeFaces G (outsideClosed G D v) i := by
      classical
      ext A
      unfold deletedFamily
      rw [Finset.mem_image]
      constructor
      · rintro ⟨B,hB,rfl⟩
        obtain ⟨hB,hvB⟩ := Finset.mem_filter.mp hB
        obtain ⟨hBD,hBI,hBc⟩ := mem_degreeFaces.mp hB
        refine mem_degreeFaces.mpr ⟨?_,hBI.mono (Finset.erase_subset _ _),?_⟩
        · intro z hz
          obtain ⟨hzn,hzB⟩ := Finset.mem_erase.mp hz
          exact mem_outsideClosed.mpr ⟨hBD hzB,hzn,hBI hvB hzB hzn.symm⟩
        · rw [Finset.card_erase_of_mem hvB,hBc,Nat.add_sub_cancel]
      · intro hA
        obtain ⟨hAJ,hAI,hAc⟩ := mem_degreeFaces.mp hA
        have hnv : v∉A := fun h => (mem_outsideClosed.mp (hAJ h)).2.1 rfl
        refine ⟨insert v A,Finset.mem_filter.mpr ⟨mem_degreeFaces.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hv,fun x hx => (mem_outsideClosed.mp (hAJ hx)).1⟩,
            independent_insert_iff.mpr ⟨hAI,fun x hx => (mem_outsideClosed.mp (hAJ hx)).2.2⟩,
            by rw [Finset.card_insert_of_notMem hnv,hAc]⟩,Finset.mem_insert_self _ _⟩,
          Finset.erase_insert hnv⟩
    rw [HD]
    exact_mod_cast finrank_degreeSpace (L:=L) G (outsideClosed G D v) i
  rw [forestThreshold,HR,ratSeries_independence,numeratorAtomicMass_twoThirds_eq_coeff _ (by omega)]
  change _ = coeff k (independenceSeries G (outsideClosed G D v) (X : ℚ⟦X⟧)*momentSubst momentR₀)
  rw [mul_comm]

theorem forest_first_large_or_no_large (G : SimpleGraph V) (D : Finset V) (F : Finset (Finset V))
    (l : List V) (hl : l.Nodup) (hD : l.toFinset=D) (k : ℕ) (e : ℚ) (he : 0  ≤  e)
    (hSingle : ∀ v∈D, (Module.finrank ℚ ↥((faceSpan F).map (coordinate ℚ v)) : ℚ)  ≤ 
      momentL G (outsideClosed G D v) k momentR₀) :
    (∀ i  ≤  l.length, (familyContractionRank F (supportCovector (l.take i).toFinset) : ℚ)  ≤ 
      forestThreshold G D (l.take i).toFinset k+e) ∨
    ∃ (i : ℕ) (hi : i < l.length), 0 < i ∧
      (let C := (l.take i).toFinset
       let v := l[i]
       v∉C ∧ v∈D ∧ C.Nonempty ∧
       (familyContractionRank F (supportCovector C) : ℚ)  ≤  forestThreshold G D C k+e ∧
       forestThreshold G D (insert v C) k+e < (familyContractionRank F (supportCovector (insert v C)) : ℚ)) := by
  let P (C : Finset V) := C⊆D ∧ forestThreshold G D C k+e < (familyContractionRank F (supportCovector C) : ℚ)
  have hc : ¬P ∅ := by
    have H0 : contraction (0 : V → ℚ)=0 := map_zero (contractionLinear (K:=ℚ) (V:=V))
    intro h
    have H := h.2
    change forestThreshold G D ∅ k+e < (familyContractionRank F (supportCovector (L:=ℚ) ∅) : ℚ) at H
    rw [forestThreshold_empty,zero_add,familyContractionRank,supportCovector_empty,H0,
      Submodule.map_zero,finrank_bot,Nat.cast_zero] at H
    exact (not_lt_of_ge he) H
  have h₁ (v : V) : ¬P {v} := by
    by_cases hv : v∈D
    · intro h
      have E := h.2
      rw [forestThreshold_singleton hv,familyContractionRank_singleton] at E
      linarith only [E,hSingle v hv,he]
    · exact fun h => hv (h.1 (Finset.mem_singleton_self v))
  rcases first_large_finset_prefix l hl hc h₁ with hn|⟨i,hi,hi₀,hnew,hv,hC,hprev,hlarge⟩
  · refine Or.inl (fun i hi => le_of_not_gt (fun h => hn i hi ⟨?_,h⟩))
    intro x hx
    rw [← hD]
    exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  · refine Or.inr ⟨i,hi,hi₀,hnew,hD ▸ hv,hC,le_of_not_gt (fun h => hprev i le_rfl ⟨?_,h⟩),hlarge.2⟩
    intro x hx
    rw [← hD]
    exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))

theorem forestThreshold_of_exact {G : SimpleGraph V} (D C : Finset V) (k : ℕ)
    (hex : ∀ i ≤ k, ExactAt (contraction (supportCovector (L:=CovectorField V) C))
      (degreeSpace G D i) (degreeSpace G D (i+1))) :
    forestThreshold G D C k=momentL G D (k+1) momentT₀ := by
  rw [forestThreshold,atomic_image_eq_q_independence_of_exact_prefix hex,
    numeratorAtomicMass_twoThirds_eq_coeff _ (by omega : k ≤ k+1),momentT₀]
  change _ = coeff (k+1) (independenceSeries G D (X : ℚ⟦X⟧)*momentSubst (X*momentR₀))
  rw [map_mul momentSubst,momentSubst_X,ForestAnalytic.toZ,
    show independenceSeries G D (X : ℚ⟦X⟧)*(X*geom (-1)*momentSubst momentR₀) =
      X*(momentSubst momentR₀*(geom (-1)*independenceSeries G D X)) by ring,coeff_succ_X_mul]

theorem forestThreshold_full_support {G : SimpleGraph V} (hG : G.IsAcyclic)
    (D : Finset V) {k m : ℕ} (hm : MinRankOn G D m) (hk : k < m) :
    forestThreshold G D D k=momentL G D (k+1) momentT₀ := by
  apply forestThreshold_of_exact
  intro i hi x hx
  obtain ⟨hx',hz⟩ := mem_cycleSpace.mp hx
  exact forest_full_support_exact_lt hG _ D (fun v hv => by simp [supportCovector,hv]) hm
    (hi.trans_lt hk) hx' hz

#print axioms first_large_finset_prefix
#print axioms familyContractionRank_singleton
#print axioms forestThreshold_empty
#print axioms forest_first_large_or_no_large
#print axioms forestThreshold_of_exact
#print axioms forestThreshold_full_support

end HTTrees.Exterior
