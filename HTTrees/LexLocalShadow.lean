module

public import HTTrees.LexCompletionCounts

@[expose] public section

namespace HTTrees

variable {n : ℕ}

def LexInitialIn (R : Finset (Fin n)) (Y : Finset (Finset (Fin n))) (j : ℕ) : Prop :=
  (∀ A∈Y,A⊆R ∧ A.card=j) ∧
    ∀ A∈Y,∀ B, B⊆R → B.card=j → lexEarlier B A → B∈Y

def lowerSetPull (R : Finset (Fin n)) (A : Finset (Fin n)) : Finset (Fin R.card) :=
  Finset.univ.filter (fun x => R.orderEmbOfFin rfl x∈A)

def lowerSetLift (R : Finset (Fin n)) (A : Finset (Fin R.card)) : Finset (Fin n) :=
  A.map (R.orderEmbOfFin rfl).toEmbedding

@[simp] theorem lowerSetLift_card (R : Finset (Fin n)) (A : Finset (Fin R.card)) :
    (lowerSetLift R A).card=A.card := Finset.card_map _

theorem lowerSetLift_subset (R : Finset (Fin n)) (A : Finset (Fin R.card)) :
    lowerSetLift R A⊆R := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  exact R.orderEmbOfFin_mem rfl i

@[simp] theorem lowerSetPull_lift (R : Finset (Fin n)) (A : Finset (Fin R.card)) :
    lowerSetPull R (lowerSetLift R A)=A := by
  ext i
  simp [lowerSetPull,lowerSetLift]

theorem lowerSetLift_pull (R : Finset (Fin n)) {A : Finset (Fin n)} (hA : A⊆R) :
    lowerSetLift R (lowerSetPull R A)=A := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    exact (Finset.mem_filter.mp hi).2
  · intro hx
    have H := R.map_orderEmbOfFin_univ rfl
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp (H.symm ▸ hA hx)
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩

theorem lowerSetLift_injective (R : Finset (Fin n)) :
    Function.Injective (lowerSetLift R) := fun A B h => by
  simpa only [lowerSetPull_lift] using congrArg (lowerSetPull R) h

theorem lowerSetLift_subset_iff (R : Finset (Fin n)) {A B : Finset (Fin R.card)} :
    lowerSetLift R A⊆lowerSetLift R B ↔ A⊆B := Finset.map_subset_map

theorem lowerSetLift_lexEarlier (R : Finset (Fin n)) {A B : Finset (Fin R.card)} :
    lexEarlier (lowerSetLift R A) (lowerSetLift R B) ↔ lexEarlier A B := by
  constructor
  · rintro ⟨x,hx,hn,H⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    have hn' : i∉B := fun h => hn (Finset.mem_map.mpr ⟨i,h,rfl⟩)
    refine ⟨i,hi,hn',?_⟩
    intro j hj hjn
    apply (R.orderEmbOfFin rfl).lt_iff_lt.mp
    apply H _ (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
    intro h
    obtain ⟨k,hk,hEq⟩ := Finset.mem_map.mp h
    exact hjn ((R.orderEmbOfFin rfl).injective hEq ▸ hk)
  · rintro ⟨i,hi,hn,H⟩
    refine ⟨R.orderEmbOfFin rfl i,Finset.mem_map.mpr ⟨i,hi,rfl⟩,?_,?_⟩
    · intro hx
      obtain ⟨j,hj,hEq⟩ := Finset.mem_map.mp hx
      exact hn ((R.orderEmbOfFin rfl).injective hEq ▸ hj)
    · intro x hx hn
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hx
      exact (R.orderEmbOfFin rfl).lt_iff_lt.mpr (H j hj (fun h => hn (Finset.mem_map.mpr ⟨j,h,rfl⟩)))

theorem boundedUpperLayer_lift (R : Finset (Fin n)) (k : ℕ)
    (Y : Finset (Finset (Fin R.card))) :
    boundedUpperLayer R k (Y.image (lowerSetLift R)) =
      (boundedUpperLayer Finset.univ k Y).image (lowerSetLift R) := by
  ext A
  rw [mem_boundedUpperLayer,Finset.mem_image]
  constructor
  · rintro ⟨hAr,hAk,C,hC,hCA⟩
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hC
    let AP := lowerSetPull R A
    have hr : lowerSetLift R AP=A := lowerSetLift_pull _ hAr
    refine ⟨AP,mem_boundedUpperLayer.mpr ⟨Finset.subset_univ _,by rw [← lowerSetLift_card R,hr,hAk],
      B,hB,?_⟩,hr⟩
    exact (lowerSetLift_subset_iff R).mp (hr.symm ▸ hCA)
  · rintro ⟨A,hA,rfl⟩
    obtain ⟨_,hAk,B,hB,hBA⟩ := mem_boundedUpperLayer.mp hA
    exact ⟨lowerSetLift_subset _ _, (lowerSetLift_card _ _).trans hAk,lowerSetLift R B,
      Finset.mem_image.mpr ⟨B,hB,rfl⟩,(lowerSetLift_subset_iff R).mpr hBA⟩

theorem boundedUpperLayer_univ_eq_shadow {n k j : ℕ} (hj : j≤k)
    {Y : Finset (Finset (Fin n))} (hY : (Y : Set (Finset (Fin n))).Sized j) :
    boundedUpperLayer Finset.univ k Y = ((Finset.upShadow^[k-j]) Y) := by
  ext A
  rw [mem_boundedUpperLayer,Finset.mem_upShadow_iff_exists_mem_card_add]
  simp only [Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hk,B,hB,hBA⟩
    exact ⟨B,hB,hBA,by rw [hY hB,hk,Nat.add_sub_cancel' hj]⟩
  · rintro ⟨B,hB,hBA,hcard⟩
    exact ⟨by simpa only [hY hB,Nat.add_sub_cancel' hj] using hcard.symm,B,hB,hBA⟩

/-- Compressing on a lower block keeps the base count and weakly
decreases the count of supersets in every layer of that block. -/
theorem exists_local_lex_shadow_minimizer {R : Finset (Fin n)} {j : ℕ}
    (hj : j≤R.card) {Y : Finset (Finset (Fin n))} (hY : ∀ A∈Y,A⊆R ∧ A.card=j) :
    ∃ Z : Finset (Finset (Fin n)), Z.card=Y.card ∧ LexInitialIn R Z j ∧
      ∀ k, (boundedUpperLayer R k Z).card ≤ (boundedUpperLayer R k Y).card := by
  classical
  let YM := Y.image (lowerSetPull R)
  have he : YM.image (lowerSetLift R)=Y := by
    ext A
    simp only [YM,Finset.image_image,Finset.mem_image,Function.comp_apply]
    constructor
    · rintro ⟨B,hB,rfl⟩
      simpa only [lowerSetLift_pull R (hY B hB).1] using hB
    · intro hA
      exact ⟨A,hA,lowerSetLift_pull R (hY A hA).1⟩
  have hcard : YM.card=Y.card := by
    rw [← Finset.card_image_of_injective YM (lowerSetLift_injective R),he]
  have hYM : (YM : Set (Finset (Fin R.card))).Sized j := by
    intro A hA
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hA
    rw [← lowerSetLift_card R,lowerSetLift_pull R (hY C hC).1,(hY C hC).2]
  have hle : YM.card≤R.card.choose j := by
    have H : YM ⊆ (Finset.univ : Finset (Fin R.card)).powersetCard j :=
      fun A hA => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hYM hA⟩
    simpa using Finset.card_le_card H
  obtain ⟨ZM,hZM,hlex⟩ := exists_lex_initial_card hj hle
  let Z := ZM.image (lowerSetLift R)
  refine ⟨Z,by rw [Finset.card_image_of_injective ZM (lowerSetLift_injective R),hZM,hcard],
    ⟨?_,?_⟩,?_⟩
  · intro A hA
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
    exact ⟨lowerSetLift_subset _ _,(lowerSetLift_card _ _).trans (hlex.1 hB)⟩
  · intro A hA B hBr hBk hBA
    obtain ⟨A0,hA0,rfl⟩ := Finset.mem_image.mp hA
    let B0 := lowerSetPull R B
    have HB : lowerSetLift R B0=B := lowerSetLift_pull R hBr
    have HK : B0.card=j := (lowerSetLift_card R B0).symm.trans ((congrArg Finset.card HB).trans hBk)
    have HL : lexEarlier B0 A0 := (lowerSetLift_lexEarlier R).mp (HB.symm ▸ hBA)
    exact Finset.mem_image.mpr ⟨B0,hlex.2 A0 hA0 B0 HK HL,HB⟩
  · intro k
    rw [← he,boundedUpperLayer_lift,boundedUpperLayer_lift,
      Finset.card_image_of_injective _ (lowerSetLift_injective R),
      Finset.card_image_of_injective _ (lowerSetLift_injective R)]
    by_cases h : j≤k
    · rw [boundedUpperLayer_univ_eq_shadow h hYM,boundedUpperLayer_univ_eq_shadow h hlex.1]
      exact lex_initial_upperShadow_le hYM hlex hZM.le (k-j)
    · have H : boundedUpperLayer Finset.univ k ZM = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro A hA
        obtain ⟨_,hAk,B,hB,hBA⟩ := mem_boundedUpperLayer.mp hA
        exact h (by simpa only [hAk,hlex.1 hB] using Finset.card_le_card hBA)
      simp [H]

#print axioms exists_local_lex_shadow_minimizer

end HTTrees
