module

public import HTTrees.QuotaCutMass
public import HTTrees.CappedCrossComplement

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

def ofNatFace (n : ℕ) (A : Finset ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => x.val∈A)

theorem toNatFace_ofNatFace {A : Finset ℕ} {n : ℕ} (hA : A⊆Finset.range n) :
    toNatFace (ofNatFace n A)=A := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact (Finset.mem_filter.mp hj).2
  · intro hi
    exact Finset.mem_map.mpr ⟨⟨i,Finset.mem_range.mp (hA hi)⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩

def projectedFamily (X : Finset (Finset ℕ)) (k b : ℕ) : Finset (Finset (Fin (k+b))) :=
  X.image (fun A => ofNatFace (k+b) (cappedProjection A k b))

theorem projectedFamily_image_toNat (X : Finset (Finset ℕ)) (k b : ℕ) :
    (projectedFamily X k b).image toNatFace=X.image (fun A => cappedProjection A k b) := by
  rw [projectedFamily,Finset.image_image]
  apply Finset.image_congr
  intro A hA
  exact toNatFace_ofNatFace (cappedProjection_subset A k b)

theorem projectedFamily_rank {X : Finset (Finset ℕ)} {k b : ℕ}
    (hX : ∀ A∈X,A.card=k) : (projectedFamily X k b : Set (Finset (Fin (k+b)))).Sized k := by
  intro A hA
  obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
  rw [← toNatFace_card,toNatFace_ofNatFace (cappedProjection_subset B k b),cappedProjection_card (hX B hB)]

theorem shiftedFaces_restrict_box {X : Finset (Finset ℕ)} (hX : ShiftedFaces X) (n : ℕ) :
    ShiftedFaces (X.filter fun A => A⊆Finset.range n) := by
  intro A hA x y hxy hy hx
  obtain ⟨hAx,hAb⟩ := Finset.mem_filter.mp hA
  exact Finset.mem_filter.mpr ⟨hX _ hAx hxy hy hx,Finset.insert_subset_iff.mpr
    ⟨Finset.mem_range.mpr (hxy.trans (Finset.mem_range.mp (hAb hy))), (Finset.erase_subset _ _).trans hAb⟩⟩

theorem projectedFamily_shifted {X : Finset (Finset ℕ)} (hs : ShiftedFaces X) {k b : ℕ}
    (hX : ∀ A∈X,A.card=k) : ShiftedFaces ((projectedFamily X k b).image toNatFace) := by
  rw [projectedFamily_image_toNat,cappedProjection_image_eq_restriction hs hX]
  exact shiftedFaces_restrict_box hs _

theorem projectedFamily_card_cross {X Y : Finset (Finset ℕ)} (hsX : ShiftedFaces X) (hsY : ShiftedFaces Y)
    {k b : ℕ} (hX : ∀ A∈X,A.card=k) (hY : ∀ B∈Y,B.card=b)
    (hCross : ∀ A∈X,∀ B∈Y,¬Disjoint A B) :
    (projectedFamily X k b).card+(projectedFamily Y b k).card≤(k+b).choose k := by
  have H (U : Finset (Finset ℕ)) {i j : ℕ} (hs : ShiftedFaces U) (hU : ∀ A∈U,A.card=i) :
      (projectedFamily U i j).card=(U.filter (fun A => A⊆Finset.range (i+j))).card := by
    rw [← Finset.card_image_of_injective (projectedFamily U i j) toNatFace_inj,projectedFamily_image_toNat,
      cappedProjection_image_eq_restriction hs hU]
  rw [H X hsX hX,H Y hsY hY,Nat.add_comm b k]
  exact cross_rank_card_sum_le
    (fun A hA => ⟨hX _ (Finset.mem_filter.mp hA).1,(Finset.mem_filter.mp hA).2⟩)
    (fun B hB => ⟨hY _ (Finset.mem_filter.mp hB).1,(Finset.mem_filter.mp hB).2⟩)
    (fun A hA B hB => hCross _ (Finset.mem_filter.mp hA).1 _ (Finset.mem_filter.mp hB).1)

theorem terminalWordMass_eq_fibre {P : Finset (Finset ℕ)} {k b : ℕ} {A : Finset (Fin (k+b))}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P (k+b))
    (hA : A.card=k) (hb : 0<b) :
    let H := shiftedNormalized P (k+b)
    (∑ e ∈ Finset.range (k+1),if (lowerBlock (k+b) e)ᶜ⊆A then coeff e H else 0) =
      ((projectionFiber P k b (toNatFace A)).card : ℚ) := by
  let H := shiftedNormalized P (k+b)
  let w := faceWord (toNatFace A) (k+b)
  have hc : (toNatFace A).card=k := (toNatFace_card A).trans hA
  have hs : successCount w=k := by rw [show w=faceWord (toNatFace A) (k+b) from rfl,successCount_faceWord,
    prefixCount_full (toNatFace_subset A),hc]
  have hf : failureCount w=b := by
    have H := quota_counts_add w
    rw [hs,show w.length=k+b from faceWord_length _ _] at H
    omega
  have HW := quota_full_word_mass H w
  rw [hs,hf,faceWord_lastRun_mass hb hA H] at HW
  dsimp only
  rw [← HW]
  exact quotaFaceWord_cell_eq_fibre hdown hshift hext hc (toNatFace_subset A) hb

/-- Count a subfamily by projecting, and dominate each partial fibre
by the corresponding full ambient fibre. -/
theorem card_le_projected_terminalMass {P X : Finset (Finset ℕ)} {k b : ℕ}
    (hdown : DownwardFaces P) (hs : ShiftedFaces P) (hext : FacesExtendTo P (k+b))
    (hX : X⊆P) (hr : ∀ A∈X,A.card=k) (hb : 0<b) :
    (X.card : ℚ) ≤ terminalMass k (fun e => coeff e (shiftedNormalized P (k+b))) (projectedFamily X k b) := by
  let f (A : Finset ℕ) := ofNatFace (k+b) (cappedProjection A k b)
  let U := projectedFamily X k b
  have hf (A : Finset ℕ) (hA : A∈X) : f A∈U := Finset.mem_image.mpr ⟨A,hA,rfl⟩
  have H := Finset.sum_fiberwise_of_maps_to hf (fun _ => (1:ℚ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at H
  rw [← H]
  unfold terminalMass
  apply Finset.sum_le_sum
  intro A hA
  rw [terminalWordMass_eq_fibre hdown hs hext (projectedFamily_rank hr hA) hb]
  have Hsub : (X.filter (fun B => f B = A)) ⊆ projectionFiber P k b (toNatFace A) := by
    intro B hB
    obtain ⟨hBX,hEq⟩ := Finset.mem_filter.mp hB
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨hX hBX,hr B hBX⟩,?_⟩
    rw [← hEq]
    exact (toNatFace_ofNatFace (cappedProjection_subset B k b)).symm
  exact_mod_cast Finset.card_le_card Hsub

#print axioms card_le_projected_terminalMass

end HTTrees
