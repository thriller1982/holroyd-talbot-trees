module

public import HTTrees.TreeInitialPairCross
public import HTTrees.ExteriorSingleVertex

@[expose] public section

namespace HTTrees.Exterior

open ExactCover ForestAnalytic PowerSeries
open scoped PowerSeries

/-- Apply the equal-quota alternatives to two ordinary graph-face families. -/
theorem initial_pair_forest_cross {n k : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {D C : Finset (Fin n)} (hn : 2*(k+2)≤n)
    (hD : MinRankOn G D (2*(k+2))) (hC : MinRankOn G C (2*(k+2)))
    {A B : Finset (Finset (Fin n))}
    (hA : A⊆degreeFaces G D (k+2)) (hB : B⊆degreeFaces G C (k+2))
    (cross : ∀ a∈A,∀ b∈B,¬Disjoint a b) :
    (A.card:ℚ)≤momentL G D (k+2) (X^2) ∨
    (B.card:ℚ)≤momentL G C (k+2) (X^2) ∨
    (A.card:ℚ)+B.card≤momentL G D (k+2) X+momentL G C (k+2) X+
      |momentL G D (k+2) momentX-momentL G C (k+2) momentX| := by
  let L := forestH G D ((2*(k+2):ℕ):ℤ)
  let R := forestH G C ((2*(k+2):ℕ):ℤ)
  let AD := ExteriorAmbient.forestWhole G D
  let AC := ExteriorAmbient.forestWhole G C
  have E : k+2+(k+2)=2*(k+2) := by omega
  have hd : AD.HasDepth (k+2+(k+2)) := by
    rw [E]
    exact ExteriorAmbient.forestWhole_depth hG hD
  have hc : AC.HasDepth (k+2+(k+2)) := by
    rw [E]
    exact ExteriorAmbient.forestWhole_depth hG hC
  have a : faceSpan (K:=ℚ) A≤AD.rational.piece (k+2) := Submodule.span_mono (Set.image_mono hA)
  have b : faceSpan (K:=ℚ) B≤AC.rational.piece (k+2) := Submodule.span_mono (Set.image_mono hB)
  have w : WedgeZero (faceSpan (K:=ℚ) A) (faceSpan B) :=
    fun _ H₁ _ H₂ => faceSpan_mul_eq_zero cross H₁ H₂
  obtain ⟨s,hs,a',b'⟩ := AD.atomic_cross_cut AC (by omega : 0<k+2) (by omega : 0<k+2) (by omega) hd hc a b w
  have fin (F : Finset (Finset (Fin n))) : Module.finrank ℚ (faceSpan (K:=ℚ) F)=F.card :=
    (Module.finrank_eq_card_basis (faceSpanBasis (L:=ℚ) F)).trans (Fintype.card_coe _)
  rw [fin,ExteriorAmbient.atomicCutMass] at a' b'
  dsimp only [AD,AC] at a' b'
  rw [ExteriorAmbient.forestWhole_normalization,E] at a' b'
  change (A.card:ℚ)≤atomicQuotaMass L (k+2) (k+2) s at a'
  change (B.card:ℚ)≤atomicQuotaMass R (k+2) (k+2) (1-s) at b'
  have l0 : CoeffNN L := coeffNN_forestH hG (by simpa only [IsAdmissible,Int.toNat_natCast] using hD)
  have r0 : CoeffNN R := coeffNN_forestH hG (by simpa only [IsAdmissible,Int.toNat_natCast] using hC)
  have W {S : Finset (Fin n)} (F : ℚ⟦X⟧) :
      momentL G S (k+2) F=phi (k+2) (2*(k+2)) (F*forestH G S ((2*(k+2):ℕ):ℤ)) := by
    rw [momentL_eq_phi]
    push_cast
    rfl
  have keys (S : Finset (Fin n)) :
      let H := forestH G S ((2*(k+2):ℕ):ℤ)
      momentL G S (k+2) (X^2)=quotaWeight H k (k+2) ∧
      momentL G S (k+2) X=quotaWeight H (k+1) (k+2) ∧
      momentL G S (k+2) momentX=quotaWeight H (k+1) (k+1) := by
    let H := forestH G S ((2*(k+2):ℕ):ℤ)
    have z (i j : ℕ) (hi : i≤k+2) (hj : j≤k+2) :=
      HTTrees.phi_pow_prefix H (k+2) (k+2) hi hj
    have z1 := z 2 0 (by omega) (by omega)
    have z2 := z 1 0 (by omega) (by omega)
    have z3 := z 1 1 (by omega) (by omega)
    rw [E,pow_zero,mul_one,show k+2-2=k by omega,Nat.sub_zero] at z1
    rw [E,pow_one,pow_zero,mul_one,show k+2-1=k+1 by omega,Nat.sub_zero] at z2
    rw [E,pow_one,pow_one,show k+2-1=k+1 by omega,← momentX] at z3
    rw [W,W,W]
    exact ⟨z1,z2,z3⟩
  have ⟨L0,L1,L2⟩ := keys D
  have ⟨R0,R1,R2⟩ := keys C
  rw [L0,L1,L2,R0,R1,R2]
  rcases initial_pair_equal_quota_cross l0 r0 k hs.bounds.1 hs.bounds.2 with H|H|H
  · exact Or.inl (a'.trans H)
  · exact Or.inr (Or.inl (b'.trans H))
  · exact Or.inr (Or.inr ((add_le_add a' b').trans H))

#print axioms initial_pair_forest_cross

end HTTrees.Exterior
