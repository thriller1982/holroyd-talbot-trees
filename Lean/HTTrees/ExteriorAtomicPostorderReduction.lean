module

public import HTTrees.ExteriorAtomicOuter

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)

set_option maxHeartbeats 1500000 in
theorem postorder_support_transition_reduction {G : SimpleGraph Vₙ} {D : Finset Vₙ}
    {F : Finset (Finset Vₙ)} {k : ℕ} (hk : 0<k)
    (hF : ∀ t∈F,t∈degreeFaces G D (k+2)) (hI : Intersecting F)
    (hG : G.IsAcyclic) {v : Vₙ} (hv : v∈D) (a : Vₙ → ℚ) (ha : a v=0) (hn : 2*k+2   ≤   n)
    (l : List Vₙ) (hl : l.Nodup) (hH : ∀ u∈l,u∈D.erase v)
    (hJ : D.erase v \ l.toFinset=outsideClosed G D v)
    (hm : MinRankOn G D (2*k+4))
    (hmb : ∀ E∈branchDeletingDomains G (D.erase v) l, MinRankOn G E (2*k+3))
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G D v) a).HasDepth (2*k+2))
    (hB : (ExteriorAmbient.forestKernel G (outsideClosed G D v) a).HasDepth (2*k+2))
    (hD : (ExteriorAmbient.forestKernel G (D.erase v) a).HasDepth (2*k+2))
    (hdep : ∀ E∈branchDeletingDomains G (D.erase v) l,
      (ExteriorAmbient.forestKernel G E a).HasDepth (2*k+2))
    (hX₀ : ExactAt (contraction a) (degreeSpace G (outsideClosed G D v) (k+1))
      (degreeSpace G (outsideClosed G D v) (k+2)))
    {e S : ℚ} (he : 0   ≤   e)
    (hBe : (ExteriorAmbient.forestKernel G (outsideClosed G D v) a).cutError (k+1) (k+1)   ≤   e)
    (hDe : (ExteriorAmbient.forestKernel G (D.erase v) a).cutError (k+2) k   ≤   e)
    (hSe : (ExteriorAmbient.forestKernel G (D.erase v) a).cutError (k+1) (k+1)   ≤   e)
    (hSstar : coeff (k+1) (independenceSeries G (outsideClosed G D v) (X : ℚ⟦X⟧))   ≤   S)
    (hSM : S<(F.card : ℚ)) :
    let aL := fun x => algebraMap ℚ Lₙ (a x)
    let a' : Vₙ → ℚ := fun x => a x+if x=v then 1 else 0
    let a'L := fun x => algebraMap ℚ Lₙ (a' x)
    (∀ i   ≤   k+1, ExactAt (contraction aL) (degreeSpace G (outsideClosed G D v) i)
      (degreeSpace G (outsideClosed G D v) (i+1))) →
    (∀ i   ≤   k+1, ExactAt (contraction aL) (degreeSpace G (D.erase v) i)
      (degreeSpace G (D.erase v) (i+1))) →
    (∀ E∈branchDeletingDomains G (D.erase v) l, ∀ i<k,
      ExactAt (contraction aL) (degreeSpace G E i) (degreeSpace G E (i+1))) →
    (∀ i   ≤   k+1, ExactAt (contraction aL) (degreeSpace G D i) (degreeSpace G D (i+1))) →
    (∀ i   ≤   k+1, ExactAt (contraction a'L) (degreeSpace G D i) (degreeSpace G D (i+1))) →
    (Module.finrank ℚ ↥((faceSpan F).map (coordinate ℚ v)) : ℚ)   ≤  
      momentL G (outsideClosed G D v) (k+1) momentR₀ →
    (Module.finrank ℚ ↥((faceSpan F).map (contraction a)) : ℚ)   ≤  
      numeratorAtomicMass (ratSeries (imageSeries G D aL)) (k+1) (k+1) (2/3)+e →
    numeratorAtomicMass (ratSeries (imageSeries G D a'L)) (k+1) (k+1) (2/3)+e <
      (Module.finrank ℚ ↥((faceSpan F).map (contraction a')) : ℚ) →
      ((F.card : ℚ)   ≤   momentL G D (k+2) momentF+2*e) ∨
      ∃ d : ℕ, 1   ≤   d ∧ d   ≤   k ∧ S-2*e/((k : ℚ)/n) <
        momentL G D (k+2) ((1-momentX^d)*momentF)+momentL G (outsideClosed G D v) (k+1) (momentX^d) := by
  let : Module.Finite ℚ (E ℚ Vₙ) := Module.Finite.of_basis faceBasis
  let J := outsideClosed G D v
  let H := D.erase v
  let aL := fun x => algebraMap ℚ Lₙ (a x)
  let a' : Vₙ → ℚ := fun x => a x+if x=v then 1 else 0
  let a'L := fun x => algebraMap ℚ Lₙ (a' x)
  let N := forestPostorderNumerators G H J l
  let e₀ := max ((ExteriorAmbient.forestKernel G J a).cutError (k+1) (k+1))
    ((ExteriorAmbient.forestKernel G H a).cutError (k+2) k)
  have he₀ : e₀   ≤   e := max_le hBe hDe
  have hmJ : MinRankOn G J (2*k+3) := by convert hm.outsideClosed hv using 1; omega
  have hLink : N.link=geom (-1)*independenceSeries G J X := rfl
  have hBranch : N.branches=geom (-1)*((branchDeletingDomains G H l).map (fun E => independenceSeries G E X)).sum := rfl
  have bMon : Monotone (N.B k) := forest_q_mass_mono hG (by convert hmJ using 1; omega)
  have cMon : Monotone (N.C k) := forest_branch_q_mass_mono hG _ (fun E hE => by convert hmb E hE using 1; omega)
  dsimp only
  intro hexJ hexH hexB hexBefore hexAfter hSingle hBefore hAfter
  change numeratorAtomicMass (ratSeries (imageSeries G D a'L)) (k+1) (k+1) (2/3)+e <
    (Module.finrank ℚ ↥((faceSpan F).map (contraction a')) : ℚ) at hAfter
  have hAfter₀ : numeratorAtomicMass (ratSeries (imageSeries G D a'L)) (k+1) (k+1) (2/3)+e₀ <
      (Module.finrank ℚ ↥((faceSpan F).map (contraction a')) : ℚ) := by
    linarith only [hAfter,he₀]
  obtain ⟨s,hs,hx₀,hx₁,hv',hmid⟩ :=
    exterior_atomic_postorder_central hk hF hI hG hv a ha hn l hl hH hJ hm hmb
      hA hB hD hdep hX₀ hexJ hexH hexB hexAfter hAfter₀
  by_cases hsMid : (1/3:ℚ)<s ∧ s<2/3
  · obtain ⟨beta,u,hb₀,hb₁,hu₀,hu₁,hM,hAB⟩ := hmid hsMid.1.le hsMid.2.le
    apply Or.inr
    apply exterior_atomic_t13_central hk hG hv l hl hH hJ N hLink hBranch hm hmb hsMid ⟨hu₀,hu₁⟩
      ⟨hb₀,hb₁⟩ he hSstar hSM _ hAB
    apply hM.trans
    exact add_le_add le_rfl (by linarith only [he₀])
  have hV := (transition_space_memberships hF v a).2.2.2
  have hVJ : CycleSpace (contraction a) (splitPresent F v)  ≤  degreeSpace G J (k+1) := hV.trans inf_le_left
  have R := exterior_rank_at_addition F v a ha (degreeSpace G J (k+1)) hVJ
  let X := transitionX F v a
  let X₀ := transitionX₀ G D F v a k
  let V := transitionV F v a
  let y := Module.finrank ℚ (transitionY F v a)
  let w := Module.finrank ℚ (transitionW F v a)
  let x₀ := Module.finrank ℚ X₀
  let x₁ := Module.finrank ℚ X-x₀
  let v' := Module.finrank ℚ V
  have RA : Module.finrank ℚ ↥((faceSpan F).map (contraction a'))=
      y+x₁+Module.finrank ℚ ↥(X₀⊔V) := R.2.2.2.2
  have Rcut : Module.finrank ℚ ↥(X⊔V)+x₀ =
      Module.finrank ℚ X+Module.finrank ℚ ↥(X₀⊔V) := finrank_sup_cut hVJ
  have Rle : x₀  ≤  Module.finrank ℚ X := Submodule.finrank_mono (inf_le_left : X₀  ≤  X)
  have HE : Module.finrank ℚ ↥((faceSpan F).map (contraction a')) =
      y+Module.finrank ℚ ↥(X⊔V) := by
    have := Rcut
    rw [RA]
    dsimp only [x₁]
    omega
  rw [HE] at hAfter
  push_cast at hAfter
  have hw := forest_postorder_tail hv hk hF hI a a'L hn l hl hH hJ hA hD hSe hDe
    (fun i hi => hexJ i (by omega)) hexH hexAfter hAfter
  have HEnd := forest_outer_endpoint_F G hv l hl hH hJ N hLink hBranch k
  have HF : F.card=y+w+x₁+x₀+v' := R.1
  have HX0 : (x₀ : ℚ) ≤ N.B k s := hx₀
  have HX1 : (x₁ : ℚ) ≤ N.C k s := hx₁
  have HV : (v' : ℚ) ≤ N.B k (1-s) := hv'
  have HW : (w : ℚ) ≤ N.D k (1/3)+e := hw
  have HFq : (F.card : ℚ)=(y : ℚ)+w+x₁+x₀+v' := by exact_mod_cast HF
  apply Or.inl
  rw [← HEnd,HFq]
  by_cases hsmall : s ≤ 1/3
  · have Hsingle : Module.finrank ℚ ↥((faceSpan F).map (coordinate ℚ v))=y+v' := R.2.2.2.1
    rw [← forest_single_threshold G J N hLink k,Hsingle] at hSingle
    push_cast at hSingle
    have Hsingle' : (y : ℚ)+v' ≤ N.A k (2/3)+N.B k (2/3) := hSingle
    have Hx := HX0.trans (bMon hsmall)
    have Hx' := HX1.trans (cMon (hsmall.trans (show (1/3:ℚ) ≤ 2/3 by norm_num)))
    linarith only [Hx,Hx',HW,Hsingle',he]
  · have hbig : 2/3 ≤ s := by
      by_contra h
      exact hsMid ⟨lt_of_not_ge hsmall,lt_of_not_ge h⟩
    have Hbefore : Module.finrank ℚ ↥((faceSpan F).map (contraction a))=y+x₁+x₀ := R.2.2.1
    rw [forestPostorderNumerators_after hv l hl hH hJ aL k hexBefore,Hbefore] at hBefore
    push_cast at hBefore
    have HB' : (y : ℚ)+x₁+x₀ ≤ N.A k (2/3)+N.B k (2/3)+N.C k (2/3)+e := hBefore
    have HV' := HV.trans (bMon (show 1-s ≤ 1/3 by linarith))
    linarith only [HB',HV',HW]

#print axioms postorder_support_transition_reduction

end HTTrees.Exterior
