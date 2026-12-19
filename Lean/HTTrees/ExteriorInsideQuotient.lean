module

public import HTTrees.ExteriorInsideExact

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {L V : Type*} [Field L] [CharZero L] [LinearOrder V]

noncomputable def predecessorDegree (G : SimpleGraph V) (D : Finset V) :
    ℕ → Submodule L (E L V)
  | 0 => ⊥
  | k+1 => degreeSpace G D k

/-- Bicomplex comparison for the concrete forest contraction. Only the
same-inside-degree property of the mask homologies is needed. -/
theorem exterior_quotient_exact_of_total (G : SimpleGraph V) (D C : Finset V)
    (a b : V → L) (ha : ∀ x∉C, a x=0) (hb : ∀ x∈C, b x=0) (j : ℕ) {h : ℕ}
    (hH : ∀ i≠h, ∀ B⊆D \ C, Independent G B → ¬ HasDegreeHomology G (maskedDomain G D C B) a i)
    (htotal : ExactAt (contraction a+contraction b) (degreeSpace G D j) (degreeSpace G D (j+1))) :
    QuotientExactAt (contraction b) (FirstKernel (contraction a) (degreeSpace G D j))
      (FirstKernel (contraction a) (degreeSpace G D (j+1)))
      (FirstImage (contraction a) (degreeSpace G D j))
      (FirstImage (contraction a) (degreeSpace G D (j+1))) := by
  let P := exteriorInsideGrading C a b ha hb
  have Hstab (k : ℕ) : P.Stable (degreeSpace G D k) :=
    fun i _ hx => insideProj_degreeSpace C G D k i hx
  have Hex (i k : ℕ) (hi : i≠h) : P.ExactPiece (degreeSpace G D k) (degreeSpace G D (k+1)) i :=
    exterior_inside_exact_piece D C a b ha hb (hH i hi)
  have Hcap (i : ℕ) (hi : C.card + 1 ≤ i) (x : E L V) : P.proj i x=0 :=
    insideProj_eq_zero_of_card_lt C (by omega) x
  have He : contraction (a+b)=contraction a+contraction b :=
    map_add (contractionLinear (K:=L) (V:=V)) a b
  have Hsq (x : E L V) : (contraction a+contraction b) ((contraction a+contraction b) x)=0 := by
    rw [← He,contraction_sq_eq_zero]
  have HS (k : ℕ) (x : E L V) (hx : x∈degreeSpace G D (k+1)) :
      (contraction a+contraction b) x∈degreeSpace G D k := by
    rw [← He]
    exact contraction_mem_degreeSpace G D (a+b) k hx
  apply P.quotient_exact_of_total (R:=predecessorDegree G D j) ?_ (Hstab j) (Hstab (j+1))
    ?_ (HS (j+1)) Hsq ?_ (fun i hi => Hex i j hi)
    (fun i hi => Hex i (j+1) (by omega)) (N:=C.card+1) (fun x _ i hi => Hcap i hi x)
    (fun x _ i hi => Hcap i hi x) htotal
  · cases j with
    | zero => intro i x hx; have H : x=0 := (Submodule.mem_bot (R:=L)).mp hx
              rw [H,map_zero]; exact Submodule.zero_mem _
    | succ k => exact Hstab k
  · cases j with
    | zero => intro x hx; rw [← He, contraction_degree_zero G D (a+b) hx]; exact Submodule.zero_mem _
    | succ k => exact HS k
  · intro i hi
    cases j with
    | zero =>
      intro x hx _ _
      have H : x=0 := (Submodule.mem_bot (R:=L)).mp hx
      exact ⟨0,Submodule.zero_mem _,map_zero _,by rw [H,map_zero]⟩
    | succ k => exact Hex i k (by omega)

theorem inside_contraction_homology_zero {G : SimpleGraph V} (D C : Finset V)
    (a b c : V → L) (ha : ∀ x∉C, a x=0) (hb : ∀ x∈C, b x=0) (hc : ∀ x∉C, c x=0)
    (j : ℕ) {h : ℕ}
    (hH : ∀ i≠h, ∀ B⊆D \ C, Independent G B → ¬ HasDegreeHomology G (maskedDomain G D C B) a i)
    {x : E L V} (hx : x∈degreeSpace G D (j+1)) (hxa : contraction a x=0) :
    IsDegreeBoundary G D a j (contraction c x) := by
  let P := exteriorInsideGrading C a b ha hb
  have Hstab (k : ℕ) : P.Stable (degreeSpace G D k) :=
    fun i _ hy => insideProj_degreeSpace C G D k i hy
  have Hex (i k : ℕ) (hi : i≠h) : P.ExactPiece (degreeSpace G D k) (degreeSpace G D (k+1)) i :=
    exterior_inside_exact_piece D C a b ha hb (hH i hi)
  have Hcap (i : ℕ) (hi : C.card + 1 ≤ i) (x : E L V) : P.proj i x=0 :=
    insideProj_eq_zero_of_card_lt C (by omega) x
  have hcx : contraction c x∈degreeSpace G D j := contraction_mem_degreeSpace G D c j hx
  have anti (z : E L V) : contraction a (contraction c z) = -contraction c (contraction a z) :=
    DFunLike.congr_fun (contraction_anticomm c a) z
  have hcxa : contraction a (contraction c x)=0 := by
    rw [anti,hxa,map_zero,neg_zero]
  obtain ⟨p,hp,hpc⟩ := P.reduce_inside_cycle (Hstab j) (fun i hi => Hex i j hi) hcx hcxa
    (N:=C.card+1) (fun i hi => Hcap i hi _)
  have Hcyc : contraction a (P.proj (h+1) x)=0 := by
    rw [← P.inside,hxa,map_zero]
  obtain ⟨z,hz,_,hzc⟩ := Hex (h+1) (j+1) (by omega) (P.proj (h+1) x) (Hstab _ _ _ hx)
    (by rw [P.orthogonal,if_pos rfl]) Hcyc
  refine ⟨p-contraction c z,Submodule.sub_mem _ hp (contraction_mem_degreeSpace G D c _ hz),?_⟩
  rw [map_sub,hpc,anti,hzc,sub_neg_eq_add]
  have H := insideProj_contraction c C hc h x
  change insideProj C h (contraction c x)=contraction c (P.proj (h+1) x) at H
  change contraction c x - insideProj C h (contraction c x) + contraction c (P.proj (h+1) x) = _
  rw [← H,sub_add_cancel]

theorem exterior_full_quotient_exact_of_total (G : SimpleGraph V) (D C : Finset V)
    (a b c : V → L) (ha : ∀ x∉C, a x=0) (hb : ∀ x∈C, b x=0) (hc : ∀ x∉C, c x=0)
    (j : ℕ) {h : ℕ}
    (hH : ∀ i≠h, ∀ B⊆D \ C, Independent G B → ¬ HasDegreeHomology G (maskedDomain G D C B) a i)
    (htotal : ExactAt (contraction a+contraction b) (degreeSpace G D j) (degreeSpace G D (j+1))) :
    QuotientExactAt (contraction b+contraction c) (FirstKernel (contraction a) (degreeSpace G D j))
      (FirstKernel (contraction a) (degreeSpace G D (j+1)))
      (FirstImage (contraction a) (degreeSpace G D j))
      (FirstImage (contraction a) (degreeSpace G D (j+1))) := by
  intro x hx H
  have hcx : contraction c x∈FirstImage (contraction a) (degreeSpace G D j) := by
    obtain ⟨hxS,hxa⟩ := mem_cycleSpace.mp hx
    cases j with
    | zero => rw [contraction_degree_zero G D c hxS]; exact Submodule.zero_mem _
    | succ k => exact inside_contraction_homology_zero D C a b c ha hb hc k hH hxS hxa
  have hxB : contraction b x∈FirstImage (contraction a) (degreeSpace G D j) := by
    have H' := Submodule.sub_mem _ H hcx
    rwa [LinearMap.add_apply,add_sub_cancel_right] at H'
  obtain ⟨p,hp,hxp⟩ := exterior_quotient_exact_of_total G D C a b ha hb j hH htotal x hx hxB
  obtain ⟨hpT,hpa⟩ := mem_cycleSpace.mp hp
  have hpC : contraction c p∈FirstImage (contraction a) (degreeSpace G D (j+1)) :=
    inside_contraction_homology_zero D C a b c ha hb hc j hH hpT hpa
  refine ⟨p,hp,?_⟩
  rw [LinearMap.add_apply,← sub_sub]
  exact Submodule.sub_mem _ hxp hpC

#print axioms exterior_full_quotient_exact_of_total

end HTTrees.Exterior
