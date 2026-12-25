module

public import HTTrees.BicomplexElimination

@[expose] public section

namespace HTTrees.ExactCover.InsideGrading
open scoped BigOperators

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
variable {f g : M →ₗ[K] M} (P : InsideGrading f g)
variable {R S T U : Submodule K M} {h : ℕ}

theorem sum_projections {u : M} {N : ℕ} (H : ∀ i≥N, P.proj i u=0) :
    (∑ i∈Finset.range N, P.proj i u) = u := by
  classical
  have E : ∀ j, P.proj j ((∑ i∈Finset.range N, P.proj i u)-u)=0 := by
    intro j
    rw [map_sub,map_sum]
    simp only [P.orthogonal]
    by_cases hj : j<N
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
    · have hJ := H j (by omega)
      rw [hJ,sub_zero]
      exact Finset.sum_eq_zero (fun i hi => if_neg (by
        intro he
        exact hj (he ▸ Finset.mem_range.mp hi)))
  exact sub_eq_zero.mp (P.detects _ E)

theorem reduce_inside_cycle (hStable : P.Stable S) (hExact : ∀ i≠h, P.ExactPiece S T i)
    {u : M} (hu : u∈S) (hfu : f u=0) {N : ℕ} (hN : ∀ i≥N, P.proj i u=0) :
    ∃ b∈T, f b=u-P.proj h u := by
  classical
  have hb (i : ℕ) (hi : i≠h) : ∃ w∈T, f w=P.proj i u := by
    have hc : f (P.proj i u)=0 := by
      cases i with
      | zero => exact P.insideZero u
      | succ i => rw [← P.inside,hfu,map_zero]
    obtain ⟨w,hw,_,hw'⟩ := hExact i hi _ (hStable _ _ hu) (by rw [P.orthogonal,if_pos rfl]) hc
    exact ⟨w,hw,hw'⟩
  let w (i : ℕ) := if H : i≠h then (hb i H).choose else 0
  have hw (i : ℕ) : w i∈T := by
    by_cases H : i=h
    · simp [w,H]
    · simpa only [w,dif_pos H] using (hb i H).choose_spec.1
  have hfw (i : ℕ) : f (w i)=if i=h then 0 else P.proj i u := by
    by_cases H : i=h
    · simp [w,H]
    · simpa only [w,dif_pos H,if_neg H] using (hb i H).choose_spec.2
  refine ⟨∑ i∈Finset.range N,w i,Submodule.sum_mem _ (fun i _ => hw i),?_⟩
  rw [map_sum]
  simp only [hfw]
  have E := P.sum_projections hN
  by_cases hh : h<N
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hh)] at E
    rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hh),if_pos rfl,add_zero]
    trans ∑ i∈(Finset.range N).erase h,P.proj i u
    · exact Finset.sum_congr rfl (fun i hi => if_neg (Finset.mem_erase.mp hi).1)
    · exact eq_sub_of_add_eq E
  · rw [hN h (by omega),sub_zero]
    refine (Finset.sum_congr rfl (fun i hi => ?_)).trans E
    have hh' : i≠h := fun e => hh (e ▸ Finset.mem_range.mp hi)
    exact if_neg hh' 

/-- If all inside homology is concentrated in one inside degree, exactness of
the total differential in this total degree implies exactness of the outside
differential on the inside homology. -/
theorem quotient_exact_of_total (hR : P.Stable R) (hS : P.Stable S) (hT : P.Stable T)
    (hdS : ∀ x∈S, (f+g) x∈R) (hdU : ∀ x∈U, (f+g) x∈T)
    (hsq : ∀ x, (f+g) ((f+g) x)=0)
    (hExactR : ∀ i>h, P.ExactPiece R S i) (hExactS : ∀ i≠h, P.ExactPiece S T i)
    (hExactT : ∀ i<h, P.ExactPiece T U i)
    {N : ℕ} (hNR : ∀ x∈R, ∀ i≥N, P.proj i x=0) (hNS : ∀ x∈S, ∀ i≥N, P.proj i x=0)
    (htotal : ExactAt (f+g) S T) :
    QuotientExactAt g (FirstKernel f S) (FirstKernel f T) (FirstImage f S) (FirstImage f T) := by
  intro u hu hb
  obtain ⟨hu,hfu⟩ := mem_cycleSpace.mp hu
  obtain ⟨y,hy,hgy⟩ := Submodule.mem_map.mp hb
  let x := P.proj h u
  have hx : x∈S := hS _ _ hu
  have hxp : P.proj h x=x := by rw [show x=P.proj h u from rfl,P.orthogonal,if_pos rfl]
  have hxf : f x=0 := by
    cases h with
    | zero => exact P.insideZero u
    | succ i => change f (P.proj (i+1) u)=0; rw [← P.inside,hfu,map_zero]
  let z := P.proj (h+1) y
  have hzp : P.proj (h+1) z=z := by rw [show z=P.proj (h+1) y from rfl,P.orthogonal,if_pos rfl]
  have hgx : g x=f z := by
    change g (P.proj h u)=f (P.proj (h+1) y)
    rw [← P.outside,← P.inside,hgy]
  obtain ⟨v,hv,hv0,hvx,hvlo⟩ :=
    P.lift_outside_cycle hR hdS hsq hExactR hNR hx (hS _ _ hy) hxp hzp hxf hgx
  obtain ⟨q,hq,hqv⟩ := htotal v (mem_cycleSpace.mpr ⟨hv,hv0⟩)
  obtain ⟨p,hp,hpf,w,hw,hpw⟩ := P.descend_total_boundary hT hdU hsq hExactT hq hqv hvlo
  obtain ⟨b,hb,hfb⟩ := P.reduce_inside_cycle hS hExactS hu hfu (hNS u hu)
  refine ⟨p,mem_cycleSpace.mpr ⟨hp,hpf⟩,Submodule.mem_map.mpr ⟨b+w,Submodule.add_mem _ hb hw,?_⟩⟩
  rw [map_add,hfb,← show x=P.proj h u from rfl,← hvx,hpw]
  abel

#print axioms quotient_exact_of_total

end HTTrees.ExactCover.InsideGrading
