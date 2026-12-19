module

public import HTTrees.GradedContractionSystem

@[expose] public section

namespace HTTrees.ExactCover

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Inside-degree projections for a split differential. The inside differential
lowers degree, while the outside differential preserves it. -/
structure InsideGrading (f g : M →ₗ[K] M) where
  proj : ℕ → M →ₗ[K] M
  orthogonal : ∀ i j x, proj i (proj j x) = if i=j then proj j x else 0
  detects : ∀ x, (∀ i, proj i x=0) → x=0
  inside : ∀ i x, proj i (f x)=f (proj (i+1) x)
  insideZero : ∀ x, f (proj 0 x)=0
  outside : ∀ i x, proj i (g x)=g (proj i x)

namespace InsideGrading

variable {f g : M →ₗ[K] M} (P : InsideGrading f g)
variable {R S T U : Submodule K M} {h : ℕ}

def Stable (S : Submodule K M) : Prop := ∀ i x, x∈S → P.proj i x∈S

/-- Primitives for an inside cycle in one projection; asking the primitive
to live one degree above causes no loss because of the projection identity. -/
def ExactPiece (A B : Submodule K M) (i : ℕ) : Prop :=
  ∀ x∈A, P.proj i x=x → f x=0 → ∃ y∈B, P.proj (i+1) y=y ∧ f y=x

private theorem eq_proj_of_pure {i j : ℕ} {x : M} (hx : P.proj i x=x) :
    P.proj j x = if j=i then x else 0 := by
  conv_lhs => rw [← hx]
  rw [P.orthogonal,hx]

private theorem proj_diff (i : ℕ) (x : M) :
    P.proj i ((f+g) x) = f (P.proj (i+1) x)+g (P.proj i x) := by
  rw [LinearMap.add_apply,map_add,P.inside,P.outside]

private theorem lowest_projected_inside_cycle {x : M} {i : ℕ}
    (hlo : ∀ j < i, P.proj j x=0) (hd : ∀ j < i, P.proj j ((f+g) x)=0) :
    f (P.proj i x)=0 := by
  cases i with
  | zero => exact P.insideZero x
  | succ i =>
    have H := hd i (Nat.lt_succ_self _)
    rwa [P.proj_diff,hlo i (Nat.lt_succ_self _),map_zero,add_zero] at H

/-- Lift an outside cycle at the surviving degree to a total cycle, preserving
its representative at that degree and introducing no lower-degree terms. -/
theorem lift_outside_cycle (hStable : P.Stable R) (hf : ∀ x∈S, (f+g) x∈R)
    (hsq : ∀ x, (f+g) ((f+g) x)=0)
    (hExact : ∀ i > h, P.ExactPiece R S i)
    {N : ℕ} (hN : ∀ x∈R, ∀ i≥N, P.proj i x=0)
    {x y : M} (hx : x∈S) (hy : y∈S) (hpx : P.proj h x=x) (hpy : P.proj (h+1) y=y)
    (hfx : f x=0) (hgx : g x=f y) :
    ∃ z∈S, (f+g) z=0 ∧ P.proj h z=x ∧ ∀ i < h, P.proj i z=0 := by
  let Good (m : ℕ) (z : M) : Prop :=
    z∈S ∧ P.proj h z=x ∧ (∀ i < h, P.proj i z=0) ∧ (∀ i < m, P.proj i ((f+g) z)=0)
  have init : Good (h+1) (x-y) := by
    refine ⟨Submodule.sub_mem _ hx hy,?_,?_,?_⟩
    · rw [map_sub,hpx,P.eq_proj_of_pure (j:=h) hpy,if_neg (by omega),sub_zero]
    · intro i hi
      rw [map_sub,P.eq_proj_of_pure (j:=i) hpx,P.eq_proj_of_pure (j:=i) hpy,
        if_neg hi.ne,if_neg (by omega),sub_zero]
    · intro i hi
      have E : (f+g) (x-y) = -g y := by
        simp only [map_sub,LinearMap.add_apply,hfx,hgx,zero_add]
        abel
      rw [E,map_neg,P.outside,P.eq_proj_of_pure (j:=i) hpy,if_neg hi.ne,map_zero,neg_zero]
  have next (m : ℕ) (hm : h<m) (z : M) (hz : Good m z) : ∃ w, Good (m+1) w := by
    let r := (f+g) z
    have hr : r∈R := hf z hz.1
    have hr0 : f (P.proj m r)=0 :=
      P.lowest_projected_inside_cycle hz.2.2.2 (by intro i hi; rw [hsq z,map_zero])
    obtain ⟨p,hp,hpp,hfp⟩ := hExact m hm _ (hStable m r hr)
      (by rw [P.orthogonal,if_pos rfl]) hr0
    refine ⟨z-p,Submodule.sub_mem _ hz.1 hp,?_,?_,?_⟩
    · rw [map_sub,hz.2.1,P.eq_proj_of_pure (j:=h) hpp,if_neg (by omega),sub_zero]
    · intro i hi
      rw [map_sub,hz.2.2.1 i hi,P.eq_proj_of_pure (j:=i) hpp,if_neg (by omega),sub_zero]
    · intro i hi
      rw [map_sub,map_sub,P.proj_diff i p,P.eq_proj_of_pure (j:=i+1) hpp,P.eq_proj_of_pure (j:=i) hpp,
        if_neg hi.ne,map_zero,add_zero]
      by_cases e : i=m
      · subst i
        rw [if_pos rfl,hfp,sub_self]
      · rw [if_neg (by omega),map_zero,sub_zero,hz.2.2.2 i (by omega)]
  have step (n : ℕ) : ∃ z, Good (h+1+n) z := by
    induction n with
    | zero => exact ⟨_,init⟩
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih
      exact next (h+1+n) (by omega) z hz
  obtain ⟨z,hz⟩ := step N
  refine ⟨z,hz.1,P.detects _ (fun i => ?_),hz.2.1,hz.2.2.1⟩
  by_cases hi : i<N
  · exact hz.2.2.2 i (by omega)
  · exact hN _ (hf z hz.1) i (by omega)

/-- Clean a primitive below the surviving inside degree. Its degree-h part
is an inside cycle and gives an outside primitive modulo inside boundaries. -/
theorem descend_total_boundary (hStable : P.Stable T) (hd : ∀ x∈U, (f+g) x∈T)
    (hsq : ∀ x, (f+g) ((f+g) x)=0)
    (hExact : ∀ i < h, P.ExactPiece T U i)
    {z q : M} (hq : q∈T) (hqz : (f+g) q=z)
    (hz : ∀ i < h, P.proj i z=0) :
    ∃ v∈T, f v=0 ∧ ∃ w∈T, P.proj h z=g v+f w := by
  have clean (i : ℕ) (hi : i≤h) : ∃ q'∈T, (f+g) q'=z ∧ ∀ j < i, P.proj j q'=0 := by
    induction i with
    | zero => exact ⟨q,hq,hqz,fun j hj => by omega⟩
    | succ i ih =>
      obtain ⟨q',hq',h'qz,hlo⟩ := ih (by omega)
      have hcyc := P.lowest_projected_inside_cycle (f:=f) (g:=g) hlo
        (by intro j hj; rw [h'qz,hz j (by omega)])
      obtain ⟨p,hp,hpp,hfp⟩ := hExact i (by omega) _ (hStable i q' hq')
        (by rw [P.orthogonal,if_pos rfl]) hcyc
      refine ⟨q'-(f+g) p,Submodule.sub_mem _ hq' (hd p hp),by rw [map_sub,h'qz,hsq,sub_zero],?_⟩
      intro j hj
      rw [map_sub,P.proj_diff j p,P.eq_proj_of_pure (j:=j+1) hpp,P.eq_proj_of_pure (j:=j) hpp,
        if_neg hj.ne,map_zero,add_zero]
      by_cases e : j=i
      · subst j
        rw [if_pos rfl,hfp,sub_self]
      · rw [if_neg (by omega),map_zero,sub_zero,hlo j (by omega)]
  obtain ⟨t,ht,hte,hlo⟩ := clean h le_rfl
  refine ⟨P.proj h t,hStable _ _ ht,P.lowest_projected_inside_cycle hlo
    (by intro j hj; rw [hte,hz j hj]),P.proj (h+1) t,hStable _ _ ht,?_⟩
  rw [← hte,P.proj_diff,add_comm]

#print axioms lift_outside_cycle
#print axioms descend_total_boundary

end InsideGrading

end HTTrees.ExactCover
