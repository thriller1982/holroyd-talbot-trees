module

public import HTTrees.SpectralFixedPoint

@[expose] public section

namespace HTTrees.SpectralCert

open Separation

namespace Expr

variable {ι : Type*} [DecidableEq ι]

abbrev FixedJet (ι : Type*) := Fixed × (ι → Fixed)

def fixedJet (B : Box ι) : Expr ι → Option (FixedJet ι)
  | .con q => some (fixedOut (point q),fun _=>(0,0))
  | .var i => some (fixedOut (B i),fun j=>if i=j then (precision,precision) else (0,0))
  | .add a b => do
    let A ← fixedJet B a
    let D ← fixedJet B b
    pure (fixedAdd A.1 D.1,fun j=>fixedAdd (A.2 j) (D.2 j))
  | .mul a b => do
    let A ← fixedJet B a
    let D ← fixedJet B b
    pure (fixedMul A.1 D.1,fun j=>fixedAdd (fixedMul (A.2 j) D.1) (fixedMul A.1 (D.2 j)))
  | .neg a => do
    let A ← fixedJet B a
    pure (fixedNeg A.1,fun j=>fixedNeg (A.2 j))
  | .inv a => do
    let A ← fixedJet B a
    if fixedSign A.1 then
      pure (fixedInv A.1,fun j=>fixedNeg (fixedMul (A.2 j) (fixedMul (fixedInv A.1) (fixedInv A.1))))
    else none
  | .pos a => do
    let A ← fixedJet B a
    pure (fixedHinge A.1,fun j=>fixedMul (fixedSlope A.1) (A.2 j))

theorem fixedJet_sound (B : Box ι) (a : Expr ι) {U : FixedJet ι} (h : fixedJet B a=some U) :
    EnclosureSound B a (fixedIvl U.1,fun j=>fixedIvl (U.2 j)) := by
  have E₀ : fixedIvl (0,0)=point 0 := by simp [fixedIvl,fixedVal,point]
  have E₁ : fixedIvl (precision,precision)=point 1 := by
    simp [fixedIvl,fixedVal,point,precision_pos.ne']
  induction a generalizing U with
  | con q =>
    simp [fixedJet] at h
    subst U
    exact ⟨fun _ _=>fixedOut_sound (mem_point _),fun _ _ _ _ _ _=>⟨0,by simpa only [E₀] using mem_point 0,by simp [eval]⟩⟩
  | var j =>
    simp [fixedJet] at h
    subst U
    refine ⟨fun x hx=>fixedOut_sound (hx j),fun x y _ _ i e=>?_⟩
    by_cases hj : j=i
    · refine ⟨1,?_,by simp [eval,hj]⟩
      simp only [hj,if_true,E₁]
      exact mem_point 1
    · refine ⟨0,?_,by simp [eval,hj,e j hj]⟩
      simp only [if_neg hj,E₀]
      exact mem_point 0
  | add a b ia ib =>
    cases hA : fixedJet B a <;> cases hC : fixedJet B b <;> simp [fixedJet,hA,hC] at h
    subst U
    obtain ⟨fa,sa⟩ := ia hA
    obtain ⟨fb,sb⟩ := ib hC
    refine ⟨fun x hx=>?_,fun x y hx hy i e=>?_⟩
    · exact fixedAdd_eq _ _ ▸ mem_iadd (fa x hx) (fb x hx)
    · obtain ⟨da,ha,ea⟩ := sa x y hx hy i e
      obtain ⟨db,hb,eb⟩ := sb x y hx hy i e
      exact ⟨da+db,by simpa only [fixedAdd_eq] using mem_iadd ha hb,by simp only [eval]; linarith only [ea,eb,mul_add (x i-y i) da db]⟩
  | mul a b ia ib =>
    cases hA : fixedJet B a <;> cases hC : fixedJet B b <;> simp [fixedJet,hA,hC] at h
    subst U
    obtain ⟨fa,sa⟩ := ia hA
    obtain ⟨fb,sb⟩ := ib hC
    refine ⟨fun x hx=>fixedMul_sound (fa x hx) (fb x hx),fun x y hx hy i e=>?_⟩
    obtain ⟨da,ha,ea⟩ := sa x y hx hy i e
    obtain ⟨db,hb,eb⟩ := sb x y hx hy i e
    refine ⟨da*eval y b+eval x a*db, by simpa only [fixedAdd_eq] using (mem_iadd
      (fixedMul_sound ha (fb y hy)) (fixedMul_sound (fa x hx) hb)),?_⟩
    simp only [eval]
    calc
      _ = (eval x a-eval y a)*eval y b+eval x a*(eval x b-eval y b) := by ring
      _ = _ := by rw [ea,eb]; ring
  | neg a ia =>
    cases hA : fixedJet B a <;> simp [fixedJet,hA] at h
    subst U
    obtain ⟨fa,sa⟩ := ia hA
    refine ⟨fun x hx=>fixedNeg_eq _ ▸ mem_ineg (fa x hx),fun x y hx hy i e=>?_⟩
    obtain ⟨da,ha,ea⟩ := sa x y hx hy i e
    exact ⟨-da,by simpa only [fixedNeg_eq] using mem_ineg ha,by simp only [eval]; linarith only [ea,mul_neg (x i-y i) da]⟩
  | inv a ia =>
    cases hA : fixedJet B a <;> simp [fixedJet,hA] at h
    rename_i A
    obtain ⟨sign,rfl⟩ := h
    have sn := fixedSign_sound sign
    obtain ⟨fa,sa⟩ := ia hA
    refine ⟨fun x hx=>fixedInv_sound sn (fa x hx),fun x y hx hy i e=>?_⟩
    obtain ⟨da,ha,ea⟩ := sa x y hx hy i e
    have xx := sameSign_nonzero sn (fa x hx)
    have yy := sameSign_nonzero sn (fa y hy)
    refine ⟨-(da*((eval x a)⁻¹*(eval y a)⁻¹)),by simpa only [fixedNeg_eq] using (mem_ineg (fixedMul_sound ha
      (fixedMul_sound (fixedInv_sound sn (fa x hx)) (fixedInv_sound sn (fa y hy))))),?_⟩
    simp only [eval]
    rw [show (eval x a)⁻¹-(eval y a)⁻¹=-(da*((eval x a)⁻¹*(eval y a)⁻¹))*(x i-y i) by
      field_simp [xx,yy]
      nlinarith only [ea]]
    ring
  | pos a ia =>
    cases hA : fixedJet B a <;> simp [fixedJet,hA] at h
    subst U
    obtain ⟨fa,sa⟩ := ia hA
    refine ⟨fun x hx=>fixedHinge_eq _ ▸ mem_ipos (fa x hx),fun x y hx hy i e=>?_⟩
    obtain ⟨da,ha,ea⟩ := sa x y hx hy i e
    obtain ⟨c,hc,ec⟩ := secant_pos (fa x hx) (fa y hy)
    refine ⟨c*da,fixedMul_sound (fixedSlope_eq _ ▸ hc) ha,?_⟩
    simp only [eval]
    rw [ec,ea]
    ring

#print axioms fixedJet_sound
end Expr
end HTTrees.SpectralCert
