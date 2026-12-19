module

public import HTTrees.SpectralIntervals

@[expose] public section

set_option linter.unusedSectionVars false

namespace HTTrees.SpectralCert

open Separation

inductive Expr (ι : Type*)
  | con (q : ℚ)
  | var (i : ι)
  | add (a b : Expr ι)
  | mul (a b : Expr ι)
  | neg (a : Expr ι)
  | inv (a : Expr ι)
  | pos (a : Expr ι)

namespace Expr
variable {ι : Type*} [DecidableEq ι]

instance : Add (Expr ι) := ⟨.add⟩
instance : Mul (Expr ι) := ⟨.mul⟩
instance : Neg (Expr ι) := ⟨.neg⟩
instance : Sub (Expr ι) := ⟨fun a b=>.add a (.neg b)⟩
instance : Div (Expr ι) := ⟨fun a b=>.mul a (.inv b)⟩
instance (n : ℕ) : OfNat (Expr ι) n := ⟨.con n⟩

def pow (a : Expr ι) : ℕ→Expr ι
  | 0 => 1
  | n+1 => pow a n*a

instance : Pow (Expr ι) ℕ := ⟨pow⟩

def eval (x : ι→ℚ) : Expr ι→ℚ
  | .con q => q
  | .var i => x i
  | .add a b => eval x a+eval x b
  | .mul a b => eval x a*eval x b
  | .neg a => -eval x a
  | .inv a => (eval x a)⁻¹
  | .pos a => max 0 (eval x a)

@[simp] theorem eval_num (x : ι→ℚ) (n : ℕ) : eval x (OfNat.ofNat n : Expr ι)=(n:ℚ) := rfl
@[simp] theorem eval_add (x : ι→ℚ) (a b : Expr ι) : eval x (a+b)=eval x a+eval x b := rfl
@[simp] theorem eval_mul (x : ι→ℚ) (a b : Expr ι) : eval x (a*b)=eval x a*eval x b := rfl
@[simp] theorem eval_sub (x : ι→ℚ) (a b : Expr ι) : eval x (a-b)=eval x a-eval x b := by rw [sub_eq_add_neg]; rfl
@[simp] theorem eval_neg (x : ι→ℚ) (a : Expr ι) : eval x (-a)=-eval x a := rfl
@[simp] theorem eval_div (x : ι→ℚ) (a b : Expr ι) : eval x (a/b)=eval x a/eval x b := rfl
@[simp] theorem eval_pow (x : ι→ℚ) (a : Expr ι) (n : ℕ) : eval x (a^n)=eval x a^n := by
  induction n with
  | zero => change (1:ℚ)=eval x a^0; simp
  | succ n ih => change eval x (a^n*a)=_; rw [eval_mul,ih,pow_succ]

instance (a : Ivl) : Decidable (sameSign a) := by unfold sameSign; infer_instance

abbrev Bound (ι : Type*) := Ivl × (ι→Ivl)

def enclosure (B : Box ι) : Expr ι→ Option (Bound ι)
  | .con q => some (point q,fun _=>point 0)
  | .var i => some (B i,fun j=>point (if i=j then 1 else 0))
  | .add a b => do
    let A ← enclosure B a
    let C ← enclosure B b
    pure (iadd A.1 C.1,fun j=>iadd (A.2 j) (C.2 j))
  | .mul a b => do
    let A ← enclosure B a
    let C ← enclosure B b
    pure (imul A.1 C.1,fun j=>iadd (imul (A.2 j) C.1) (imul A.1 (C.2 j)))
  | .neg a => do
    let A ← enclosure B a
    pure (ineg A.1,fun j=>ineg (A.2 j))
  | .inv a => do
    let A ← enclosure B a
    if sameSign A.1 then
      pure (iinv A.1,fun j=>ineg (imul (A.2 j) (iinv (imul A.1 A.1))))
    else none
  | .pos a => do
    let A ← enclosure B a
    pure (ipos A.1,fun j=>imul (islope A.1) (A.2 j))

def EnclosureSound (B : Box ι) (a : Expr ι) (A : Bound ι) : Prop :=
  (∀ x, B.Contains x → In (eval x a) A.1) ∧
  (∀ x y, B.Contains x → B.Contains y → ∀ i, (∀ j, j≠i→x j=y j) →
    ∃ d, In d (A.2 i) ∧ eval x a-eval y a=(x i-y i)*d)

theorem enclosure_sound (B : Box ι) (a : Expr ι) {U : Bound ι} (h : enclosure B a=some U) :
    EnclosureSound B a U := by
  induction a generalizing U with
  | con q =>
    simp [enclosure] at h
    subst U
    exact ⟨fun _ _=>mem_point _,fun _ _ _ _ _ _=>⟨0,mem_point _,by simp [eval]⟩⟩
  | var j =>
    simp [enclosure] at h
    subst U
    refine ⟨fun x hx=>hx j,fun x y _ _ i e=>?_⟩
    refine ⟨if j=i then 1 else 0,mem_point _,?_⟩
    by_cases H : j=i
    · simp [eval,H]
    · simp [eval,H,e j H]
  | add a b ia ib =>
    cases hA : enclosure B a <;> cases hC : enclosure B b <;> simp [enclosure,hA,hC] at h
    · subst U
      obtain ⟨fa,sa⟩ := ia hA
      obtain ⟨fb,sb⟩ := ib hC
      refine ⟨fun x hx=>mem_iadd (fa x hx) (fb x hx),fun x y hx hy i e=>?_⟩
      obtain ⟨da,ha,ea⟩ := sa x y hx hy i e
      obtain ⟨db,hb,eb⟩ := sb x y hx hy i e
      exact ⟨da+db,mem_iadd ha hb,by simp only [eval]; linarith only [ea,eb,mul_add (x i-y i) da db]⟩
  | mul a b ia ib =>
    cases hA : enclosure B a <;> cases hC : enclosure B b <;> simp [enclosure,hA,hC] at h
    · subst U
      obtain ⟨fa,sa⟩ := ia hA
      obtain ⟨fb,sb⟩ := ib hC
      refine ⟨fun x hx=>mem_imul (fa x hx) (fb x hx),fun x y hx hy i e=>?_⟩
      obtain ⟨da,ha,ea⟩ := sa x y hx hy i e
      obtain ⟨db,hb,eb⟩ := sb x y hx hy i e
      refine ⟨da*eval y b+eval x a*db,mem_iadd (mem_imul ha (fb y hy)) (mem_imul (fa x hx) hb),?_⟩
      simp only [eval]
      calc
        _ = (eval x a-eval y a)*eval y b+eval x a*(eval x b-eval y b) := by ring
        _ = _ := by rw [ea,eb]; ring
  | neg a ia =>
    cases hA : enclosure B a <;> simp [enclosure,hA] at h
    · subst U
      obtain ⟨fa,sa⟩ := ia hA
      refine ⟨fun x hx=>mem_ineg (fa x hx),fun x y hx hy i e=>?_⟩
      obtain ⟨da,ha,ea⟩ := sa x y hx hy i e
      exact ⟨-da,mem_ineg ha,by simp only [eval]; linarith only [ea,mul_neg (x i-y i) da]⟩
  | inv a ia =>
    cases hA : enclosure B a <;> simp [enclosure,hA] at h
    rename_i A
    obtain ⟨s,rfl⟩ := h
    obtain ⟨fa,sa⟩ := ia hA
    refine ⟨fun x hx=>mem_iinv (fa x hx) s,fun x y hx hy i e=>?_⟩
    obtain ⟨da,ha,ea⟩ := sa x y hx hy i e
    have xx := sameSign_nonzero s (fa x hx)
    have yy := sameSign_nonzero s (fa y hy)
    refine ⟨-(da*(eval x a*eval y a)⁻¹),mem_ineg (mem_imul ha
      (mem_iinv (mem_imul (fa x hx) (fa y hy)) (sameSign_mul_self_of_point s (fa x hx)))),?_⟩
    simp only [eval]
    rw [show (eval x a)⁻¹-(eval y a)⁻¹=-(eval x a-eval y a)*(eval x a*eval y a)⁻¹ by
      field_simp [xx,yy]; ring,ea]
    ring
  | pos a ia =>
    cases hA : enclosure B a <;> simp [enclosure,hA] at h
    · subst U
      obtain ⟨fa,sa⟩ := ia hA
      refine ⟨fun x hx=>mem_ipos (fa x hx),fun x y hx hy i e=>?_⟩
      obtain ⟨da,ha,ea⟩ := sa x y hx hy i e
      obtain ⟨q,hq,eq⟩ := secant_pos (fa x hx) (fa y hy)
      exact ⟨q*da,mem_imul hq ha,by simp only [eval]; rw [eq,ea]; ring⟩

#print axioms enclosure_sound
end Expr
end HTTrees.SpectralCert
