module

public import HTTrees.TransitionInterpolation
public import Mathlib.Tactic.Ring

@[expose] public section

namespace HTTrees.ForestAnalytic

structure CutInterpIndex (k : ℕ) where
  d : ℕ
  frac : ℚ
  depth_le : d≤k
  frac_nonneg : 0≤frac
  frac_le_one : frac≤1
  terminal_frac : d=k → frac=0

namespace CutInterpIndex

variable {k : ℕ}

noncomputable def endpoint (d : ℕ) (hd : d≤k) : CutInterpIndex k :=
  ⟨d,0,hd,le_rfl,zero_le_one,fun _ => rfl⟩

noncomputable def last : CutInterpIndex k := endpoint k le_rfl

def precedes (i j : CutInterpIndex k) : Prop :=
  i.d<j.d ∨ i.d=j.d ∧ i.frac≤j.frac

theorem precedes_total (i j : CutInterpIndex k) : i.precedes j ∨ j.precedes i := by
  rcases lt_trichotomy i.d j.d with h|h|h
  · exact Or.inl (Or.inl h)
  · rcases le_total i.frac j.frac with h'|h'
    · exact Or.inl (Or.inr ⟨h,h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm,h'⟩)
  · exact Or.inr (Or.inl h)

theorem precedes_refl (i : CutInterpIndex k) : i.precedes i := Or.inr ⟨rfl,le_rfl⟩

theorem precedes_trans {i j l : CutInterpIndex k} (h : i.precedes j) (h' : j.precedes l) :
    i.precedes l := by
  rcases h with h|⟨h,hf⟩ <;> rcases h' with h'|⟨h',hf'⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h.trans_le h'.le)
  · exact Or.inl (h.le.trans_lt h')
  · exact Or.inr ⟨h.trans h',hf.trans hf'⟩

theorem precedes_last (i : CutInterpIndex k) : i.precedes last := by
  have H := i.depth_le
  rcases lt_or_eq_of_le H with h|h
  · exact Or.inl h
  · exact Or.inr ⟨h,(i.terminal_frac h).le⟩

noncomputable def eval (i : CutInterpIndex k) (f : ℕ → ℚ) : ℚ :=
  (1-i.frac)*f i.d+i.frac*f (i.d+1)

theorem eval_last (f : ℕ → ℚ) : (last : CutInterpIndex k).eval f=f k := by
  simp [eval,last,endpoint]

theorem eval_add (i : CutInterpIndex k) (f g : ℕ → ℚ) :
    i.eval (fun d => f d+g d)=i.eval f+i.eval g := by unfold eval; ring

theorem eval_neg (i : CutInterpIndex k) (f : ℕ → ℚ) :
    i.eval (fun d => -f d)= -i.eval f := by unfold eval; ring

theorem step_chain (f : ℕ → ℚ) (hf : ∀ d<k, f d≤f (d+1))
    {a b : ℕ} (h : a≤b) (hb : b≤k) : f a≤f b := by
  induction b with
  | zero =>
    have E : a=0 := by omega
    rw [E]
  | succ b ih =>
    rcases eq_or_lt_of_le h with E|E
    · rw [E]
    · exact (ih (by omega) (by omega)).trans (hf b (by omega))

theorem eval_mono (f : ℕ → ℚ) (hf : ∀ d<k, f d≤f (d+1))
    {i j : CutInterpIndex k} (h : i.precedes j) : i.eval f≤j.eval f := by
  have HE (x : CutInterpIndex k) : x.d=k → x.eval f=f k := by
    intro hx
    rw [eval,x.terminal_frac hx,hx]
    ring
  rcases h with h|⟨h,h'⟩
  · have H0 := hf i.d (h.trans_le j.depth_le)
    have H1 := step_chain f hf (Nat.succ_le_of_lt h) j.depth_le
    have H2 : f j.d≤j.eval f := by
      rcases lt_or_eq_of_le j.depth_le with hj|hj
      · have Hj := hf j.d hj
        have E := mul_nonneg j.frac_nonneg (sub_nonneg.mpr Hj)
        unfold eval
        nlinarith only [E]
      · rw [HE j hj,hj]
    have H3 := mul_nonneg (sub_nonneg.mpr i.frac_le_one) (sub_nonneg.mpr H0)
    have H4 : i.eval f≤f (i.d+1) := by unfold eval; nlinarith only [H3]
    exact H4.trans (H1.trans H2)
  · rcases lt_or_eq_of_le j.depth_le with hj|hj
    · have H := mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr (hf j.d hj))
      unfold eval
      rw [h]
      nlinarith only [H]
    · rw [HE j hj,HE i (h.trans hj)]

theorem eval_antitone (f : ℕ → ℚ) (hf : ∀ d<k, f (d+1)≤f d)
    {i j : CutInterpIndex k} (h : i.precedes j) : j.eval f≤i.eval f := by
  have H := eval_mono (fun d => -f d) (fun d hd => neg_le_neg (hf d hd)) h
  simpa only [eval_neg,neg_le_neg_iff] using H

theorem integer_witness (f : ℕ → ℚ) (i : CutInterpIndex k) (hk : 0<k)
    {S M e pmin : ℚ} (hS : S<M) (hM : M≤i.eval f+2*e)
    (hp0 : 0<pmin) (hp1 : pmin≤1) (he : 0≤e)
    (hbase : f 0≤S) (hfrac : i.d=0 → pmin≤i.frac) :
    ∃ d : ℕ, 1≤d ∧ d≤k ∧ S-2*e/pmin < f d := by
  rcases lt_or_eq_of_le i.depth_le with hd|hd
  · have H : S<(1-i.frac)*f i.d+i.frac*f (i.d+1)+2*e := hS.trans_le hM
    obtain ⟨d,h₀,h₁,h₂⟩ :=
      transition_integer_witness f i.frac_nonneg i.frac_le_one hp0 hp1 he hbase hfrac H
    exact ⟨d,h₀,by rcases h₁ with rfl|rfl <;> omega,h₂⟩
  · have H : i.eval f=f k := by rw [eval,i.terminal_frac hd,hd]; ring
    rw [H] at hM
    have H' : 2*e≤2*e/pmin := (le_div_iff₀ hp0).mpr
      (by nlinarith only [mul_nonneg he (sub_nonneg.mpr hp1)])
    exact ⟨k,by omega,le_rfl,by linarith only [hS,hM,H']⟩

end CutInterpIndex

#print axioms CutInterpIndex.eval_mono
#print axioms CutInterpIndex.eval_antitone
#print axioms CutInterpIndex.integer_witness

end HTTrees.ForestAnalytic
