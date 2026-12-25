module

public import HTTrees.BoxCover
public import Mathlib.Tactic.Ring

@[expose] public section

namespace HTTrees.Separation

abbrev GridBox (I : Type*) := I → Nat × Nat

def GridBox.asBox {I : Type*} (B : GridBox I) (denom : Nat) : Box I :=
  fun i => ((B i).1 / (denom : ℚ),(B i).2 / (denom : ℚ))

def GridBox.halve {I : Type*} [DecidableEq I] (B : GridBox I) (i : I) (right : Bool) : GridBox I :=
  let (l,u) := B i
  let m := (l+u)/2
  Function.update B i (if right then (m,u) else (l,m))

theorem GridBox.halve_covers {I : Type*} [DecidableEq I] {B : GridBox I} {x : I → ℚ}
    (denom : Nat) (hx : (B.asBox denom).Contains x) (i : I)
    (hEven : ((B i).1+(B i).2)%2 = 0) :
    ((B.halve i false).asBox denom).Contains x ∨
      ((B.halve i true).asBox denom).Contains x := by
  let m := ((B i).1+(B i).2)/2
  have he : 2*m = (B i).1+(B i).2 := by dsimp [m]; omega
  have hmid : (m : ℚ)/(denom : ℚ) =
      (((B.asBox denom) i).1 + ((B.asBox denom) i).2)/2 := by
    have H : 2*(m : ℚ) = ((B i).1 : ℚ) + ((B i).2 : ℚ) := by exact_mod_cast he
    change (m : ℚ)/(denom : ℚ) =
      (((B i).1 : ℚ)/(denom : ℚ) + ((B i).2 : ℚ)/(denom : ℚ))/2
    rw [← add_div,← H,mul_div_assoc]
    ring
  rcases Box.split_covers hx i with H | H
  · left
    intro j
    by_cases h : j = i
    · subst j
      have H' := H i
      simp only [Box.splitLo,Function.update_self,← hmid] at H'
      simpa [GridBox.asBox,GridBox.halve,m] using H'
    · simpa [GridBox.asBox, GridBox.halve, Box.splitLo, Function.update_of_ne h] using H j
  · right
    intro j
    by_cases h : j = i
    · subst j
      have H' := H i
      simp only [Box.splitHi,Function.update_self,← hmid] at H'
      simpa [GridBox.asBox,GridBox.halve,m] using H'
    · simpa [GridBox.asBox, GridBox.halve, Box.splitHi, Function.update_of_ne h] using H j

theorem GridBox.not_contains_order_of_disjoint {I : Type*} (B : GridBox I) {denom : Nat}
    (hd : 0 < denom) (c h : I) (hGap : (B c).2 < (B h).1)
    {x : I → ℚ} (hx : (B.asBox denom).Contains x) :
    ¬ x h ≤ x c := by
  have hGap' : ((B c).2 : ℚ) / denom < ((B h).1 : ℚ) / denom :=
    div_lt_div_of_pos_right (by exact_mod_cast hGap) (by exact_mod_cast hd)
  exact not_le_of_gt (((hx c).2.trans_lt hGap').trans_le (hx h).1)

/-- The arithmetic tree has genuine closed-box bisections, or an order
skip when two cuts cannot satisfy their required ordering. -/
inductive GridCover (I W : Type*) where
  | leaf (w : W)
  | split (i : I) (left right : GridCover I W)
  | orderSkip (c h : I)

def GridCover.valid {I W : Type*} [DecidableEq I] (check : GridBox I → W → Prop)
    (requiresOrder : I → I → Prop) (B : GridBox I) : GridCover I W → Prop
  | .leaf w => check B w
  | .split i l r => ((B i).1+(B i).2)%2 = 0 ∧
      l.valid check requiresOrder (B.halve i false) ∧ r.valid check requiresOrder (B.halve i true)
  | .orderSkip c h => requiresOrder c h ∧ (B c).2 < (B h).1

theorem GridCover.sound {I W : Type*} [DecidableEq I] (check : GridBox I → W → Prop)
    (requiresOrder : I → I → Prop) (feasible : (I → ℚ) → Prop) {denom : Nat} (hd : 0 < denom)
    (hcheck : ∀ B w, check B w → ∀ x, (B.asBox denom).Contains x → ¬ feasible x)
    (horder : ∀ c h, requiresOrder c h → ∀ x, feasible x → x h ≤ x c)
    {B : GridBox I} {x : I → ℚ} (T : GridCover I W)
    (hT : T.valid check requiresOrder B) (hx : (B.asBox denom).Contains x) : ¬ feasible x := by
  induction T generalizing B with
  | leaf w => exact hcheck B w hT x hx
  | split i l r ihl ihr =>
    obtain ⟨he,hL,hR⟩ := hT
    rcases GridBox.halve_covers denom hx i he with hl | hr
    · exact ihl hL hl
    · exact ihr hR hr
  | orderSkip c h =>
    intro hf
    exact GridBox.not_contains_order_of_disjoint B hd c h hT.2 hx
      (horder c h hT.1 x hf)

#print axioms GridCover.sound
#print axioms GridBox.halve_covers
#print axioms GridBox.not_contains_order_of_disjoint

end HTTrees.Separation
