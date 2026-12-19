module

public import HTTrees.Separation

@[expose] public section

namespace HTTrees.Separation

variable {ι W : Type*} [DecidableEq ι]

abbrev Box (ι : Type*) := ι → ℚ × ℚ

def Box.Contains (B : Box ι) (x : ι → ℚ) : Prop :=
  ∀ i, (B i).1 ≤ x i ∧ x i ≤ (B i).2

def Box.splitLo (B : Box ι) (i : ι) : Box ι :=
  Function.update B i ((B i).1, ((B i).1 + (B i).2) / 2)

def Box.splitHi (B : Box ι) (i : ι) : Box ι :=
  Function.update B i (((B i).1 + (B i).2) / 2, (B i).2)

theorem Box.split_covers {B : Box ι} {x : ι → ℚ}
    (hx : B.Contains x) (i : ι) :
    (B.splitLo i).Contains x ∨ (B.splitHi i).Contains x := by
  rcases le_total (x i) (((B i).1 + (B i).2) / 2) with hl | hr
  · left
    intro j
    by_cases h : j = i
    · subst j
      simpa [Box.splitLo] using And.intro (hx i).1 hl
    · simpa [Box.splitLo, Function.update_of_ne h] using hx j
  · right
    intro j
    by_cases h : j = i
    · subst j
      simpa [Box.splitHi] using And.intro hr (hx i).2
    · simpa [Box.splitHi, Function.update_of_ne h] using hx j

inductive Cover (ι W : Type*)
  | checked (w : W)
  | split (i : ι) (left right : Cover ι W)

def Cover.valid (check : Box ι → W → Prop) (B : Box ι) : Cover ι W → Prop
  | .checked w => check B w
  | .split i l r => l.valid check (B.splitLo i) ∧ r.valid check (B.splitHi i)

theorem Cover.sound (check : Box ι → W → Prop) (feasible : (ι → ℚ) → Prop)
    (hs : ∀ B w, check B w → ∀ x, B.Contains x → ¬ feasible x)
    {B : Box ι} (T : Cover ι W) (hV : T.valid check B) {x : ι → ℚ} (hB : B.Contains x) :
    ¬ feasible x := by
  induction T generalizing B with
  | checked w => exact hs B w hV x hB
  | split i l r ihl ihr =>
    rcases B.split_covers hB i with hl | hr
    · exact ihl hV.1 hl
    · exact ihr hV.2 hr

#print axioms Cover.sound

end HTTrees.Separation
