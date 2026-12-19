module

public import HTTrees.TreeJ5LinearRows

@[expose] public section

namespace HTTrees.Section8

open ForestAnalytic
set_option allowUnsafeReducibility true
attribute [local reducible] System.nvar System.groups

theorem j5_rows_nonpos (idx sl s pl p : ℕ) (x : Fin 2 → ℚ) (L : Fin 16→ℚ)
    (L0 : L 0=1)
    (A0 : 362/1000≤L 1) (A1 : L 1+(34/100)*L 15≤38766/100000)
    (A2 : L 2≤(38766/100000)*L 1)
    (Hₗ : ((j4[idx]?.getD (0,0,0,0)).1:ℚ)/1000≤x 0+x 1)
    (Hₕ : x 0+x 1≤((j4[idx]?.getD (0,0,0,0)).2.1:ℚ)/1000)
    (H₀ : (((j4[idx]?.getD (0,0,0,0)).2.2.1:ℚ)/1000)*L 1≤x 0)
    (H₁ : x 0≤(((j4[idx]?.getD (0,0,0,0)).2.2.2:ℚ)/1000)*L 1)
    (bT bQ bW₀ bW₁ : ℚ)
    (BT : rowLinear .j5 (bracket .j5 wtT s) x (fun _ => L) = (scale:ℚ)*bT)
    (BQ : rowLinear .j5 (bracket .j5 wtQ p) x (fun _ => L) = (scale:ℚ)*bQ)
    (BW₀ : rowLinear .j5 (bracket .j5 wtQ2T (4096-sl)) x (fun _ => L) = (scale:ℚ)*bW₀)
    (BW₁ : rowLinear .j5 (bracket .j5 wtQ (4096-pl)) x (fun _ => L) = (scale:ℚ)*bW₁)
    (X₀ : x 0≤bT) (X₁ : x 1≤bQ)
    (D : templateQ0 (L 1)+(52/100)*L 15≤x 0+x 1+bW₀+bW₁) :
    ∀ R ∈ (rowsJ5 idx #[(sl,s),(pl,p)]).toList, rowLinear .j5 R x (fun _ => L)≤0 := by
  intro R hR
  simp [rowsJ5,commonRows] at hR
  have EO₀ := rowLinear_ordinary .j5 (0:Fin 2) x (fun _ => L)
  have EO₁ := rowLinear_ordinary .j5 (1:Fin 2) x (fun _ => L)
  have E₂ := j5_rowLinear_moment 2 scale x L
  have E₁₅ := j5_rowLinear_moment 15 (340000*30617) x L
  change rowLinear .j5 (ordinary .j5 0) x (fun _ => L)=(scale:ℚ)*x 0 at EO₀
  change rowLinear .j5 (ordinary .j5 1) x (fun _ => L)=(scale:ℚ)*x 1 at EO₁
  change rowLinear .j5 (moment .j5 2 scale) x (fun _ => L) = _ at E₂
  change rowLinear .j5 (moment .j5 15 10409780000) x (fun _ => L) = _ at E₁₅
  rcases hR with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [rowLinear_add,rowLinear_sub,j5_rowLinear_constant _ x L L0,
      j5_rowLinear_first,j5_rowLinear_threshold x L L0,EO₀,EO₁,E₂,E₁₅,BT,BQ,BW₀,BW₁]
  all_goals push_cast; norm_num [scale] at *
  · linarith only [A0]
  · linarith only [A1]
  · linarith only [A2]
  · linarith only [Hₗ]
  · linarith only [Hₕ]
  · linarith only [H₀]
  · linarith only [H₁]
  · linarith only [X₀]
  · linarith only [X₁]
  · linarith only [D]

#print axioms j5_rows_nonpos

end HTTrees.Section8
