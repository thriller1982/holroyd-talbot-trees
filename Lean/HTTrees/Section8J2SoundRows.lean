module

public import HTTrees.TreeJ2BracketD

@[expose] public section

namespace HTTrees.Section8

open ForestAnalytic
open scoped BigOperators

set_option allowUnsafeReducibility true
attribute [local reducible] System.nvar System.groups

def j2f₀ : Weight := Section8.weight fun j => (0,0,j,0)
def j2f₁ : Weight := Section8.weight fun j => (0,j,-j,0)
def j2f₂ : Weight := Section8.weight fun j => (0,1-j,0,0)

abbrev GroupMoments := Fin 2 → Fin 16 → ℚ
def momentTotal (L : GroupMoments) (j : Fin 16) := L 0 j+L 1 j

theorem j2_rowLinear_moment (j : Fin 16) (c : Int) (x : Fin 4→ℚ) (L : GroupMoments) :
    rowLinear .j2 (moment .j2 j.val c) x L = (c:ℚ)*momentTotal L j := by
  have E := rowLinear_moment .j2 j c none x L
  simp only [true_or,ite_true,Fin.sum_univ_two,momentTotal] at E ⊢
  exact E

theorem j2_rowLinear_capY (x : Fin 4→ℚ) (L : GroupMoments) :
    rowLinear .j2 (capY .j2) x L = (scale:ℚ)*L 1 0 := by
  have E := rowLinear_moment .j2 0 scale (some 1) x L
  simpa [System.groups,Fin.sum_univ_two,capY] using E

theorem j2_rows_nonpos (cl c sl s hl h : ℕ) (x : Fin 4→ℚ) (L : GroupMoments)
    (L0 : momentTotal L 0=1) (A0 : 362/1000≤momentTotal L 1)
    (A1 : momentTotal L 1+(34/100)*momentTotal L 15≤38766/100000)
    (A2 : momentTotal L 2≤(38766/100000)*momentTotal L 1)
    (AY : L 1 0≤82/100)
    (b : Weight→ℕ→ℚ)
    (hb : ∀ f k, rowLinear .j2 (bracket .j2 f k) x L = (scale:ℚ)*b f k)
    (hbc : x 0+x 1+x 2≤43/100) (hnew : 489/1000≤x 0+x 1+x 2+x 3)
    (deg : x 0+x 3≤41/100)
    (ha : 489/1000≤x 0+b j2f₁ c+b j2f₂ c+2/1000000)
    (hy : x 0≤b j2f₀ c)
    (hu : x 1≤b j2f₁ s) (hw : x 2≤b j2f₂ s) (hz : x 3≤b j2f₁ (4096-sl))
    (hcap : x 1+x 3≤b j2f₁ (min c h)+b j2f₁ (4096-hl)+2/1000000)
    (hlast : 489/1000≤x 0+x 2+b j2f₁ (min c h)+2/1000000)
    (htQ : templateQ0 (momentTotal L 1)+(52/100)*momentTotal L 15≤
      x 0+x 1+x 2+x 3+b Exterior.j2f₃ (4096-cl)+2/1000000)
    (htY : L 1 0≤x 0+x 1+x 2+x 3+b Exterior.j2f₃ (4096-cl)+2/1000000) :
    ∀ R ∈ (rowsJ2 #[(cl,c),(sl,s),(hl,h)]).toList, rowLinear .j2 R x L≤0 := by
  have C (z : Int) : rowLinear .j2 (constant6 .j2 z) x L = (z:ℚ)*30617 := by
    have H := j2_rowLinear_moment 0 (z*30617) x L
    simpa [constant6,L0] using H
  have F (z : Int) : rowLinear .j2 (first6 .j2 z) x L = (z:ℚ)*30617*momentTotal L 1 := by
    have H := j2_rowLinear_moment 1 (z*30617) x L
    simpa [first6] using H
  have EO₀ := rowLinear_ordinary .j2 (0:Fin 4) x L
  have EO₁ := rowLinear_ordinary .j2 (1:Fin 4) x L
  have EO₂ := rowLinear_ordinary .j2 (2:Fin 4) x L
  have EO₃ := rowLinear_ordinary .j2 (3:Fin 4) x L
  change rowLinear .j2 (ordinary .j2 0) x L = _ at EO₀
  change rowLinear .j2 (ordinary .j2 1) x L = _ at EO₁
  change rowLinear .j2 (ordinary .j2 2) x L = _ at EO₂
  change rowLinear .j2 (ordinary .j2 3) x L = _ at EO₃
  have Q : rowLinear .j2 (relaxedThreshold .j2) x L =
      (scale:ℚ)*(templateQ0 (momentTotal L 1)+(52/100)*momentTotal L 15) := by
    have E0 := j2_rowLinear_moment 0 (scale-25000*1000000) x L
    have E1 := j2_rowLinear_moment 1 (50000*1000000) x L
    have E15 := j2_rowLinear_moment 15 (520000*30617) x L
    change rowLinear .j2 (moment .j2 0 _) x L=_ at E0
    change rowLinear .j2 (moment .j2 1 _) x L=_ at E1
    change rowLinear .j2 (moment .j2 15 _) x L=_ at E15
    simp only [relaxedThreshold,rowLinear_add,E0,E1,E15,L0,mul_one]
    norm_num [scale,templateQ0]
    ring
  have E₂ := j2_rowLinear_moment 2 scale x L
  have E₁₅ := j2_rowLinear_moment 15 10409780000 x L
  change rowLinear .j2 (moment .j2 2 scale) x L = _ at E₂
  change rowLinear .j2 (moment .j2 15 10409780000) x L = _ at E₁₅
  intro R hR
  simp [rowsJ2,commonRows] at hR
  simp only [j2f₀,j2f₁,j2f₂,Exterior.j2f₃] at ha hy hu hw hz hcap hlast htQ htY
  rcases hR with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [rowLinear_add,rowLinear_sub,C,F,EO₀,EO₁,EO₂,EO₃,E₂,E₁₅,j2_rowLinear_capY,Q,epsilon,hb] <;>
    norm_num [scale] at *
  · linarith only [A0]
  · linarith only [A1]
  · linarith only [A2]
  · linarith only [AY]
  · linarith only [hbc]
  · linarith only [hnew]
  · linarith only [deg]
  · linarith only [ha]
  · linarith only [hy]
  · linarith only [hu]
  · linarith only [hw]
  · linarith only [hz]
  · linarith only [hcap]
  · linarith only [hlast]
  · linarith only [htQ]
  · linarith only [htY]

#print axioms j2_rows_nonpos

end HTTrees.Section8
