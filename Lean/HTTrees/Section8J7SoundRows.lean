module

public import HTTrees.Section8J2SoundRows

@[expose] public section

namespace HTTrees.Section8

open ForestAnalytic
open scoped BigOperators

set_option allowUnsafeReducibility true
attribute [local reducible] System.nvar System.groups

def j7f₀ : Weight := weight fun j => (0,0,0,j)
def j7f₁ : Weight := weight fun j => (0,0,j,-j)
def j7f₂ : Weight := weight fun j => (0,0,1,-j)
def j7f₃ : Weight := weight fun j => (0,1,-1-j,j)

theorem j7_rowLinear_moment (j : Fin 16) (c : Int) (x : Fin 4→ℚ) (L : GroupMoments) :
    rowLinear .j7 (moment .j7 j.val c) x L = (c:ℚ)*momentTotal L j := by
  have E := rowLinear_moment .j7 j c none x L
  simp only [true_or,ite_true,Fin.sum_univ_two,momentTotal] at E ⊢
  exact E

theorem j7_rowLinear_capY (x : Fin 4→ℚ) (L : GroupMoments) :
    rowLinear .j7 (capY .j7) x L = (scale:ℚ)*L 1 0 := by
  have E := rowLinear_moment .j7 0 scale (some 1) x L
  simpa [System.groups,Fin.sum_univ_two,capY] using E

/-- Transfer the exact graph inequalities for a J7 box to all 17
integer-scaled linear rows used by its certificate. -/
theorem j7_rows_nonpos (idx c₀ u₀ c₁ u₁ c₂ u₂ c₃ u₃ : ℕ) (x : Fin 4→ℚ) (L : GroupMoments)
    (L0 : momentTotal L 0=1) (A0 : 362/1000≤momentTotal L 1)
    (A1 : momentTotal L 1+(34/100)*momentTotal L 15≤38766/100000)
    (A2 : momentTotal L 2≤(38766/100000)*momentTotal L 1)
    (AY : L 1 0≤82/100)
    (b : Weight→ℕ→ℚ)
    (hb : ∀ f k, rowLinear .j7 (bracket .j7 f k) x L = (scale:ℚ)*b f k)
    (hl : ((j4[idx]?.getD (0,0,0,0)).1:ℚ)/1000≤x 0+x 1+x 2+x 3)
    (hu : x 0+x 1+x 2+x 3≤((j4[idx]?.getD (0,0,0,0)).2.1:ℚ)/1000)
    (hOld : x 0+x 2≤(((j4[idx]?.getD (0,0,0,0)).2.2.1:ℚ)/1000)*momentTotal L 1)
    (hNew : (((j4[idx]?.getD (0,0,0,0)).2.2.2:ℚ)/1000)*momentTotal L 1≤x 0+x 1+x 2)
    (hx : x 0≤b j7f₀ u₀+2/1000000) (hy : x 1≤b j7f₁ u₁)
    (hz : x 2≤b j7f₂ u₂) (hw : x 3≤b j7f₃ u₃)
    (hRank : (((j4[idx]?.getD (0,0,0,0)).2.2.2:ℚ)/1000)*momentTotal L 1≤b wtT u₀+2/1000000)
    (hD : x 0+x 1≤41/100)
    (hQ : templateQ0 (momentTotal L 1)+(52/100)*momentTotal L 15≤
      x 0+x 1+x 2+x 3+2/1000000+b (crossWeight j7f₃) (4096-c₀)+b (crossWeight j7f₂) (4096-c₁)+
        b (crossWeight j7f₁) (4096-c₂)+b (crossWeight j7f₀) (4096-c₃))
    (hY : L 1 0≤x 0+x 1+x 2+x 3+2/1000000+b (crossWeight j7f₃) (4096-c₀)+
      b (crossWeight j7f₂) (4096-c₁)+b (crossWeight j7f₁) (4096-c₂)+b (crossWeight j7f₀) (4096-c₃))
    (hQ' : templateQ0 (momentTotal L 1)+(52/100)*momentTotal L 15≤
      x 0+x 1+x 2+x 3+2/1000000+b (crossWeight j7f₃) (4096-c₀)+b (crossWeight j7f₂) (4096-c₁)+
        41/100-x 0-x 1) :
    ∀ R ∈ (rowsJ7 idx #[(c₀,u₀),(c₁,u₁),(c₂,u₂),(c₃,u₃)]).toList, rowLinear .j7 R x L≤0 := by
  have C (z : Int) : rowLinear .j7 (constant6 .j7 z) x L = (z:ℚ)*30617 := by
    have H := j7_rowLinear_moment 0 (z*30617) x L
    simpa [constant6,L0] using H
  have F (z : Int) : rowLinear .j7 (first6 .j7 z) x L = (z:ℚ)*30617*momentTotal L 1 := by
    have H := j7_rowLinear_moment 1 (z*30617) x L
    simpa [first6] using H
  have EO₀ := rowLinear_ordinary .j7 (0:Fin 4) x L
  have EO₁ := rowLinear_ordinary .j7 (1:Fin 4) x L
  have EO₂ := rowLinear_ordinary .j7 (2:Fin 4) x L
  have EO₃ := rowLinear_ordinary .j7 (3:Fin 4) x L
  change rowLinear .j7 (ordinary .j7 0) x L = _ at EO₀
  change rowLinear .j7 (ordinary .j7 1) x L = _ at EO₁
  change rowLinear .j7 (ordinary .j7 2) x L = _ at EO₂
  change rowLinear .j7 (ordinary .j7 3) x L = _ at EO₃
  have Q : rowLinear .j7 (relaxedThreshold .j7) x L =
      (scale:ℚ)*(templateQ0 (momentTotal L 1)+(52/100)*momentTotal L 15) := by
    have E0 := j7_rowLinear_moment 0 (scale-25000*1000000) x L
    have E1 := j7_rowLinear_moment 1 (50000*1000000) x L
    have E15 := j7_rowLinear_moment 15 (520000*30617) x L
    change rowLinear .j7 (moment .j7 0 _) x L=_ at E0
    change rowLinear .j7 (moment .j7 1 _) x L=_ at E1
    change rowLinear .j7 (moment .j7 15 _) x L=_ at E15
    simp only [relaxedThreshold,rowLinear_add,E0,E1,E15,L0,mul_one]
    norm_num [scale,templateQ0]
    ring
  have E₂ := j7_rowLinear_moment 2 scale x L
  have E₁₅ := j7_rowLinear_moment 15 10409780000 x L
  change rowLinear .j7 (moment .j7 2 scale) x L = _ at E₂
  change rowLinear .j7 (moment .j7 15 10409780000) x L = _ at E₁₅
  intro R hR
  simp only [rowsJ7] at hR
  generalize j4[idx]?.getD (0,0,0,0)=d at hR hl hu hOld hNew hRank
  rcases d with ⟨dl,du,d0,d1⟩
  simp [commonRows] at hR
  simp only [j7f₀,j7f₁,j7f₂,j7f₃] at hx hy hz hw hQ hY hQ'
  rcases hR with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [rowLinear_add,rowLinear_sub,C,F,EO₀,EO₁,EO₂,EO₃,E₂,E₁₅,j7_rowLinear_capY,Q,epsilon,hb] <;>
    norm_num [scale] at *
  · linarith only [A0]
  · linarith only [A1]
  · linarith only [A2]
  · linarith only [AY]
  · linarith only [hl]
  · linarith only [hu]
  · linarith only [hOld]
  · linarith only [hNew]
  · linarith only [hx]
  · linarith only [hy]
  · linarith only [hz]
  · linarith only [hw]
  · linarith only [hRank]
  · linarith only [hD]
  · linarith only [hQ]
  · linarith only [hY]
  · linarith only [hQ']

#print axioms j7_rows_nonpos

end HTTrees.Section8
