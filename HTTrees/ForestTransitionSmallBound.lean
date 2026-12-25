module

public import HTTrees.ForestTransitionAffine

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

theorem transitionP_pos_of_rank_check {r : ℕ} {rows : Array (Array Nat)}
    (H : transitionSmallRankCheck r rows=true) : 0<transitionP r := by
  unfold transitionSmallRankCheck at H
  have E := (of_decide_eq_true (Bool.and_eq_true_iff.mp H).1).1
  have h : (0 : ℚ)≤transitionSmallError r 2 := by positivity
  linarith only [E,h]

variable {V : Type*} [DecidableEq V]

/-- §5 finite comparisons, lifted from the checked rational slopes to the
actual normalized forest template. The explicit hypotheses on Q and a
are the separate graph estimates used by the paper. -/
theorem forest_transition_small_gap {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} (hv : v∈D) {r d mode : ℕ}
    (hr : 4≤r) (hr' : r≤21) (hd : 1≤d) (hd' : d≤r)
    (hm : IsAdmissible G D (2*r)) (hmode : mode<3) (hmode0 : mode=0 → d=r)
    (hP : 0<momentL G D r X) (Q : ℚ) :
    let P := momentL G D r X
    let a := momentL G D r (X*X)/P
    let Y := vertexMomentL G D v r 1/P
    let M := forestTemplateNumerator G D v r d/P
    0≤a → a≤transitionSmallA r →
    1/(1+a+4/(27*((r : ℚ)-1)))≤Q →
    (29/100≤a → 1-(1/2-a)/(61234/100000)+53/(100*r)≤Q) →
    0≤Y → (mode=1 → Y≤Q) → (mode=2 → Y≤45/100) →
    (transitionSmallError r mode : ℚ) <
      (Q-M)*(if mode=1 then transitionP r*transitionEta r else transitionP r) := by
  let P := momentL G D r X
  let a := momentL G D r (X*X)/P
  let Y := vertexMomentL G D v r 1/P
  let M := forestTemplateNumerator G D v r d/P
  dsimp only
  intro ha hb hq0 hq1 hY hYQ hYsmall
  have HP : P≠0 := ne_of_gt hP
  have chk := transitionSmall_rankCheck hr hr'
  refine transitionSmall_rank_gap (r:=r) (d:=d) (mode:=mode) (a:=a) (M:=M) (Q:=Q) (Y:=Y)
    chk hr hd hd' hmode hmode0 ha hb hq0 hq1 hY hYQ hYsmall ?_ ?_ (transitionP_pos_of_rank_check chk).le
  · intro l hl hh
    have H := forestTemplateNumerator_le_transition_last (D:=D) (v:=v) (l:=l) hG (by omega) hm
    change forestTemplateNumerator G D v r d/P≤_
    apply (div_le_iff₀ hP).mpr
    have E : (((l : ℚ)/100)*a+transitionIntercept r d 1 l r)*P=
        ((l : ℚ)/100)*momentL G D r (X*X)+transitionIntercept r d 1 l r*P := by
      dsimp only [a]; field_simp <;> ring
    rw [E]
    simpa only [hmode0 hh] using H
  · intro l hl
    have H := forestTemplateNumerator_le_transition (d:=d) (l:=l) hG hv (by omega) hm
    change forestTemplateNumerator G D v r d/P≤_
    apply (div_le_iff₀ hP).mpr
    have E : (((l : ℚ)/100)*a+transitionIntercept r d 0 l r+
        (transitionIntercept r d 1 l r-transitionIntercept r d 0 l r)*Y)*P=
      ((l : ℚ)/100)*momentL G D r (X*X)+transitionIntercept r d 0 l r*P+
        (transitionIntercept r d 1 l r-transitionIntercept r d 0 l r)*vertexMomentL G D v r 1 := by
      dsimp only [a,Y]; field_simp <;> ring
    rw [E]
    exact H

#print axioms forest_transition_small_gap

end HTTrees.ForestAnalytic
