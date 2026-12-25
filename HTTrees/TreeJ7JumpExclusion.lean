module

public import HTTrees.TreeJ7Capacities

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation PowerSeries
open scoped PowerSeries BigOperators

/-- Exclude a J7 jump from its raw four-cut numeric data on the
actual normalized ambients, provided the selected grid row is verified. -/
theorem j7_jump_excluded_of_cover {n r : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    {v : Fin n} (hv : v∈D) (hr : 62≤r) (hn : 2*r-3≤n) (i : Fin 6)
    (A B C : ExteriorAmbient n) (Q : ℤ⟦X⟧)
    (hA : A.HasDepth (2*r-3)) (hB : B.HasDepth (2*r-3)) (hC : C.HasDepth (2*r-3))
    (nA : A.normalization (2*r-3)=forestH G (outsideClosed G D v) (2*r-1:ℤ)-dimensionNormalize (2*r-1) Q)
    (nB : B.normalization (2*r-3)=forestH G (D.erase v) (2*r-1:ℤ)+dimensionNormalize (2*r-1) (X*Q))
    (nC : C.normalization (2*r-3)=forestH G D (2*r-1:ℤ))
    (hP : 0<momentL G D r X) (hLaurent : momentL G D r 1≤5*momentL G D r X)
    (c x w : Fin 4→ℚ) (hc : ∀ j, 0≤c j ∧ c j≤1) (hw : ∀ j, 0≤w j) (hx : ∀ i, 0≤x i) (hx' : ∀ i, x i≤1)
    (a Y : ℚ) (ha : a=momentL G D r (X^2)/momentL G D r X)
    (A0 : 362/1000≤a) (A1 : a≤templateR-(35/100)/(r:ℚ))
    (A2 : momentL G D r (X^3)/momentL G D r X≤(38766/100000)*a) (AY : Y≤82/100)
    (hl : ((j4[i.val]?.getD (0,0,0,0)).1:ℚ)/1000≤x 0+x 1+x 2+x 3)
    (hu : x 0+x 1+x 2+x 3≤((j4[i.val]?.getD (0,0,0,0)).2.1:ℚ)/1000)
    (hOld : x 0+x 2≤(((j4[i.val]?.getD (0,0,0,0)).2.2.1:ℚ)/1000)*a)
    (hNew : (((j4[i.val]?.getD (0,0,0,0)).2.2.2:ℚ)/1000)*a≤x 0+x 1+x 2)
    (T : GridCover (Fin (.j7 : System).ncut) Witness)
    (hT : T.valid (certificateCheck .j7 i.val atomColumns) (orderRequired .j7) (unitGrid .j7)) :
    let P := momentL G D r X
    let R := dimensionNormalize (2*r-1) Q
    let Xc := j7XCap A B r P
    let Wc := j7WCap A B r P
    let N := j7NCap C r P
    Y=j7Measure G D v r R 1 1/P →
    (∃ m : Fin 2 × AtomIndex→ℚ, (∀ a,0≤m a) ∧ (∑ a,m a=1) ∧
      (∀ j (h : Fin 16), h.val≤14 →
        (∑ a, m (j,a)*normalizedEntry a h)=j7Measure G D v r R j (X^h.val)/P) ∧
      (∑ a : Fin 2 × AtomIndex, m a*normalizedEntry a.2 15)≤1/((r:ℚ)-1)) →
    x 0≤Xc 0 (c 0)+2/1000000 →
    x 1≤Xc 1 (c 1) → x 2≤Xc 2 (c 2) → x 3≤Xc 3 (c 3) →
    w 0≤Wc 0 (1-c 0)+2/1000000 →
    w 1≤Wc 1 (1-c 1) → w 2≤Wc 2 (1-c 2) → w 3≤Wc 3 (1-c 3) →
    (((j4[i.val]?.getD (0,0,0,0)).2.2.2:ℚ)/1000)*a≤N (c 0)+2/1000000 →
    max (templateQ0 a+(53/100)/(r:ℚ)) Y≤x 0+x 1+x 2+x 3+w 0+w 1+w 2+w 3 →
    x 0+x 1+w 2+w 3≤41/100 → False := by
  intro P R Xc Wc N hY atoms x0 x1 x2 x3 w0 w1 w2 w3 nw tot deg
  let b := j7BracketMass G D v r R
  obtain ⟨mX,mW,mN⟩ := j7_capacities_mono hr hn A B C hA hB hC hP.le
  have bC (j : Fin 4) (l : ℕ) : b (j7XWeight j) (min l 4096)=b (j7XWeight j) l := by
    fin_cases j <;> exact j7_regular_bracket_clamp G D v r R _ l (by decide) (by decide)
  have nCl (l : ℕ) : b wtT (min l 4096)=b wtT l :=
    j7_regular_bracket_clamp G D v r R _ l (by decide) (by decide)
  have Bc (l : ℕ) (hl : l≤4096) :=
    j7_capacities_brackets hv hr A B C Q nA nB nC hP.le hLaurent hl
  have boxes := j7_box_from_cuts b Xc Wc N mX mW mN
    (fun j l hl=>(Bc l hl).1 j) (fun j l hl=>(Bc l hl).2.1 j) (fun l hl=>(Bc l hl).2.2)
    bC nCl c x w hc a _ Y _ x0 x1 x2 x3 w0 w1 w2 w3 nw tot deg
  have feasible := j7_forest_relaxed_feasible hv hr i R c x hx hx' hP a Y ha hY A0 A1 A2 AY hl hu hOld hNew
    (by linarith only [deg,hw 2,hw 3]) atoms boxes
  exact relaxedInfeasible_of_gridCover .j7 i.val atomColumns T hT
    (fun j=>(hc j).1) (fun j=>(hc j).2) feasible

#print axioms j7_jump_excluded_of_cover

end HTTrees.Exterior
