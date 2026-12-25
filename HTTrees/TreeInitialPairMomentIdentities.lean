module

public import HTTrees.TreeInitialPairDomains
public import HTTrees.ForestMiddleMomentFinal

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

variable {V : Type*} [LinearOrder V]

theorem initial_pair_moment_identity {G : SimpleGraph V} {D : Finset V} {p q x y : V}
    (h : SupportEdge G D p q x y) (hp : p∈D) (hq : q∈D)
    (hx : G.Adj x p) (hy : G.Adj y q) {r : ℕ} (hr : 2≤r) (f : ℚ⟦X⟧) :
    let E := (D.erase x).erase y
    let A := outsideClosed G E p
    let B := outsideClosed G E q
    let U := (E.erase p).erase q
    let M := (2*r-2 : ℤ)
    momentL G D r (X*f)=
      phi (r-1) (2*r-1) (f*forestH G (insert x U) (2*r-1:ℤ))+
      phi (r-2) (2*r-2) (f*forestH G A M)+phi (r-2) (2*r-2) (f*forestH G B M) := by
  let E := (D.erase x).erase y
  let A := outsideClosed G E p
  let B := outsideClosed G E q
  let U := (E.erase p).erase q
  let M := (2*r-2 : ℤ)
  obtain ⟨eqD,_,eqU⟩ := initial_pair_forestH h hp hq hx hy (2*r:ℤ)
  change forestH G D (2*r:ℤ)=forestH G U M+X*(forestH G A M+forestH G B M) at eqD
  change forestH G (insert x U) (2*r-1:ℤ)=forestH G U M at eqU
  dsimp only
  change momentL G D r (X*f)=phi (r-1) (2*r-1) (f*forestH G (insert x U) (2*r-1:ℤ))+
      phi (r-2) (2*r-2) (f*forestH G A M)+phi (r-2) (2*r-2) (f*forestH G B M)
  rw [momentL_eq_phi,eqD,mul_assoc]
  have F := phi_X_mul (r-1) (2*r-1) (f*(forestH G U M+X*(forestH G A M+forestH G B M)))
  rw [show r-1+1=r by omega,show 2*r-1+1=2*r by omega] at F
  rw [F,mul_add,phi_add,eqU,
    show f*(X*(forestH G A M+forestH G B M))=X*(f*forestH G A M+f*forestH G B M) by ring]
  have P := phi_X_mul (r-2) (2*r-2) (f*forestH G A M+f*forestH G B M)
  rw [show r-2+1=r-1 by omega,show 2*r-2+1=2*r-1 by omega] at P
  rw [P,phi_add,add_assoc]

#print axioms initial_pair_moment_identity

theorem initial_pair_isolate_moment {G : SimpleGraph V} {D : Finset V} {p q x y : V}
    (h : SupportEdge G D p q x y) (hp : p∈D) (hq : q∈D)
    (hx : G.Adj x p) (hy : G.Adj y q) {r : ℕ} (hr : 2≤r) (f : ℚ⟦X⟧) :
    let U := ((((D.erase x).erase y).erase p).erase q)
    phi (r-1) (2*r-1) (X*f*forestH G (insert x U) (2*r-1:ℤ))=
      phi (r-2) (2*r-2) (f*forestH G U (2*r-2:ℤ)) := by
  let U := ((((D.erase x).erase y).erase p).erase q)
  obtain ⟨_,_,eqU⟩ := initial_pair_forestH h hp hq hx hy (2*r:ℤ)
  change forestH G (insert x U) (2*r-1:ℤ)=forestH G U (2*r-2:ℤ) at eqU
  dsimp only
  rw [eqU,mul_assoc]
  have F := phi_X_mul (r-2) (2*r-2) (f*forestH G U (2*r-2:ℤ))
  rwa [show r-2+1=r-1 by omega,show 2*r-2+1=2*r-1 by omega] at F

#print axioms initial_pair_isolate_moment

end HTTrees.Exterior
