module

public import HTTrees.TreeInitialPairMomentBridge
public import HTTrees.TreeSupportQLower

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

variable {V : Type*} [LinearOrder V]

theorem initial_pair_leaf_loss {G : SimpleGraph V} {D : Finset V} {p q x y : V}
    (edge : SupportEdge G D p q x y) (hp : p∈D) (hq : q∈D) (hx : G.Adj x p)
    {r : ℕ} (hr : 2≤r) :
    let E := (D.erase x).erase y
    let A := outsideClosed G E p
    momentL G D r X-vertexMomentL G D x r 1=momentL G A (r-2) 1 := by
  let E := (D.erase x).erase y
  let A := outsideClosed G E p
  let C := outsideClosed G D p
  have xD := Finset.mem_of_mem_erase edge.isolated₁.1
  have yD := Finset.mem_of_mem_erase edge.isolated₂.1
  have leaf : x∈leavesAt G D p := mem_leavesAt.mpr ⟨xD,hx,fun w hw ha => by
    by_contra hn
    exact edge.isolated₁.2 w (Finset.mem_erase.mpr ⟨hn,hw⟩) ha⟩
  have uy (w : V) (hw : w∈D) (ha : G.Adj y w) : w=q := by
    by_contra hn
    exact edge.isolated₂.2 w (Finset.mem_erase.mpr ⟨hn,hw⟩) ha
  have yC : y∈C := mem_outsideClosed.mpr ⟨yD,edge.y_ne_p,fun bad => edge.adj.ne (uy p hp bad.symm)⟩
  have Xi := independenceSeries_isolated G C yC
    (fun w hw ha => (mem_outsideClosed.mp hw).2.2 (uy w (mem_outsideClosed.mp hw).1 ha ▸ edge.adj)) (X:ℚ⟦X⟧)
  have EA : C.erase y=A := by
    dsimp only [A,E,C]
    rw [outsideClosed_erase_commute,outsideClosed_erase_of_adj G D hx.symm]
  rw [EA] at Xi
  have L := forest_leaf_star_eq leaf hp r
  change _=momentL G A (r-2) 1
  rw [L,sub_sub_cancel]
  change coeff r (X*independenceSeries G C X*momentSubst X)=_
  rw [mul_assoc]
  rw [momentSubst_X,Xi,show ((1+X)*independenceSeries G A X)*ForestAnalytic.toZ=
    ((1+X)*ForestAnalytic.toZ)*independenceSeries G A X by ring,toZ_cancel]
  change coeff r (X*(X*independenceSeries G A X))=
    coeff (r-2) (independenceSeries G A X*momentSubst 1)
  rw [map_one,mul_one]
  conv_lhs => rw [← show r-1+1=r by omega,coeff_succ_X_mul,
    ← show r-2+1=r-1 by omega,coeff_succ_X_mul]

#print axioms initial_pair_leaf_loss

end HTTrees.Exterior
