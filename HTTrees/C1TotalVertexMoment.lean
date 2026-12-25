module

public import HTTrees.ForestDoubleSupport
public import HTTrees.ForestMomentDual

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

variable {V : Type*} [DecidableEq V]

private theorem X_mul_derivative_pow (n : ℕ) :
    X*derivative ((X : ℚ⟦X⟧)^n) = (n : ℚ) • (X : ℚ⟦X⟧)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Derivation.leibniz,derivative_X,smul_eq_mul,smul_eq_mul,mul_one,
      mul_add,show X*((X : ℚ⟦X⟧)*derivative (X^n))= (X*derivative (X^n))*X by ring,ih]
    simp only [Nat.cast_succ,Algebra.smul_def,map_add,map_one]
    ring

private theorem independenceSeries_present_sum (G : SimpleGraph V) (D : Finset V) {v : V} (hv : v∈D) :
    X*independenceSeries G (outsideClosed G D v) (X : ℚ⟦X⟧) =
      ∑ s ∈ (independentFaces G D).filter (fun s => v∈s), X^s.card := by
  rw [faces_present G D hv]
  let F := independentFaces G (outsideClosed G D v)
  have no_v (s : Finset V) (hs : s∈F) : v∉s :=
    fun h => (mem_outsideClosed.mp ((mem_independentFaces.mp hs).1 h)).2.1 rfl
  have H : Set.InjOn (insert v) (F : Set (Finset V)) := by
    intro s hs t ht he
    simpa [Finset.erase_insert,no_v s hs,no_v t ht] using
      congrArg (fun a : Finset V => a.erase v) he
  rw [Finset.sum_image H,independenceSeries,Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs => by rw [Finset.card_insert_of_notMem (no_v s hs),pow_succ']

theorem independenceSeries_link_sum_euler (G : SimpleGraph V) (D : Finset V) :
    ∑ v∈D, X*independenceSeries G (outsideClosed G D v) (X : ℚ⟦X⟧) =
      X*derivative (independenceSeries G D (X : ℚ⟦X⟧)) := by
  calc
    _ = ∑ v∈D,∑ s ∈ independentFaces G D, if v∈s then (X : ℚ⟦X⟧)^s.card else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [independenceSeries_present_sum G D hv,Finset.sum_filter]
    _ = ∑ s ∈ independentFaces G D,∑ v∈D, if v∈s then (X : ℚ⟦X⟧)^s.card else 0 :=
      Finset.sum_comm
    _ = _ := by
      rw [independenceSeries,map_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      rw [← Finset.sum_filter,show D.filter (·∈s)=s by
        ext u
        exact ⟨fun h => (Finset.mem_filter.mp h).2,
          fun hu => Finset.mem_filter.mpr ⟨(mem_independentFaces.mp hs).1 hu,hu⟩⟩,
        Finset.sum_const,X_mul_derivative_pow,Nat.cast_smul_eq_nsmul]

private theorem geom_neg_derivative :
    derivative (geom (-1) : ℚ⟦X⟧)=-(geom (-1) : ℚ⟦X⟧)^2 := by
  let g : ℚ⟦X⟧ := geom (-1)
  have E : (1+X : ℚ⟦X⟧)*g=1 := one_add_X_mul_geom_neg
  have H := congrArg (fun a : ℚ⟦X⟧ => derivative a) E
  rw [Derivation.leibniz,map_add,derivative_X,Derivation.map_one_eq_zero,zero_add,
    smul_eq_mul,smul_eq_mul,mul_one] at H
  have M := congrArg (fun a : ℚ⟦X⟧ => a*g) H
  rw [add_mul,zero_mul,show ((1+X)*derivative g)*g=((1+X)*g)*derivative g by ring,
    E,one_mul] at M
  change derivative g=-(g^2)
  linear_combination M

theorem forest_sum_vertex_first_moments (G : SimpleGraph V) (D : Finset V) {r : ℕ} (hr : 0<r) :
    ∑ v∈D, vertexMomentL G D v r X =
      ((r-1 : ℕ) : ℚ)*momentL G D r X+momentL G D r (X*X) := by
  let Z := independenceSeries G D (X : ℚ⟦X⟧)
  let g : ℚ⟦X⟧ := geom (-1)
  have E : ∑ v∈D, vertexMomentL G D v r X=coeff r ((X*derivative Z)*toZ) := by
    simp only [vertexMomentL,momentSubst_X,← map_sum,← Finset.sum_mul]
    rw [independenceSeries_link_sum_euler]
  have F : (X*derivative Z)*toZ =
      X*(X*derivative (Z*g))+Z*(toZ*toZ) := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,show derivative g=-(g^2) from geom_neg_derivative,toZ]
    ring
  rw [E,F,map_add,← show r-1+1=r by omega,coeff_succ_X_mul,coeff_X_mul_forest_derivative]
  have R : coeff (r-1) (Z*g)=momentL G D r X := by
    change _ = coeff r (Z*momentSubst X)
    rw [momentSubst_X,toZ,show Z*(X*g)=X*(Z*g) by ring,
      ← show r-1+1=r by omega,coeff_succ_X_mul,Nat.add_sub_cancel]
  have Q : coeff r (Z*(toZ*toZ))=momentL G D r (X*X) := by
    change _ = coeff r (Z*momentSubst (X*X))
    rw [map_mul momentSubst,momentSubst_X]
  rw [R,show r-1+1=r by omega,Q,mul_comm (momentL G D r X)]

#print axioms independenceSeries_link_sum_euler
#print axioms forest_sum_vertex_first_moments

end HTTrees.ForestAnalytic
