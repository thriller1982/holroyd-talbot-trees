module

public import HTTrees.ForestVertexMoments
public import HTTrees.TemplateTailMonotonicity
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

/-- An affine binomial-slice bound lifts to every nonnegative coefficient mixture. -/
theorem phi_mix_affine {k B : ℕ} {S F : ℚ⟦X⟧} {a b : ℚ} (hS : CoeffNN S)
    (h : ∀ K≤k, phi K (K+B) F ≤ a*phi K (K+B) X+b*phi K (K+B) 1) :
    phi k (k+B) (F*S) ≤ a*phi k (k+B) (X*S)+b*phi k (k+B) S := by
  rw [mul_comm F S,mul_comm X S,← mul_one S,phi_mixture (Nat.le_add_right k B),
    phi_mixture (Nat.le_add_right k B),phi_mixture (Nat.le_add_right k B),
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  simp only [mul_one]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have he : k+B-i=k-i+B := by omega
  rw [he]
  have H := mul_le_mul_of_nonneg_left (h (k-i) (Nat.sub_le ..)) (hS i)
  linear_combination H

variable {V : Type*} [DecidableEq V]

theorem vertexTemplateF_mul_X (d : ℕ) :
    X*vertexTemplateF d=(1-momentX^d)*momentF := by
  rw [one_sub_momentX_pow_mul_F,vertexTemplateF,← mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have HC : (C (2 : ℚ) : ℚ⟦X⟧)=2 := by rw [show (2:ℚ)=1+1 by norm_num,map_add,map_one]; norm_num
  rw [HC,momentG]
  ring

noncomputable def forestTemplateNumerator (G : SimpleGraph V) (D : Finset V) (v : V)
    (r d : ℕ) : ℚ :=
  momentL G D r ((1-momentX^d)*momentF)+vertexMomentL G D v r (momentX^d)

theorem vertexMomentL_add (G : SimpleGraph V) (D : Finset V) (v : V) {r : ℕ}
    (hr : 0<r) (F H : ℚ⟦X⟧) :
    vertexMomentL G D v r (F+H)=vertexMomentL G D v r F+vertexMomentL G D v r H := by
  rw [vertexMomentL_eq_phi G D v hr,add_mul,phi_add,
    vertexMomentL_eq_phi G D v hr,vertexMomentL_eq_phi G D v hr]

/-- Exact, unnormalized form of the paper's template identity. -/
theorem forestTemplateNumerator_decompose {G : SimpleGraph V} {D : Finset V} {v : V}
    (hv : v∈D) {r : ℕ} (hr : 0<r) (d : ℕ) :
    forestTemplateNumerator G D v r d =
      phi (r-1) (2*r-2) (vertexTemplateF d*vertexDifference G D v (2*r-1))+
      vertexMomentL G D v r (vertexTemplateH d) := by
  rw [forestTemplateNumerator,← vertexTemplateF_mul_X,momentL_vertex_decompose hv hr,
    vertexTemplateH,vertexMomentL_add G D v hr]
  ring

set_option maxHeartbeats 1000000 in
theorem forestTemplateNumerator_le_of_affine {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} (hv : v∈D) {r d : ℕ} {a b0 b1 : ℚ}
    (hr : 0<r) (hm : IsAdmissible G D (2*r))
    (h0 : ∀ K<r, phi K (K+(r-1)) (vertexTemplateF d) ≤
      a*phi K (K+(r-1)) X+b0*phi K (K+(r-1)) 1)
    (h1 : ∀ K<r, phi K (K+r) (vertexTemplateH d) ≤
      a*phi K (K+r) X+b1*phi K (K+r) 1) :
    forestTemplateNumerator G D v r d ≤ a*momentL G D r (X*X)+
      b0*momentL G D r X+(b1-b0)*vertexMomentL G D v r 1 := by
  let S := vertexDifference G D v (2*r-1)
  let H := forestH G (outsideClosed G D v) (2*r-1 : ℤ)
  have hS : CoeffNN S := vertexDifference_coeffNN hG hv hm
  have hH : CoeffNN H := coeffNN_forestH hG (hm.outsideClosed hv)
  have H0 := phi_mix_affine (k:=r-1) (B:=r-1) hS (fun K hK => h0 K (by omega))
  have H1 := phi_mix_affine (k:=r-1) (B:=r) hH (fun K hK => h1 K (by omega))
  rw [show r-1+(r-1)=2*r-2 by omega] at H0
  rw [show r-1+r=2*r-1 by omega] at H1
  have He (F : ℚ⟦X⟧) : vertexMomentL G D v r F=phi (r-1) (2*r-1) (F*H) := by
    rw [vertexMomentL_eq_phi G D v hr,show ((2*r-1 : ℕ) : ℤ)=(2*r-1 : ℤ) by omega]
  rw [← He,← He X,← show (1 : ℚ⟦X⟧)*H=H by rw [one_mul],← He] at H1
  have E0 : momentL G D r X = phi (r-1) (2*r-2) S + vertexMomentL G D v r 1 := by
    simpa only [mul_one,one_mul] using momentL_vertex_decompose hv hr (1 : ℚ⟦X⟧)
  have E1 : momentL G D r (X*X) = phi (r-1) (2*r-2) (X*S) + vertexMomentL G D v r X :=
    momentL_vertex_decompose hv hr X
  rw [E0,E1,forestTemplateNumerator_decompose hv hr]
  exact (add_le_add H0 H1).trans (by ring_nf; rfl)

#print axioms forestTemplateNumerator_decompose
#print axioms forestTemplateNumerator_le_of_affine

end HTTrees.ForestAnalytic
