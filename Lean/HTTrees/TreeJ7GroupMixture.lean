module

public import HTTrees.Section8GroupPrefixMixture
public import HTTrees.TreeJ2Measures

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 PowerSeries
open scoped BigOperators PowerSeries

variable {V : Type*} [LinearOrder V]

noncomputable def j7Measure (G : SimpleGraph V) (D : Finset V) (v : V) (r : ℕ)
    (R : ℚ⟦X⟧) (j : Fin 2) (f : ℚ⟦X⟧) : ℚ :=
  if j=0 then j2Measure G D v r 0 f+phi (r-1) (2*r-1) (f*R)
  else j2Measure G D v r 1 f-phi (r-1) (2*r-1) (f*R)

theorem j7_measure_total {G : SimpleGraph V} {D : Finset V} {v : V} (hv : v∈D)
    {r : ℕ} (hr : 0<r) (R f : ℚ⟦X⟧) :
    (∑ j, j7Measure G D v r R j f)=momentL G D r (X*f) := by
  rw [← j2Measure_total hv hr,Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [j7Measure,Fin.isValue,ite_true,show (1:Fin 2)≠0 by decide,ite_false]
  ring

/-- The exceptional homology mass is moved to group zero. It carries
failure quota r, whereas the old zero group has quota r−1.
Split those into two positive components before merging their atoms. -/
theorem j7_group_atom_mixture {G : SimpleGraph V} (hG : G.IsAcyclic) {D : Finset V}
    {v : V} (hv : v∈D) {r : ℕ} (hr : 62≤r) (hm : IsAdmissible G D (2*r:ℤ))
    (hP : 0<momentL G D r X) (R : ℚ⟦X⟧)
    (hR : ∀ i≤r-1, 0≤coeff i R)
    (hJ : ∀ i≤r-1, 0≤coeff i (j2KernelSeries G D v r 1-R)) :
    ∃ m : Fin 2 × AtomIndex→ℚ, (∀ a,0≤m a) ∧ (∑ a,m a=1) ∧
      (∀ j (h : Fin 16), h.val≤14 →
        (∑ a, m (j,a)*normalizedEntry a h)=j7Measure G D v r R j (X^h.val)/momentL G D r X) ∧
      (∑ a : Fin 2 × AtomIndex, m a*normalizedEntry a.2 15)≤1/((r:ℚ)-1) := by
  let S : Fin 3→ℚ⟦X⟧ := ![j2KernelSeries G D v r 0,j2KernelSeries G D v r 1-R,R]
  let B : Fin 3→ℕ := ![r-1,r,r]
  let P := momentL G D r X
  have Bs (j : Fin 3) : r-1≤B j := by fin_cases j <;> simp [B] <;> omega
  have pS (j : Fin 3) (i : ℕ) (hi : i≤r-1) : 0≤coeff i (S j) := by
    fin_cases j
    · exact vertexDifference_coeffNN hG hv hm i
    · exact hJ i hi
    · exact hR i hi
  have E0 (f : ℚ⟦X⟧) :
      phi (r-1) (r-1+B 0) (f*S 0)=j2Measure G D v r 0 f := rfl
  have E1 (f : ℚ⟦X⟧) :
      phi (r-1) (r-1+B 1) (f*S 1)=j7Measure G D v r R 1 f := by
    change phi (r-1) (r-1+r) (f*(j2KernelSeries G D v r 1-R)) = _
    rw [mul_sub,phi_sub]
    simp [j7Measure,j2Measure,j2Failures,show r-1+r=2*r-1 by omega]
  have E2 (f : ℚ⟦X⟧) :
      phi (r-1) (r-1+B 2) (f*S 2)=phi (r-1) (2*r-1) (f*R) := by
    change phi (r-1) (r-1+r) (f*R)=_
    rw [show r-1+r=2*r-1 by omega]
  have E02 (f : ℚ⟦X⟧) :
      phi (r-1) (r-1+B 0) (f*S 0)+phi (r-1) (r-1+B 2) (f*S 2)=j7Measure G D v r R 0 f := by
    rw [E0,E2]
    rfl
  have Norm : (∑ j, phi (r-1) (r-1+B j) (S j))=P := by
    have H := j7_measure_total (G:=G) hv (by omega : 0<r) R 1
    rw [Fin.sum_univ_two,mul_one] at H
    rw [Fin.sum_univ_three]
    rw [add_right_comm,← one_mul (S 0),← one_mul (S 2),← one_mul (S 1),E02,E1]
    exact H
  obtain ⟨m,hm0,hm1,hm,hm15⟩ :=
    atom_mixture_of_quota_groups_prefix S B hr Bs Bs pS hP Norm
  let M : Fin 2 × AtomIndex→ℚ := fun a => if a.1=0 then m (0,a.2)+m (2,a.2) else m (1,a.2)
  have M0 (a : AtomIndex) : M (0,a)=m (0,a)+m (2,a) := rfl
  have M1 (a : AtomIndex) : M (1,a)=m (1,a) := rfl
  have merge (f : AtomIndex→ℚ) : (∑ a : Fin 2 × AtomIndex, M a*f a.2)=
      (∑ a : Fin 3 × AtomIndex, m a*f a.2) := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_three]
    simp only [M0,M1,add_mul,Finset.sum_add_distrib]
    ring
  refine ⟨M,?_,?_,?_,?_⟩
  · rintro ⟨j,a⟩
    fin_cases j
    · exact add_nonneg (hm0 (0,a)) (hm0 (2,a))
    · exact hm0 (1,a)
  · simpa only [mul_one] using (merge fun _=>1).trans (by simpa only [mul_one] using hm1)
  · intro j h hh
    fin_cases j
    · change ∑ a, M (0,a)*normalizedEntry a h=_
      simp only [M0,add_mul,Finset.sum_add_distrib,hm 0 h hh,hm 2 h hh,← add_div,E02] <;> rfl
    · change ∑ a, M (1,a)*normalizedEntry a h=_
      simp only [M1,hm 1 h hh,E1] <;> rfl
  · exact (merge fun a=>normalizedEntry a 15).trans_le hm15

#print axioms j7_group_atom_mixture

end HTTrees.Exterior
