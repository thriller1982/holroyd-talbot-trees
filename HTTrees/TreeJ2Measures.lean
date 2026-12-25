module

public import HTTrees.TreeJ2GroupMixture
public import HTTrees.TreeDegreePhiForest
public import HTTrees.ExteriorAtomicPostorder

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries Section8
open scoped BigOperators PowerSeries

variable {V : Type*} [LinearOrder V]

noncomputable def j2KernelSeries (G : SimpleGraph V) (D : Finset V) (v : V) (r : ℕ)
    (j : Fin 2) : ℚ⟦X⟧ :=
  if j=0 then vertexDifference G D v (2*r-1:ℤ)
  else forestH G (outsideClosed G D v) (2*r-1:ℤ)

def j2Failures (r : ℕ) (j : Fin 2) : ℕ := if j=0 then r-1 else r

noncomputable def j2Measure (G : SimpleGraph V) (D : Finset V) (v : V) (r : ℕ)
    (j : Fin 2) (f : ℚ⟦X⟧) : ℚ :=
  phi (r-1) (r-1+j2Failures r j) (f*j2KernelSeries G D v r j)

theorem j2Measure_zero (G : SimpleGraph V) (D : Finset V) (v : V) {r : ℕ} (hr : 0<r) (f : ℚ⟦X⟧) :
    j2Measure G D v r 0 f=phi (r-1) (2*r-2) (f*vertexDifference G D v (2*r-1:ℤ)) := by
  simp [j2Measure,j2KernelSeries,j2Failures,show r-1+(r-1)=2*r-2 by omega]

theorem j2Measure_one (G : SimpleGraph V) (D : Finset V) (v : V) {r : ℕ} (hr : 0<r) (f : ℚ⟦X⟧) :
    j2Measure G D v r 1 f=vertexMomentL G D v r f := by
  rw [vertexMomentL_eq_phi G D v hr,show ((2*r-1:ℕ):ℤ)=2*(r:ℤ)-1 by omega]
  simp [j2Measure,j2KernelSeries,j2Failures,show r-1+r=2*r-1 by omega]

theorem j2Measure_total {G : SimpleGraph V} {D : Finset V} {v : V} (hv : v∈D)
    {r : ℕ} (hr : 0<r) (f : ℚ⟦X⟧) :
    ∑ j : Fin 2, j2Measure G D v r j f = momentL G D r (X*f) := by
  rw [Fin.sum_univ_two,j2Measure_zero G D v hr,j2Measure_one G D v hr,momentL_vertex_decompose hv hr]

theorem j2_vertex_atom_mixture {G : SimpleGraph V} (hG : G.IsAcyclic) {D : Finset V}
    {v : V} (hv : v∈D) {r : ℕ} (hr : 62≤r) (hm : IsAdmissible G D (2*r:ℤ))
    (hP : 0<momentL G D r X) :
    ∃ m : Fin 2 × AtomIndex→ℚ, (∀ a,0≤m a) ∧ (∑ a,m a=1) ∧
      (∀ j (h : Fin 16), h.val≤14 →
        (∑ a, m (j,a)*normalizedEntry a h)=j2Measure G D v r j (X^h.val)/momentL G D r X) ∧
      (∑ a : Fin 2 × AtomIndex, m a*normalizedEntry a.2 15)≤1/((r:ℚ)-1) := by
  have K (j : Fin 2) : r-1≤j2Failures r j := by unfold j2Failures; split <;> omega
  have H (j : Fin 2) : CoeffNN (j2KernelSeries G D v r j) := by
    unfold j2KernelSeries
    split
    · exact vertexDifference_coeffNN hG hv hm
    · exact coeffNN_forestH hG (hm.outsideClosed hv)
  have Norm := j2Measure_total (G:=G) hv (by omega : 0<r) (1:ℚ⟦X⟧)
  simp only [mul_one,j2Measure,one_mul] at Norm
  exact atom_mixture_of_quota_groups (j2KernelSeries G D v r) (j2Failures r) hr K K H hP Norm

theorem forestH_branch_split (G : SimpleGraph V) (D J : Finset V)
    (l : List V) (hl : l.Nodup) (hD : ∀ u∈l,u∈D) (hJ : D \ l.toFinset=J) (m : ℤ) :
    forestH G D m = forestH G J m +
      X*((branchDeletingDomains G D l).map (fun E => forestH G E (m-1))).sum := by
  induction l generalizing D with
  | nil =>
    simp [branchDeletingDomains] at hJ ⊢
    rw [hJ]
  | cons u l ih =>
    have hu := hD u List.mem_cons_self
    have hL : ∀ x∈l,x∈D.erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨fun e => (List.nodup_cons.mp hl).1 (e ▸ hx),hD x (List.mem_cons_of_mem _ hx)⟩
    have E : D.erase u \ l.toFinset=J := by
      rw [← hJ,List.toFinset_cons]
      ext x
      simp [Finset.mem_erase,and_assoc,and_left_comm]
    rw [forestH_delete G D hu,ih (D.erase u) (List.nodup_cons.mp hl).2 hL E]
    simp only [branchDeletingDomains,List.map_cons,List.sum_cons]
    ring

#print axioms j2_vertex_atom_mixture
#print axioms forestH_branch_split

end HTTrees.Exterior
