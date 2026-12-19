module

public import HTTrees.TreeInitialPairGridProof

@[expose] public section

namespace HTTrees.Exterior

def PairAffine (f : PairPoint → ℚ) : Prop :=
  ∀ z, f z=f (0,0,0)+(f (1,0,0)-f (0,0,0))*pairB z+
    (f (0,1,0)-f (0,0,0))*pairC z+(f (0,0,1)-f (0,0,0))*pairJ z

theorem pair_affine_vertex_bound {f : PairPoint → ℚ} (hf : PairAffine f) (z : PairPoint)
    (hC : 18/100≤pairC z) (hB : pairC z≤pairB z) (hJ : pairB z≤pairJ z)
    (hU : pairJ z≤(388/1000)*(1-pairB z-pairC z))
    {c : ℚ} (h : ∀ i, f (pairVertex i) < c) : f z<c := by
  let m := max (max (f (pairVertex 0)) (f (pairVertex 1)))
    (max (f (pairVertex 2)) (f (pairVertex 3)))
  have hm : m<c := max_lt (max_lt (h 0) (h 1)) (max_lt (h 2) (h 3))
  have mh (i : Fin 4) : f (pairVertex i)≤m := by
    fin_cases i
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have E : (∑ i : Fin 4, pairBary z i * f (pairVertex i))=f z := by
    conv_lhs => arg 2; ext i; rw [hf (pairVertex i)]
    rw [pair_bary_affine,← hf z]
  have F : (∑ i : Fin 4, pairBary z i * f (pairVertex i))≤
      ∑ i : Fin 4, pairBary z i*m :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mh i) (pair_bary_nonneg z hC hB hJ hU i)
  rw [E,← Finset.sum_mul,pair_bary_sum,one_mul] at F
  exact F.trans_lt hm

theorem pair_grid_dual_affine (n : ℕ) (t d : Bool) (lam : ℚ) :
    PairAffine (fun z => pairD d (pairGridU false n) z+lam*pairGridY n t z) := by
  rcases t with _|_ <;> rcases d with _|_ <;> intro z <;> rcases z with ⟨b,c,j⟩ <;>
    by_cases h : n≤2 <;>
    simp only [pairGridY,h,Bool.false_eq_true,ite_true,ite_false,pairD,pairF,pairD0,pairA,pairL0,pairLu,pairDelta,
      pairJ,pairC,pairB] <;> ring

theorem pair_grid_last_affine (n : ℕ) (t : Bool) :
    PairAffine (fun z => pairFlast t (pairGridU true n) (pairGridV true n) z+pairC z) := by
  rcases t with _|_ <;> intro z <;> rcases z with ⟨b,c,j⟩ <;>
    simp only [pairFlast,Bool.false_eq_true,ite_true,ite_false,pairA,pairL0,pairLu,pairDelta,pairJ,pairC,pairB] <;> ring

theorem pair_grid_rows_checked {n : ℕ} (h₁ : 1≤n) (h₂ : n≤256) :
    pairGridCheck n=true ∧ pairGridLastCheck n=true := by
  have E := List.all_eq_true.mp pair_grid_check_all n (List.mem_range'_1.mpr (by omega))
  exact Bool.and_eq_true_iff.mp E

theorem pair_grid_bound {n : ℕ} (h₁ : 1≤n) (h₂ : n≤256) (t d : Bool) (z : PairPoint)
    (hC : 18/100≤pairC z) (hB : pairC z≤pairB z) (hJ : pairB z≤pairJ z)
    (hU : pairJ z≤(388/1000)*(1-pairB z-pairC z)) (hy : 0≤pairGridY n t z) :
    pairD d (pairGridU false n) z<pairGridTarget t d := by
  have h := (pair_grid_rows_checked h₁ h₂).1
  unfold pairGridCheck at h
  have X := List.all_eq_true.mp (List.all_eq_true.mp h t (by cases t <;> decide)) d
    (by cases d <;> decide)
  obtain ⟨l,L⟩ := Bool.and_eq_true_iff.mp X
  have E (i : Fin 4) :
      pairD d (pairGridU false n) (pairVertex i)+pairGridDual n t d*pairGridY n t (pairVertex i)<
        pairGridTarget t d :=
    of_decide_eq_true (List.all_eq_true.mp L i (by fin_cases i <;> decide))
  have F := pair_affine_vertex_bound (pair_grid_dual_affine n t d (pairGridDual n t d))
    z hC hB hJ hU E
  have nn : 0≤pairGridDual n t d := of_decide_eq_true l
  have W := mul_nonneg nn hy
  linarith only [F,W]

theorem pair_grid_last_bound {n : ℕ} (h₁ : 1≤n) (h₂ : n≤256) (z : PairPoint)
    (hC : 18/100≤pairC z) (hB : pairC z≤pairB z) (hJ : pairB z≤pairJ z)
    (hU : pairJ z≤(388/1000)*(1-pairB z-pairC z)) :
    pairFlast false (pairGridU true n) (pairGridV true n) z+pairC z<975/1000 ∧
    pairFlast true (pairGridU true n) (pairGridV true n) z+pairC z<905/1000 := by
  have h := (pair_grid_rows_checked h₁ h₂).2
  unfold pairGridLastCheck at h
  have E (i : Fin 4) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h i (by fin_cases i <;> decide))
  exact ⟨pair_affine_vertex_bound (pair_grid_last_affine n false) z hC hB hJ hU
    (fun i => of_decide_eq_true (E i).1),
    pair_affine_vertex_bound (pair_grid_last_affine n true) z hC hB hJ hU
    (fun i => of_decide_eq_true (E i).2)⟩

#print axioms pair_grid_bound
#print axioms pair_grid_last_bound

end HTTrees.Exterior
