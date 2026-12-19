module

public import HTTrees.TreeSmallNearTransition
public import HTTrees.ExteriorAtomicPostorder

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

theorem numeratorNormalize_coeff_congr_prefix {P Q : ℚ⟦X⟧} {i : ℕ}
    (h : ∀ j ≤ i,coeff j P=coeff j Q) (m : ℕ) :
    coeff i (numeratorNormalize m P)=coeff i (numeratorNormalize m Q) := by
  rw [numeratorNormalize,numeratorNormalize,coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [ratioSubstQ_coeff_congr_prefix p.2 (fun j hj => h j (by
    have := Finset.mem_antidiagonal.mp hp
    omega))]

theorem ExteriorAmbient.forestKernel_normalization_coeff_of_exact
    (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (a : Fin n→ℚ) (m i : ℕ)
    (hex : ∀ j < i, ExactAt (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x)))
      (degreeSpace G D j) (degreeSpace G D (j+1))) :
    coeff i ((ExteriorAmbient.forestKernel G D a).normalization m)=
      coeff i (forestH G D ((m+1 : ℕ) : ℤ)) := by
  rw [ExteriorAmbient.forestKernel_normalization,← numeratorNormalize_ratSeries,
    ← numeratorNormalize_independence,← numeratorNormalize_geom_neg_mul]
  apply numeratorNormalize_coeff_congr_prefix _ m
  rw [ratSeries_exterior_cycle_defect]
  apply coeff_mul_congr_prefix
  intro j hj
  rw [map_add]
  cases j with
  | zero => rw [coeff_zero_X_mul,add_zero]
  | succ j => rw [coeff_succ_X_mul,coeff_ratSeries_homology_eq_zero (hex j (by omega)),add_zero]

theorem tree_small_postorder_link_coefficients {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {k : ℕ} (hk : 2≤k) (hk' : k≤19) (hn : 4*(k+2)≤n)
    (hm : IsAdmissible G Finset.univ (2*((k+2 : ℕ) : ℤ))) (v : Fin n)
    (hY : (45/100:ℚ)≤vertexMomentL G Finset.univ v (k+2) 1/momentL G Finset.univ (k+2) X)
    (a : Fin n→ℚ)
    (hexJ : ∀ i≤k+1, ExactAt (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x)))
      (degreeSpace G (outsideClosed G Finset.univ v) i) (degreeSpace G (outsideClosed G Finset.univ v) (i+1))) :
    let A := ExteriorAmbient.forestKernel G (outsideClosed G Finset.univ v) a
    1≤coeff 1 (A.normalization (2*k+2)) ∧ coeff 1 (A.normalization (2*k+2))≤coeff 2 (A.normalization (2*k+2)) ∧
      (k=2 → 4≤coeff 1 (A.normalization (2*k+2))) := by
  let J := outsideClosed G Finset.univ v
  have E (i : ℕ) (hi : i≤2) : coeff i ((ExteriorAmbient.forestKernel G J a).normalization (2*k+2))=
      coeff i (forestH G J ((2*(k+2)-1 : ℕ) : ℤ)) := by
    rw [ExteriorAmbient.forestKernel_normalization_coeff_of_exact G J a _ _ (fun j hj => hexJ j (by omega)),
      show 2*k+2+1=2*(k+2)-1 by omega]
  dsimp only
  rw [E 1 (by decide),E 2 (by decide)]
  by_cases k2 : k=2
  · subst k
    have R := tree_rankFour_link_forest_coeff_order hG (by simpa only [Fintype.card_fin] using hn) hm v hY
    exact ⟨le_trans (by norm_num) R.1,R.2,fun _ => R.1⟩
  · have R := tree_large_star_link_forest_coeff_order (r:=k+2) hG (by omega) (by omega)
      (by simpa only [Fintype.card_fin] using hn) hm v hY
    exact ⟨R.1,R.2,fun q => (k2 q).elim⟩

theorem tree_small_postorder_delete_coefficients {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {k : ℕ} (hk : 2≤k) (hn : 4*(k+2)≤n) (v : Fin n) (a : Fin n→ℚ)
    (hexH : ∀ i≤k+1, ExactAt (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x)))
      (degreeSpace G (Finset.univ.erase v) i) (degreeSpace G (Finset.univ.erase v) (i+1))) :
    let B := ExteriorAmbient.forestKernel G (Finset.univ.erase v) a
    let J := if k=2 then 2 else 3
    1≤coeff 1 (B.normalization (2*k+2)) ∧
      ∀ i, i+1<J → coeff (i+1) (B.normalization (2*k+2))≤coeff (i+1+1) (B.normalization (2*k+2)) := by
  let D := (Finset.univ : Finset (Fin n)).erase v
  let B := ExteriorAmbient.forestKernel G D a
  let J := if k=2 then 2 else 3
  have R := tree_delete_forest_coeff_order (r:=k+2) hG (by omega)
    (by simpa only [Fintype.card_fin] using hn) v
  have E (i : ℕ) (hi : i≤3) :
      coeff i (B.normalization (2*k+2))=coeff i (forestH G D ((2*(k+2)-1 : ℕ) : ℤ)) := by
    rw [ExteriorAmbient.forestKernel_normalization_coeff_of_exact G D a _ _ (fun j hj => hexH j (by omega)),
      show 2*k+2+1=2*(k+2)-1 by omega]
  refine ⟨by rw [E 1 (by decide)]; exact R.1.1,?_⟩
  intro i hi
  change i+1<J at hi
  have i2 : i≤1 := by dsimp [J] at hi; split at hi <;> omega
  rw [E _ (by omega),E _ (by omega)]
  rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
  · exact R.1.2
  · have h : k≠2 := by intro h; simp [J,h] at hi
    exact R.2 (by omega)

#print axioms tree_small_postorder_link_coefficients
#print axioms tree_small_postorder_delete_coefficients

end HTTrees.Exterior
