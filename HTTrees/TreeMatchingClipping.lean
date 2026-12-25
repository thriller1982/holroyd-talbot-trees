module

public import HTTrees.TreeMatchingCoreGraphBounds

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

theorem matching_leaf_support_sum (hG : G.IsTree) {r : ℕ} (hr : 4≤r)
    (hm : IsAdmissible G Finset.univ (2*(r:ℤ))) {s y : V} (hy : LeafAt G y s) :
    c1D G r s+c1E G r s≤c1T G r := by
  let J := outsideClosed G Finset.univ s
  let L := outsideClosed G Finset.univ y
  have P := c1P_pos hG.isAcyclic (by omega : 0<r) hm
  have sd : J⊆L := by
    intro w hw
    obtain ⟨_,hws,hw⟩ := mem_outsideClosed.mp hw
    refine mem_outsideClosed.mpr ⟨Finset.mem_univ _,fun h => hw (h.symm ▸ hy.1.symm),?_⟩
    exact fun e => hws (hy.2 w e)
  have Jm : IsAdmissible G J ((2*r-1 : ℕ):ℤ) := by
    rw [show ((2*r-1 : ℕ):ℤ)=2*(r:ℤ)-1 by omega]
    exact hm.outsideClosed (Finset.mem_univ s)
  have Lm : IsAdmissible G L ((2*r-1 : ℕ):ℤ) := by
    rw [show ((2*r-1 : ℕ):ℤ)=2*(r:ℤ)-1 by omega]
    exact hm.outsideClosed (Finset.mem_univ y)
  have H := domainMoment_mono hG.isAcyclic sd (M:=2*r-1) (k:=r-1) (by omega) Jm Lm coeffNN_X
  rw [← vertexMomentL_eq_domainMoment G Finset.univ s (by omega),
    ← vertexMomentL_eq_domainMoment G Finset.univ y (by omega)] at H
  have F := div_le_div_of_nonneg_right H P.le
  change c1D G r s≤c1D G r y at F
  linarith only [F,c1_leaf_d_second P hy]

/-- If every possible capped neighbor leaves enough *unclipped* mass
on the rest of the closed star, lifting only the center suffices.
This packages the second-range clipping argument for use with M7. -/
theorem matching_clipping_no_foreign_cap (hG : G.IsTree) (root : V) {K : ℕ}
    (hm : MinRankOn G Finset.univ K) (A : V → ℚ) {B : ℚ}
    (hB : 0<B) (hA : ∀ v,0≤A v)
    (hClosed : ∀ v,B≤∑ u∈clipClosed G v,A u)
    (hRest : ∀ v j, G.Adj v j → B/2≤A j →
      B/2≤∑ u∈(clipClosed G v).erase j,A u) :
    (K:ℚ)*B≤∑ v,A v := by
  classical
  let m := B/2
  have BE : 2*m=B := by dsimp [m]; ring
  have T := tree_C1_clipping_bound hG root hm A (m:=m) (by dsimp [m]; positivity) hA
    (by simpa only [BE] using hClosed) (by
      intro v j hbad adj hj w hjw hwv
      exfalso
      have jmem : j∈clipClosed G v := mem_clipClosed.mpr (Or.inr adj)
      have restDiff (u : V) (hu : u∈(clipClosed G v).erase j) : A u<m := by
        by_contra! h
        have L := Finset.single_le_sum (f:=fun u => min (A u) m)
          (s:=(clipClosed G v).erase j) (fun u _ => le_min (hA u) (by dsimp [m]; linarith)) hu
        rw [min_eq_right h] at L
        have C := Finset.sum_erase_add (clipClosed G v) (fun u => min (A u) m) jmem
        rw [min_eq_right hj] at C
        linarith only [L,C,hbad]
      have S : ∑ u∈(clipClosed G v).erase j,min (A u) m=
          ∑ u∈(clipClosed G v).erase j,A u := Finset.sum_congr rfl fun u hu => min_eq_left (restDiff u hu).le
      have C := Finset.sum_erase_add (clipClosed G v) (fun u => min (A u) m) jmem
      rw [min_eq_right hj,S] at C
      have R := hRest v j adj hj
      change m≤∑ u∈(clipClosed G v).erase j,A u at R
      linarith only [C,hbad,R])
  exact BE ▸ T

theorem matching_reservation_preserves_floor {d e A δ k g : ℚ}
    (hD : 0≤d) (hE : 0≤e) (hA : d≤A) (hA' : e/templateR≤A)
    (hδ : 0≤δ) (hk : 0≤k) (hg : 0≤g) :
    let z := min (k*g) (max (A-e-(1-templateR)*δ) 0)
    let W := A-z
    e+(1-templateR)*min d δ≤W ∧ 0≤z ∧ z≤k*g := by
  dsimp only
  have rp : 0<templateR := by norm_num [templateR]
  have r1 : 0≤1-templateR := by norm_num [templateR]
  have V := (div_le_iff₀ rp).mp hA'
  have T : (1-templateR)*d≤A-e := by
    have H := mul_le_mul_of_nonneg_left hA r1
    nlinarith only [H,V]
  constructor
  · by_cases S : 0≤A-e-(1-templateR)*δ
    · have R := min_le_right (k*g) (max (A-e-(1-templateR)*δ) 0)
      rw [max_eq_left S] at R ⊢
      have J := mul_le_mul_of_nonneg_left (min_le_right d δ) r1
      linarith only [R,J]
    · rw [max_eq_right (by linarith),min_eq_right (mul_nonneg hk hg),sub_zero]
      have J := mul_le_mul_of_nonneg_left (min_le_left d δ) r1
      linarith only [J,T]
  · exact ⟨le_min (mul_nonneg hk hg) (le_max_right _ _),min_le_left _ _⟩

#print axioms matching_leaf_support_sum
#print axioms matching_clipping_no_foreign_cap
#print axioms matching_reservation_preserves_floor

end HTTrees.Exterior
