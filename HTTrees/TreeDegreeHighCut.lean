module

public import HTTrees.TreeSingleVertexNumerical

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

/-- S1–S3 applied to the actual high cut, not just to a large raw degree. -/
theorem degree_high_atomic_excluded {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {v : Fin n} {r : ℕ} (hr : 5≤r) (hm : MinRankOn G Finset.univ (2*r))
    {s : ℚ} (hs : 2/3≤s) (hs' : s≤1) :
    let P := momentL G Finset.univ r X
    let a := momentL G Finset.univ r (X*X)/P
    let Q := (maxStar G r : ℚ)/P
    a≤38766/100000 →
    (a<32/100 → 1/(1+(32/100)+1/27)≤Q) →
    (32/100≤a → 1-(1/2-a)/(61234/100000)+53/(100*r)≤Q) →
    atomicQuotaMass (forestH G (outsideClosed G Finset.univ v) (2*(r:ℤ)-1)) (r-1) r s+
      atomicQuotaMass (forestH G (Finset.univ.erase v) (2*(r:ℤ)-1)) r (r-1) (1-s)≤
      (maxStar G r:ℚ) := by
  let D : Finset (Fin n) := Finset.univ
  let J := outsideClosed G D v
  let H := D.erase v
  have hv : v∈D := Finset.mem_univ v
  let P := momentL G D r X
  let a := momentL G D r (X*X)/P
  let Q := (maxStar G r : ℚ)/P
  change a≤38766/100000 → _ → _ → _
  intro ha hq0 hq1
  have hA : IsAdmissible G D (2*(r : ℤ)) := by
    intro S hS
    exact (show (2*(r : ℤ)).toNat=2*r by omega).symm ▸ hm S hS
  have Ppos : 0<P := (show (0:ℚ)<((2*r-1).choose (r-1) : ℚ) by
    exact_mod_cast Nat.choose_pos (show r-1≤2*r-1 by omega)).trans_le
      (forestNormalization_ge_choose hG (by omega) hA)
  have Hv : vertexMomentL G D v r 1=coeff (r-1)
      (independenceSeries G J (X : ℚ⟦X⟧)) := by
    rw [vertexMomentL,map_one,mul_one,← show r-1+1=r by omega,coeff_succ_X_mul,Nat.add_sub_cancel]
  have HvQ : vertexMomentL G D v r 1≤(maxStar G r : ℚ) := by
    rw [Hv]
    have E := link_coeff_le_maxStar G D v (r-1)
    rwa [show r-1+1=r by omega] at E
  have hJ : CoeffNN (forestH G J (2*(r:ℤ)-1)) := coeffNN_forestH hG (hA.outsideClosed hv)
  have hH : CoeffNN (forestH G H (2*(r:ℤ)-1)) := coeffNN_forestH hG (hA.erase v)
  obtain ⟨d,hd',h⟩ := single_cut_alternating_bound
    (forestH G J (2*(r:ℤ)-1)) (forestH G H (2*(r:ℤ)-1)) (r-1)
    (fun i _ => hJ i) (fun i _ => hH i) hs hs'
  rw [show r-1+1=r by omega] at h
  by_cases hd0 : d=0
  · subst d
    apply h.trans
    rw [singleAltBound,quotaWeight,show r-1+(r-1+1)=2*r-1 by omega]
    rw [vertexMomentL_eq_phi G D v (by omega),one_mul,
      show ((2*r-1 : ℕ) : ℤ)=2*(r:ℤ)-1 by omega] at HvQ
    exact HvQ
  have hd : 1≤d := by omega
  have R := singleAltBound_large_rank_affine (forestH G J (2*(r : ℤ)-1))
    (forestH G H (2*(r : ℤ)-1)) r d hr hd hd' (coeffNN_forestH hG (hA.outsideClosed hv))
    (vertexDifference_coeffNN hG hv hA)
  have L (f : ℚ⟦X⟧) : vertexMomentL G D v r f=
      phi (r-1) (2*r-1) (f*forestH G J (2*(r : ℤ)-1)) := by
    rw [vertexMomentL_eq_phi G D v (by omega),show ((2*r-1 : ℕ) : ℤ)=2*(r : ℤ)-1 by omega]
  have Z := momentL_vertex_decompose (G:=G) hv (by omega : 0<r) (X : ℚ⟦X⟧)
  rw [L X] at Z
  change _ = phi (r-1) (2*r-2) (X*(forestH G H (2*(r : ℤ)-1)-forestH G J (2*(r : ℤ)-1))) + _ at Z
  have L1 := L 1
  rw [one_mul] at L1
  rw [← Z,← L1] at R
  have rpos : (0 : ℚ)<r := by positivity
  have r5 : (5 : ℚ)≤r := by exact_mod_cast hr
  have ucap : 1/(r : ℚ)≤1/5 := (div_le_div_iff₀ rpos (by norm_num)).mpr (by simpa using r5)
  have U := single_vertex_S3 (a:=a) (Q:=Q) (u:=1/r) ha (by positivity) ucap hq0
    (by
      intro A
      have E := hq1 A
      rw [show (53/100 : ℚ)*(1/(r : ℚ))=53/(100*r) by ring]
      exact E)
  have U' := (div_le_iff₀ Ppos).mp (show (145/100)*momentL G D r (X*X)/P≤
      (6996875/10000000-(34/100)*(1/(r : ℚ)))*Q from by
    rw [mul_div_assoc]
    exact U)
  rw [show Q=(maxStar G r : ℚ)/P from rfl,← mul_div_assoc,div_mul_cancel₀ _ (ne_of_gt Ppos)] at U'
  have E := mul_le_mul_of_nonneg_left HvQ (show 0≤(3003125/10000000+(34/100)/(r : ℚ)) by positivity)
  have Ueq : (34/100 : ℚ)*(1/r)=(34/100)/(r : ℚ) := by ring
  rw [Ueq] at U'
  linarith only [h,R,E,U']

#print axioms degree_high_atomic_excluded

end HTTrees.Exterior
