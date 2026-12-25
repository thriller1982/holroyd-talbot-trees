module

public import HTTrees.TreeJ2JumpGraph
public import HTTrees.TreeSupportRankMono

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation

/-- The ordered support path reaches the closed first-contraction band
if each large jump supplies the protected-domain raw cut data. -/
theorem first_contraction_hits_band_of_profiles {n k : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hk : 60≤k) (hm : MinRankOn G Finset.univ (2*k+4))
    (hReplay : c1ScalarRowReplay (min (k+2) 160)=true) (root : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G (k+2) F) (hI : Intersecting F)
    (hSM : (maxStar G (k+2):ℚ)<F.card)
    (S : Finset (Fin n)) (l : List (Fin n)) (hCover : S∪l.toFinset=Finset.univ)
    (hStart : (familyContractionRank F (supportCovector S):ℚ)≤(489/1000)*c1P G (k+2))
    (hEnd : (43/100)*c1P G (k+2)≤(familyContractionRank F (supportCovector Finset.univ):ℚ))
    (prof : ∀ i : Fin l.length,
      let C := S∪(l.take i).toFinset
      let v := l[i]
      v∉C → (familyContractionRank F (supportCovector C):ℚ)≤(43/100)*c1P G (k+2) →
      (489/1000)*c1P G (k+2)≤(familyContractionRank F (supportCovector (insert v C)):ℚ) →
      J2RawProfile hG F v (supportCovector C) k)
    (T : GridCover (Fin (.j2 : System).ncut) Witness)
    (hT : T.valid (certificateCheck .j2 0 atomColumns) (orderRequired .j2) (unitGrid .j2)) :
    ∃ (i : ℕ), i≤l.length ∧
      (43/100)*c1P G (k+2)≤(familyContractionRank F (supportCovector (S∪(l.take i).toFinset)):ℚ) ∧
      (familyContractionRank F (supportCovector (S∪(l.take i).toFinset)):ℚ)≤(489/1000)*c1P G (k+2) := by
  have Hm : IsAdmissible G Finset.univ (2*((k+2:ℕ):ℤ)) := by
    change MinRankOn G Finset.univ (2*((k+2:ℕ):ℤ)).toNat
    simpa only [show (2*((k+2:ℕ):ℤ)).toNat=2*k+4 by omega] using hm
  have PP := c1P_pos hG.isAcyclic (by omega : 0<k+2) Hm
  have H : (43/100)*c1P G (k+2)≤(489/1000)*c1P G (k+2) :=
    mul_le_mul_of_nonneg_right (by norm_num) PP.le
  apply support_path_hits_band F S l hCover H hStart hEnd
  intro i hi
  let C := S∪(l.take i).toFinset
  let v := l[i]
  change (familyContractionRank F (supportCovector (insert v C)):ℚ)≤(489/1000)*c1P G (k+2)
  by_cases hv : v∈C
  · rw [Finset.insert_eq_of_mem hv]
    exact hi.le.trans H
  · by_contra! h
    exact tree_j2_jump_excluded_of_cover hG hk hm hReplay root hF hI hSM C v hv hi.le h.le
      (prof i hv hi.le h.le) T hT

#print axioms first_contraction_hits_band_of_profiles

end HTTrees.Exterior
