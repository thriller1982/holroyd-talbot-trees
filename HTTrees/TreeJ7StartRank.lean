module

public import HTTrees.TreeSecondStartAssemble
public import HTTrees.ExteriorDiagonalRank
public import HTTrees.TreeJ7PathCoordinates

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic ExactCover PowerSeries
open scoped PowerSeries

/-- The uniform .8 bound at the initial second covector. It needs only
the rank dominance of the first start, not a prescribed normalization
of the second covector's nonzero entries. -/
theorem tree_j7_second_start_rank {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (r22 : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : c1ScalarRowReplay (min r 160)=true) (root : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hBad : (maxStar G r:ℚ)<F.card)
    {p q x y p' q' x' y' : Fin n}
    (e : SupportEdge G Finset.univ p q x y) (e' : SupportEdge G Finset.univ p' q' x' y')
    (dis : Disjoint ({p,q,x,y}:Finset (Fin n)) {p',q',x',y'})
    (a b : Fin n→ℚ) (ax : a x≠0) (ay : a y≠0)
    (mxx : minor a b x x'≠0) (myx : minor a b y x'≠0)
    (mxy : minor a b x y'≠0) (myy : minor a b y y'≠0)
    (hStart : (familyContractionRank F a:ℚ)≤(489/1000)*c1P G r)
    (hMax : familyContractionRank F b≤familyContractionRank F a) :
    (Module.finrank ℚ (((faceSpan F).map (contraction a)).map (contraction b)):ℚ)/c1P G r≤
      (8/10)*c1T G r := by
  obtain ⟨hr,a0,_,q0,q1,_,_,_⟩ :=
    tree_large_counterexample_window hG r22 hm hReplay root hF hI hBad
  have Hm : IsAdmissible G Finset.univ (2*r:ℤ) := by
    change MinRankOn G Finset.univ (2*(r:ℤ)).toNat
    simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
  have PP := c1P_pos hG.isAcyclic (by omega : 0<r) Hm
  have Hrange : InRange G r := ⟨by omega,fun A hA=>hm A (maximalIn_univ_iff.mpr hA)⟩
  have hn := IsTree_four_mul_le_card hG Hrange
  have hD : F⊆degreeFaces G Finset.univ r := fun A h => mem_degreeFaces.mpr
    ⟨Finset.subset_univ _,(hF A h).2,(hF A h).1⟩
  have pa : (362/1000)*c1P G r≤momentL G Finset.univ r (X^2) := by
    apply (le_div_iff₀ PP).mp
    rw [pow_two]
    exact a0.le
  have pd : (774/1000)*c1P G r≤(F.card:ℚ) :=
    ((lt_div_iff₀ PP).mp (q0.trans_le q1)).le.trans hBad.le
  have hx : (familyContractionRank F a:ℚ)≤(49/100)*c1P G r :=
    hStart.trans (mul_le_mul_of_nonneg_right (by norm_num) PP.le)
  have H := second_start_cap_of_pairs hG.isAcyclic hr hm hn hD hI e e' dis a b ax ay
    mxx myx mxy myy PP.le pa pd hx hMax
  simpa only [c1P,c1T,pow_two,mul_div_assoc] using div_le_div_of_nonneg_right H PP.le

/-- Arbitrary nonzero values on a fixed support have the same first
contraction rank. In particular either of the two start cases gives
the required dominance when its comparison covector does. -/
theorem restrict_second_rank_le_of_support {n : ℕ} (F : Finset (Finset (Fin n)))
    (C : Finset (Fin n)) (a b : Fin n→ℚ)
    (hb : ∀ x∈C, b x≠0) (hC : familyContractionRank F (supportCovector C)≤familyContractionRank F a) :
    familyContractionRank F (restrictCovector C b)≤familyContractionRank F a := by
  have E := contraction_rank_same_support F (restrictCovector C b) (supportCovector C)
    (fun x => by by_cases h : x∈C <;> simp [restrictCovector,supportCovector,h,hb])
  exact E.trans_le hC

#print axioms tree_j7_second_start_rank
#print axioms restrict_second_rank_le_of_support

end HTTrees.Exterior
