module

public import HTTrees.TreeJ2Path
public import HTTrees.TreeJ2ProtectedJump
public import HTTrees.TreeFullRankLower

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation ExactCover

/-- A compressed protected pair reaches the closed first-contraction band,
provided the numerical J2 cover is verified. The path attempts the second
protected leaves before all other vertices. -/
theorem protected_first_path_prefix {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.IsTree) (hk : 60≤k) (hm : MinRankOn G Finset.univ (2*k+4))
    (hReplay : c1ScalarRowReplay (min (k+2) 160)=true) (root : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G (k+2) F) (hI : Intersecting F)
    (hSM : (maxStar G (k+2):ℚ)<F.card)
    {p q x y : Fin n} (e : SupportEdge G Finset.univ p q x y) (sx : LeafStable F p x) (sy : LeafStable F q y)
    (x' y' : Fin n)
    (hStart : (familyContractionRank F (supportCovector {x,y}):ℚ)<(486/1000)*c1P G (k+2))
    (hEnd : (43/100)*c1P G (k+2)≤(familyContractionRank F (supportCovector Finset.univ):ℚ))
    (T : GridCover (Fin (.j2 : System).ncut) Witness)
    (hT : T.valid (certificateCheck .j2 0 atomColumns) (orderRequired .j2) (unitGrid .j2)) :
    ∃ C : Finset (Fin n), ({x,y}:Finset (Fin n))⊆C ∧
      (({x',y'}:Finset (Fin n))⊆C ∨ C⊆{x,y,x'}) ∧
      (43/100)*c1P G (k+2)≤(familyContractionRank F (supportCovector C):ℚ) ∧
      (familyContractionRank F (supportCovector C):ℚ)≤(489/1000)*c1P G (k+2) := by
  classical
  have Hm : IsAdmissible G Finset.univ (2*((k+2:ℕ):ℤ)) := by
    change MinRankOn G Finset.univ (2*((k+2:ℕ):ℤ)).toNat
    simpa only [show (2*((k+2:ℕ):ℤ)).toNat=2*k+4 by omega] using hm
  have PP := c1P_pos hG.isAcyclic (by omega : 0<k+2) Hm
  let S : Finset (Fin n) := {x,y}
  let l := x' :: y' :: (Finset.univ : Finset (Fin n)).toList
  have hc : S∪l.toFinset=Finset.univ := by simp [l]
  have hs : (familyContractionRank F (supportCovector S):ℚ)≤(489/1000)*c1P G (k+2) :=
    hStart.le.trans (mul_le_mul_of_nonneg_right (by norm_num) PP.le)
  have prof : ∀ i : Fin l.length,
      let C := S∪(l.take i).toFinset
      let v := l[i]
      v∉C → (familyContractionRank F (supportCovector C):ℚ)≤(43/100)*c1P G (k+2) →
      (489/1000)*c1P G (k+2)≤(familyContractionRank F (supportCovector (insert v C)):ℚ) →
      J2RawProfile hG F v (supportCovector C) k := by
    intro i C v hv h0 h1
    have hx : x∈C := Finset.mem_union_left _ (by simp [S])
    have hy : y∈C := Finset.mem_union_left _ (by simp [S])
    have hj : familyContractionRank F (supportCovector C)<
        familyContractionRank F (supportCovector (insert v C)) := by
      exact_mod_cast h0.trans_lt ((mul_lt_mul_of_pos_right (by norm_num : (43/100:ℚ)<489/1000) PP).trans_le h1)
    exact protected_jump_raw_profile hG hk hm hF hI e sx sy C v hv hx hy hj

  obtain ⟨i,hi,hL,hU⟩ :=
    first_contraction_hits_band_of_profiles hG hk hm hReplay root hF hI hSM S l hc hs hEnd prof T hT
  have B : ({x',y'}:Finset (Fin n))⊆S∪(l.take i).toFinset ∨
      S∪(l.take i).toFinset⊆{x,y,x'} := by
    cases i with
    | zero =>
      right
      simp only [List.take_zero,List.toFinset_nil,Finset.union_empty,S]
      exact fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl|hz
        · simp
        · have e := Finset.mem_singleton.mp hz
          subst z
          simp
    | succ i =>
      cases i with
      | zero => right; simp [S,l,Finset.union_assoc,Finset.insert_union,Finset.singleton_union]
      | succ i => left; intro z hz; simp only [l,List.take_succ_cons,List.toFinset_cons]
                  exact Finset.mem_union_right _ (Finset.mem_insert.mp hz |>.elim
                    (fun e => e.symm ▸ Finset.mem_insert_self _ _)
                    (fun e => Finset.mem_insert_of_mem (Finset.mem_singleton.mp e ▸ Finset.mem_insert_self _ _)))
  exact ⟨S∪(l.take i).toFinset,Finset.subset_union_left,B,hL,hU⟩

#print axioms protected_first_path_prefix

end HTTrees.Exterior
