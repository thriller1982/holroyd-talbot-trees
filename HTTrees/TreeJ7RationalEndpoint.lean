module

public import HTTrees.TreeJ7RationalPerturbation

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation ExactCover

/-- After either protected first-covector outcome, the endpoint
bound holds for every rational second covector. -/
theorem tree_j7_rational_endpoint {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (r22 : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : c1ScalarRowReplay (min r 160)=true) (root : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hSM : (maxStar G r:ℚ)<F.card)
    {p q x y p' q' x' y' p₃ q₃ x₃ y₃ : Fin n}
    (e : SupportEdge G Finset.univ p q x y) (e' : SupportEdge G Finset.univ p' q' x' y')
    (e₃ : SupportEdge G Finset.univ p₃ q₃ x₃ y₃)
    (dis12 : Disjoint ({p,q,x,y}:Finset (Fin n)) {p',q',x',y'})
    (dis13 : Disjoint ({p,q,x,y}:Finset (Fin n)) {p₃,q₃,x₃,y₃})
    (dis23 : Disjoint ({p',q',x',y'}:Finset (Fin n)) {p₃,q₃,x₃,y₃})
    (lx : LeafAt G x p) (ly : LeafAt G y q) (lx' : LeafAt G x' p')
    (C : Finset (Fin n)) (hC : ({x,y}:Finset (Fin n))⊆C)
    (caseC : ({x',y'}:Finset (Fin n))⊆C ∨ C⊆{x,y,x'})
    (i : Fin 6) (T : GridCover (Fin (.j7 : System).ncut) Witness)
    (hT : T.valid (certificateCheck .j7 i.val atomColumns) (orderRequired .j7) (unitGrid .j7)) :
    let α : Fin n→ℚ := supportCovector C
    let S := (faceSpan (K:=ℚ) F).map (contraction α)
    let row := j4[i.val]?.getD (0,0,0,0)
    let P := c1P G r
    let a := c1T G r
    familyContractionRank F (supportCovector {x₃,y₃})≤familyContractionRank F α →
    (familyContractionRank F α:ℚ)≤(489/1000)*P →
    (row.1:ℚ)/1000≤(Module.finrank ℚ S:ℚ)/P →
    (Module.finrank ℚ S:ℚ)/P≤(row.2.1:ℚ)/1000 →
    ∀ b : Fin n→ℚ,
      (Module.finrank ℚ (S.map (contraction b)):ℚ)/P<((row.2.2.1:ℚ)/1000)*a := by
  intro α S row P a hMax hRank hL hU b
  classical
  have Hm : IsAdmissible G Finset.univ (2*r:ℤ) := by
    change MinRankOn G Finset.univ (2*(r:ℤ)).toNat
    simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
  have PP : 0<P := c1P_pos hG.isAcyclic (by omega) Hm
  rcases caseC with hPair|hShort
  · have allC : ({x,y,x',y'}:Finset (Fin n))⊆C := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact hC (by simp)
      · exact hC (by simp)
      · exact hPair (by simp)
      · exact hPair (by simp)
    let c : Fin n→ℚ := fun z=>if z∈({x',y'}:Finset (Fin n)) then 2 else 1
    let t : Fin 4→((Fin n→ℚ)→ₗ[ℚ]ℚ) :=
      ![covectorMinor α x x',covectorMinor α y x',covectorMinor α x y',covectorMinor α y y']
    let tests : (↑C ⊕ Fin 4)→((Fin n→ℚ)→ₗ[ℚ]ℚ) :=
      Sum.elim (fun z=>covectorEntry z.val) t
    have hc (z : Fin n) : c z≠0 := by unfold c; split <;> norm_num
    have hX : x∉({x',y'}:Finset (Fin n)) := fun h =>
      Finset.disjoint_left.mp dis12 (by simp) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have hY : y∉({x',y'}:Finset (Fin n)) := fun h =>
      Finset.disjoint_left.mp dis12 (by simp) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have hOne {z : Fin n} (hz : z∈({x,y,x',y'}:Finset (Fin n))) : α z=1 := by
      simp [α,supportCovector,allC hz]
    have Hx := hOne (z:=x) (by simp)
    have Hy := hOne (z:=y) (by simp)
    have Hx' := hOne (z:=x') (by simp)
    have Hy' := hOne (z:=y') (by simp)
    have cx : c x=1 := if_neg hX
    have cy : c y=1 := if_neg hY
    have cx' : c x'=2 := if_pos (by simp)
    have cy' : c y'=2 := if_pos (by simp)
    have good (j : ↑C ⊕ Fin 4) : tests j c≠0 := by
      rcases j with u|j
      · exact hc u.val
      · fin_cases j <;> change minor α c _ _≠0 <;>
          norm_num [minor,cx,cy,cx',cy',Hx,Hy,Hx',Hy']
    obtain ⟨b',hb',leR⟩ := contraction_perturb_beyond_tests S tests b c good
    have nz (z : Fin n) (hz : z∈C) : b' z≠0 := hb' (Sum.inl ⟨z,hz⟩)
    have U := tree_j7_ordinary_endpoint hG r22 hm hReplay root hF hI hSM e e' dis12 C allC b' nz i T hT
      (hb' (Sum.inr 0)) (hb' (Sum.inr 1)) (hb' (Sum.inr 2)) (hb' (Sum.inr 3)) hRank hL hU
    exact (div_le_div_of_nonneg_right (by exact_mod_cast leR) PP.le).trans_lt U
  · let tests : Fin 2→((Fin n→ℚ)→ₗ[ℚ]ℚ) := ![covectorEntry x₃,covectorEntry y₃]
    have good (j : Fin 2) : tests j (fun _=>1)≠0 := by fin_cases j <;> exact one_ne_zero
    obtain ⟨b',hb',leR⟩ := contraction_perturb_beyond_tests S tests b (fun _=>1) good
    have U := tree_j7_exceptional_endpoint hG r22 hm hReplay root hF hI hSM e e₃ dis13 dis23
      lx ly lx' C hC hShort b' (hb' 0) (hb' 1) i T hT hMax hRank hL hU
    exact (div_le_div_of_nonneg_right (by exact_mod_cast leR) PP.le).trans_lt U

#print axioms tree_j7_rational_endpoint

end HTTrees.Exterior
