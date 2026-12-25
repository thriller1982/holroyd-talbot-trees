module

public import HTTrees.TreeJ2BoxFromRaw
public import HTTrees.TreeJ2RankAccounting
public import HTTrees.TreeJ2RawProfile

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation ExactCover PowerSeries
open scoped PowerSeries

set_option maxHeartbeats 850000 in
theorem tree_j2_jump_feasible_of_raw {n k : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hk : 60≤k) (hm : MinRankOn G Finset.univ (2*k+4))
    (hReplay : c1ScalarRowReplay (min (k+2) 160)=true) (root : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G (k+2) F) (hI : Intersecting F)
    (hSM : (maxStar G (k+2):ℚ)<F.card)
    (C : Finset (Fin n)) (v : Fin n) (hv : v∉C)
    (H₀ : (familyContractionRank F (supportCovector C):ℚ)≤(43/100)*c1P G (k+2))
    (H₁ : (489/1000)*c1P G (k+2)≤(familyContractionRank F (supportCovector (insert v C)):ℚ))
    (raw : J2RawProfile hG F v (supportCovector C) k) :
    ∃ cuts, (∀ j,0≤cuts j) ∧ (∀ j,cuts j≤1) ∧ relaxedFeasible .j2 0 atomColumns cuts := by
  classical
  let r := k+2
  let P := c1P G r
  let a := c1T G r
  let Y := c1Sigma G r v
  let α : Fin n→ℚ := supportCovector C
  have Er : 2*r=2*k+4 := by dsimp [r]; omega
  have hmr : MinRankOn G Finset.univ (2*r) := by rwa [Er]
  have Hr : 62≤r := by dsimp [r]; omega
  have Hm : IsAdmissible G Finset.univ (2*r:ℤ) := by
    change MinRankOn G Finset.univ (2*(r:ℤ)).toNat
    simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hmr
  have PP : 0<P := c1P_pos hG.isAcyclic (by omega) Hm
  have Hrange : InRange G r := ⟨by omega,fun A hA => hmr A (maximalIn_univ_iff.mpr hA)⟩
  have Hn := IsTree_four_mul_le_card hG Hrange
  have ⟨_,A0,A1,_,Q1,Q2,_,N⟩ :=
    tree_large_counterexample_window hG (by dsimp [r]; omega) hmr hReplay root hF hI hSM
  have AY : Y≤c1Q G r := c1Sigma_le_Q (by omega) PP v
  have Hlar : momentL G Finset.univ r 1≤5*momentL G Finset.univ r X :=
    forest_laurent_bound_five hG.isAcyclic hmr (by omega) PP.le (by linarith only [N,show (0:ℚ)≤r by positivity])
  have HF : ∀ s∈F, s∈degreeFaces G Finset.univ (k+2) :=
    fun s hs => mem_degreeFaces.mpr ⟨Finset.subset_univ _,(hF s hs).2,(hF s hs).1⟩
  have Ha : α v=0 := by simp [α,supportCovector,hv]
  obtain ⟨N0,N1,N2,N3,N4,N5⟩ := j2_rank_accounting HF v α Ha
  rw [supportCovector_add_new_coordinate hv] at N4
  let y := Module.finrank ℚ ↥(transitionY F v α)
  let w := Module.finrank ℚ ↥(transitionW F v α)
  let z := Module.finrank ℚ ↥(transitionV F v α)
  let Uₛ := transitionX₀ G Finset.univ F v α k
  let u := Module.finrank ℚ ↥Uₛ
  let x₁ := Module.finrank ℚ ↥(transitionX F v α)-u
  let u' := Module.finrank ℚ ↥(Uₛ⊔transitionV F v α : Submodule ℚ (E ℚ (Fin n)))
  let i' := Module.finrank ℚ ↥(Uₛ⊓transitionV F v α : Submodule ℚ (E ℚ (Fin n)))
  let x : Fin 4→ℚ := fun j => if j=0 then (y:ℚ)/P else if j=1 then (u:ℚ)/P
    else if j=2 then (x₁:ℚ)/P else (z:ℚ)/P
  have x0 : x 0=(y:ℚ)/P := by simp [x]
  have x1 : x 1=(u:ℚ)/P := by simp [x]
  have x2 : x 2=(x₁:ℚ)/P := by simp [x]
  have x3 : x 3=(z:ℚ)/P := by simp [x]
  have xNonneg (i) : 0≤x i := by
    by_cases A : i=0
    · rw [A,x0]; exact div_nonneg (Nat.cast_nonneg _) PP.le
    by_cases B : i=1
    · rw [B,x1]; exact div_nonneg (Nat.cast_nonneg _) PP.le
    by_cases C : i=2
    · rw [C,x2]; exact div_nonneg (Nat.cast_nonneg _) PP.le
    simp only [x,A,B,C,ite_false]
    exact div_nonneg (Nat.cast_nonneg _) PP.le
  have E0 : (F.card:ℚ)/P=x 0+x 1+x 2+x 3+(w:ℚ)/P := by
    have H : (F.card:ℚ)=(y:ℚ)+(w:ℚ)+(x₁:ℚ)+(u:ℚ)+(z:ℚ) := by exact_mod_cast N0
    rw [H,x0,x1,x2,x3]
    ring
  have E1 : x 1+x 3=(u':ℚ)/P+(i':ℚ)/P := by
    have H : (u:ℚ)+(z:ℚ)=(u':ℚ)+(i':ℚ) := by exact_mod_cast N1
    rw [x1,x3,← add_div,← add_div,H]
  have U₀ : x 0+x 1+x 2≤43/100 := by
    have N : (familyContractionRank F α:ℚ)=(y:ℚ)+(x₁:ℚ)+(u:ℚ) := by exact_mod_cast N2
    have L := (div_le_iff₀ PP).mpr H₀
    rw [N,add_div,add_div] at L
    rw [x0,x1,x2]
    linarith only [L]
  have U₁ : (489/1000:ℚ)≤x 0+x 2+(u':ℚ)/P := by
    have N : (familyContractionRank F (supportCovector (insert v C)):ℚ)=(y:ℚ)+(x₁:ℚ)+(u':ℚ) :=
      by exact_mod_cast N4
    have L := (le_div_iff₀ PP).mpr H₁
    rw [N,add_div,add_div] at L
    simpa only [x0,x2] using L
  have Deg : x 0+x 3≤41/100 := by
    have deg := tree_large_counterexample_degree_cap hG (by dsimp [r]; omega) hmr hReplay root hF hI hSM v
    rw [← coordinate_rank_faceSpan (L:=ℚ) F v,← familyContractionRank_singleton] at deg
    have C : (familyContractionRank F (supportCovector {v}):ℚ)=(y:ℚ)+(z:ℚ) := by exact_mod_cast N3
    rw [x0,x3,← add_div,← C]
    exact (div_le_iff₀ PP).mpr deg
  have xLe (j : Fin 4) : x j≤1 := by
    have J : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by have := j.isLt; omega
    rcases J with H|H|H|H
    · have E : j=0 := Fin.eq_of_val_eq H
      rw [E]
      linarith only [Deg,xNonneg 3]
    · have E : j=1 := Fin.eq_of_val_eq H
      rw [E]
      linarith only [U₀,xNonneg 0,xNonneg 2]
    · have E : j=2 := Fin.eq_of_val_eq H
      rw [E]
      linarith only [U₀,xNonneg 0,xNonneg 1]
    · have E : j=3 := Fin.eq_of_val_eq H
      rw [E]
      linarith only [Deg,xNonneg 0]
  have lowerM : max (templateQ0 a+(53/100)/(r:ℚ)) Y≤(F.card:ℚ)/P :=
    (max_le Q1 AY).trans (div_le_div_of_nonneg_right hSM.le PP.le)
  unfold J2RawProfile at raw
  dsimp only at raw
  obtain ⟨c₀,s,h,t,hc₀,hs,hh,ht,TA,WD,XU,XC,XZ,UH,IH,DH,ST,DT⟩ := raw
  let c := max c₀ (max h t)
  have hc : 0≤c ∧ c≤1 := ⟨hc₀.1.trans (le_max_left _ _),max_le hc₀.2 (max_le hh.2 ht.2)⟩
  have hcH : h≤c := (le_max_left h t).trans (le_max_right _ _)
  let cuts := j2CutVector c s h
  have cut0 (j : Fin 3) : 0≤cuts j := by
    unfold cuts j2CutVector
    split
    · exact hc.1
    · split
      · exact hs.1
      · exact hh.1
  have cut1 (j : Fin 3) : cuts j≤1 := by
    unfold cuts j2CutVector
    split
    · exact hc.2
    · split
      · exact hs.2
      · exact hh.2
  let l := branchOrderedNeighbors hG v
  have l₀ := branchOrderedNeighbors_nodup hG v
  have l₁ : ∀ u∈l,u∈Finset.univ.erase v := by
    intro u hu
    exact Finset.mem_erase.mpr ⟨(mem_branchOrderedNeighbors_iff hG v).mp hu |>.ne.symm,Finset.mem_univ _⟩
  have l₂ := erase_sdiff_branchOrderedNeighbors hG v
  have l₃ (E : Finset (Fin n)) (hE : E∈branchDeletingDomains G (Finset.univ.erase v) l) :
       IsAdmissible G E (2*k+3:ℤ) := by
    have T := branchOrderedDomains_minRank hG v hm hE
    change MinRankOn G E (2*(k:ℤ)+3).toNat
    simpa only [show (2*(k:ℤ)+3).toNat=2*k+3 by omega,show 2*k+4-1=2*k+3 by omega] using T
  have Hm' : IsAdmissible G Finset.univ (2*k+4:ℤ) := by
    have E : (2*(r:ℤ))=2*(k:ℤ)+4 := by dsimp [r]; ring
    rwa [E] at Hm
  have ε : ((2/1000000)*P)/P=2/1000000 := by field_simp [PP.ne']
  have T' : x 2+(u':ℚ)/P≤j2QuotaS G v k t/P+2/1000000 := by
    have M : (Module.finrank ℚ ↥(transitionX F v α⊔transitionV F v α):ℚ)=(x₁:ℚ)+(u':ℚ) := by
      exact_mod_cast N5
    have F := div_le_div_of_nonneg_right ST PP.le
    rwa [M,add_div,add_div,ε,← x2] at F
  have Box (B : GridBox (Fin 3)) (hb : (B.asBox 4096).Contains cuts) :
      J2BoxBounds B (j2BracketMass G Finset.univ v r) x (max (templateQ0 a+(53/100)/(r:ℚ)) Y) := by
    apply j2_box_of_raw hG.isAcyclic v hk Hm' l l₀ l₁ l₂ l₃ hc₀ hs hh ht x E1
      (E0 ▸ lowerM) U₁ PP Hlar
    · rw [x0]; exact div_le_div_of_nonneg_right TA PP.le
    · exact div_le_div_of_nonneg_right WD PP.le
    · rw [x1]; exact div_le_div_of_nonneg_right XU PP.le
    · rw [x2]; exact div_le_div_of_nonneg_right XC PP.le
    · rw [x3]; exact div_le_div_of_nonneg_right XZ PP.le
    · have F := div_le_div_of_nonneg_right UH PP.le
      rwa [add_div,ε] at F
    · exact div_le_div_of_nonneg_right IH PP.le
    · have F := div_le_div_of_nonneg_right DH PP.le
      rwa [add_div,ε] at F
    · exact T'
    · have F := div_le_div_of_nonneg_right DT PP.le
      rwa [add_div,ε] at F
    · exact hb
  refine ⟨cuts,cut0,cut1,?_⟩
  apply j2_forest_relaxed_feasible hG.isAcyclic (Finset.mem_univ _) Hr Hm hcH x xNonneg xLe PP a Y
    (by simp only [a,c1T,c1P,pow_two]) rfl A0.le A1 ?_ (AY.trans Q2.le)
    U₀ (by linarith only [U₁,show (u':ℚ)/P≤x 1+x 3 by rw [E1]; exact le_add_of_nonneg_right (div_nonneg (by positivity) PP.le)]) Deg Box
  have T := forest_third_moment_upper hG.isAcyclic (by omega) Hm (by simpa using Hn)
  simpa only [a,P,c1T,c1P,← pow_two,mul_div_assoc] using div_le_div_of_nonneg_right T PP.le

#print axioms tree_j2_jump_feasible_of_raw


theorem protected_jump_is_not_support {n : ℕ} {F : Finset (Finset (Fin n))} {C : Finset (Fin n)}
    {v p q x y : Fin n} (hv : v∉C) (hx : x∈C) (hy : y∈C)
    (sx : LeafStable F p x) (sy : LeafStable F q y)
    (H : familyContractionRank F (supportCovector C)<
      familyContractionRank F (supportCovector (insert v C))) :
    v≠p ∧ v≠q := by
  constructor
  · intro E
    subst p
    rw [leafStable_add_support_rank hx hv sx] at H
    exact (lt_irrefl _ H)
  · intro E
    subst q
    rw [leafStable_add_support_rank hy hv sy] at H
    exact (lt_irrefl _ H)

/-- The only arithmetic dependency of the J2 jump exclusion is its
verified grid cover. The raw profile carries geometric cuts, not LP data. -/
theorem tree_j2_jump_excluded_of_cover {n k : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hk : 60≤k) (hm : MinRankOn G Finset.univ (2*k+4))
    (hReplay : c1ScalarRowReplay (min (k+2) 160)=true) (root : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G (k+2) F) (hI : Intersecting F)
    (hSM : (maxStar G (k+2):ℚ)<F.card)
    (C : Finset (Fin n)) (v : Fin n) (hv : v∉C)
    (H₀ : (familyContractionRank F (supportCovector C):ℚ)≤(43/100)*c1P G (k+2))
    (H₁ : (489/1000)*c1P G (k+2)≤(familyContractionRank F (supportCovector (insert v C)):ℚ))
    (raw : J2RawProfile hG F v (supportCovector C) k)
    (T : GridCover (Fin (.j2 : System).ncut) Witness)
    (hT : T.valid (certificateCheck .j2 0 atomColumns) (orderRequired .j2) (unitGrid .j2)) : False := by
  obtain ⟨cuts,hl,hu,H⟩ :=
    tree_j2_jump_feasible_of_raw hG hk hm hReplay root hF hI hSM C v hv H₀ H₁ raw
  exact relaxedInfeasible_of_gridCover .j2 0 atomColumns T hT hl hu H

#print axioms protected_jump_is_not_support
#print axioms tree_j2_jump_excluded_of_cover

end HTTrees.Exterior
