module

public import HTTrees.TreeJ7ExceptionalPath
public import HTTrees.TreeJ7StartRank
public import HTTrees.TreeJ7ShortSupport
public import HTTrees.TreeJ7CovectorShift

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation ExactCover

/-- In the short-support ordering use the third pair for the start.
Omitting the opposite first leaf is harmless by a covector shift,
and does not change the third pair's two coefficients. -/
theorem tree_j7_exceptional_endpoint {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (r22 : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : c1ScalarRowReplay (min r 160)=true) (root : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hSM : (maxStar G r:ℚ)<F.card)
    {p q x y p' q' x' y' p₃ q₃ x₃ y₃ : Fin n}
    (e : SupportEdge G Finset.univ p q x y) (e₃ : SupportEdge G Finset.univ p₃ q₃ x₃ y₃)
    (dis13 : Disjoint ({p,q,x,y}:Finset (Fin n)) {p₃,q₃,x₃,y₃})
    (dis23 : Disjoint ({p',q',x',y'}:Finset (Fin n)) {p₃,q₃,x₃,y₃})
    (lx : LeafAt G x p) (ly : LeafAt G y q) (lx' : LeafAt G x' p')
    (C : Finset (Fin n)) (hC : ({x,y}:Finset (Fin n))⊆C) (hShort : C⊆{x,y,x'})
    (b : Fin n→ℚ) (bx₃ : b x₃≠0) (by₃ : b y₃≠0)
    (i : Fin 6) (T : GridCover (Fin (.j7 : System).ncut) Witness)
    (hT : T.valid (certificateCheck .j7 i.val atomColumns) (orderRequired .j7) (unitGrid .j7)) :
    let α : Fin n→ℚ := supportCovector C
    let U := faceSpan (K:=ℚ) F
    let S := U.map (contraction α)
    let row := j4[i.val]?.getD (0,0,0,0)
    let P := c1P G r
    let a := c1T G r
    familyContractionRank F (supportCovector {x₃,y₃})≤familyContractionRank F α →
    (familyContractionRank F α:ℚ)≤(489/1000)*P →
    (row.1:ℚ)/1000≤(Module.finrank ℚ S:ℚ)/P →
    (Module.finrank ℚ S:ℚ)/P≤(row.2.1:ℚ)/1000 →
    (Module.finrank ℚ (S.map (contraction b)):ℚ)/P<((row.2.2.1:ℚ)/1000)*a := by
  intro α U S row P a hMax hRank hL hU
  have Hrange : InRange G r := ⟨by omega,fun A hA=>hm A (maximalIn_univ_iff.mpr hA)⟩
  have hN : 4*r≤n := by simpa using IsTree_four_mul_le_card hG Hrange
  have hn : 3≤n := by omega
  obtain ⟨hS,hyS,hIS,aOff⟩ := j7_short_support_geometry hG hn e lx ly lx' hC hShort
  have non (z : Fin n) (hz : z∈C) : α z≠0 := by simp [α,supportCovector,hz]
  have zero3 (z : Fin n) (hz : z∈({p₃,q₃,x₃,y₃}:Finset (Fin n))) : α z=0 := by
    have H : z∉C := by
      intro hc
      have hh := hShort hc
      simp only [Finset.mem_insert,Finset.mem_singleton] at hh
      rcases hh with rfl|rfl|rfl
      · exact Finset.disjoint_left.mp dis13 (by simp) hz
      · exact Finset.disjoint_left.mp dis13 (by simp) hz
      · exact Finset.disjoint_left.mp dis23 (by simp) hz
    simp [α,supportCovector,H]
  have ax := non x (hC (by simp))
  have ay := non y (hC (by simp))
  obtain ⟨b₁,by₀,he,bEq⟩ := second_image_omit_coordinate U α b y ay
  have hx₃ : b₁ x₃≠0 := by rwa [he _ (zero3 _ (by simp))]
  have hy₃ : b₁ y₃≠0 := by rwa [he _ (zero3 _ (by simp))]
  let β := restrictCovector {x₃,y₃} b₁
  have bx : β x₃≠0 := by simpa [β,restrictCovector] using hx₃
  have byy : β y₃≠0 := by simpa [β,restrictCovector] using hy₃
  have awal := tree_j7_second_start_rank hG r22 hm hReplay root hF hI hSM e e₃ dis13 α β ax ay
    (by simp [minor,zero3 x₃ (by simp),ax,bx]) (by simp [minor,zero3 x₃ (by simp),ay,bx])
    (by simp [minor,zero3 y₃ (by simp),ax,byy]) (by simp [minor,zero3 y₃ (by simp),ay,byy])
    hRank (restrict_second_rank_le_of_support F {x₃,y₃} α b₁ (by
      intro u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl|rfl <;> assumption) hMax)
  have H := tree_j7_exceptional_path_below hG r22 hm hReplay root hF hI hSM e e₃ dis13 lx ly hS hyS hIS
    α b₁ ax ay aOff (fun z hz=>non z (Finset.mem_of_mem_erase hz)) (zero3 p₃ (by simp)) (zero3 x₃ (by simp))
    (zero3 y₃ (by simp)) hx₃ hy₃ by₀ i T hT hL hU awal
  change (Module.finrank ℚ (S.map (contraction b₁)):ℚ)/P<_ at H
  change (U.map (contraction α)).map (contraction b₁)=_ at bEq
  change S.map (contraction b₁)=S.map (contraction b) at bEq
  rw [bEq] at H
  exact H

#print axioms tree_j7_exceptional_endpoint

end HTTrees.Exterior
