module

public import HTTrees.TreeJ7OrdinaryPath
public import HTTrees.TreeJ7ExceptionalJump

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation ExactCover

/-- In the short first-support case the second path starts on the
third pair, adds the exceptional leaf v, and then follows an ordinary
tail. The omitted opposite leaf y may have coefficient zero. -/
theorem tree_j7_exceptional_path_below {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (r22 : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : c1ScalarRowReplay (min r 160)=true) (root : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hSM : (maxStar G r:ℚ)<F.card)
    {p q v y p' q' x' y' : Fin n}
    (e : SupportEdge G Finset.univ p q v y) (e' : SupportEdge G Finset.univ p' q' x' y')
    (dis : Disjoint ({p,q,v,y}:Finset (Fin n)) {p',q',x',y'})
    (lv : LeafAt G v p) (ly : LeafAt G y q)
    {S₀ : Finset (Fin n)} (hS : S₀⊆outsideClosed G Finset.univ v) (hyS : y∈S₀) (hIS : Independent G S₀)
    (α b : Fin n→ℚ)
    (av : α v≠0) (ay : α y≠0)
    (aOff : ∀ x, x≠v → x∉S₀ → α x=0) (aOn : ∀ x∈S₀, α x≠0)
    (ap' : α p'=0) (ax' : α x'=0) (ay' : α y'=0)
    (bx' : b x'≠0) (by' : b y'≠0) (by₀ : b y=0)
    (i : Fin 6) (T : GridCover (Fin (.j7 : System).ncut) Witness)
    (hT : T.valid (certificateCheck .j7 i.val atomColumns) (orderRequired .j7) (unitGrid .j7)) :
    let P := c1P G r
    let a := c1T G r
    let S := (faceSpan (K:=ℚ) F).map (contraction α)
    let row := j4[i.val]?.getD (0,0,0,0)
    (row.1:ℚ)/1000≤(Module.finrank ℚ S:ℚ)/P →
    (Module.finrank ℚ S:ℚ)/P≤(row.2.1:ℚ)/1000 →
    (Module.finrank ℚ (S.map (contraction (restrictCovector {x',y'} b))):ℚ)/P≤(8/10)*a →
    (Module.finrank ℚ (S.map (contraction b)):ℚ)/P<((row.2.2.1:ℚ)/1000)*a := by
  intro P a S row hL hU hStart
  classical
  let D : Finset (Fin n) := {x',y'}
  let β := restrictCovector D b
  let D' := insert v D
  let β' := restrictCovector D' b
  have bx : β x'=b x' := by simp [β,D,restrictCovector]
  have byy : β y'=b y' := by simp [β,D,restrictCovector]
  have bx₁ : β' x'=b x' := by simp [β',D',D,restrictCovector]
  have by₁ : β' y'=b y' := by simp [β',D',D,restrictCovector]
  have bp : β p'=0 := by
    have Hx : x'≠p' := (Finset.mem_erase.mp e'.isolated₁.1).1
    simp [β,D,restrictCovector,Hx.symm,e'.y_ne_p.symm]
  have m₁ (c : Fin n→ℚ) (hc₁ : c x'=b x') (hc₂ : c y'=b y') :
      minor α c v x'≠0 ∧ minor α c y x'≠0 ∧ minor α c v y'≠0 ∧ minor α c y y'≠0 := by
    simp [minor,hc₁,hc₂,ax',ay',av,ay,bx',by']
  have both (c : Fin n→ℚ) (hc₁ : c x'=b x') (hc₂ : c y'=b y') := by
    obtain ⟨mxx,myx,mxy,myy⟩ := m₁ c hc₁ hc₂
    exact j7_available_exactness (Or.inl e) (Or.inl e') dis α c av ay mxx myx mxy myy
  have ⟨_,a0,_,_,_,_,_,_⟩ := tree_large_counterexample_window hG r22 hm hReplay root hF hI hSM
  have ha : 0≤a := by change 0≤c1T G r; linarith only [a0]
  have below := tree_j5_initial_below hG r22 hm hReplay root hF hI hSM α β
    (both β bx byy).2.1 (both β bx byy).2.2 i ha hL hU hStart
  have after : (Module.finrank ℚ (S.map (contraction β')):ℚ)/P<((row.2.2.1:ℚ)/1000)*a := by
    by_contra! h
    by_cases H : (Module.finrank ℚ (S.map (contraction β')):ℚ)/P≤((row.2.2.2:ℚ)/1000)*a
    · exact tree_j5_no_middle_rank hG r22 hm hReplay root hF hI hSM α β'
        (both β' bx₁ by₁).2.1 (both β' bx₁ by₁).2.2 i hL hU h H
    · exact tree_j7_exceptional_no_jump hG r22 hm hReplay root hF hI hSM e e' dis lv ly hS hyS hIS
        α β β' av ay aOff aOn ap' ax' ay' bp (bx.symm ▸ bx') (byy.symm ▸ by')
        (bx₁.trans bx.symm) (by₁.trans byy.symm)
        (fun w hw=>contraction_restrict_insert_agree b w hw) i T hT hL hU below.le (lt_of_not_ge H).le
  let C : Finset (Fin n) := {v,y,x',y'}
  have E : restrictCovector C b=β' := by
    funext z
    by_cases h : z=y
    · subst z; simp [restrictCovector,by₀,C,β']
    · simp [C,β',D',D,restrictCovector,h]
  obtain ⟨mxx,myx,mxy,myy⟩ := m₁ b rfl rfl
  apply tree_j7_ordinary_path_from_below hG r22 hm hReplay root hF hI hSM e e' dis
    α b av ay mxx myx mxy myy C (by exact Finset.Subset.rfl) i T hT hL hU
  rw [E]
  exact after

#print axioms tree_j7_exceptional_path_below

end HTTrees.Exterior
