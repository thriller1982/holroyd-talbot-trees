module

public import HTTrees.TreeJ7PathCoordinates
public import HTTrees.TreeJ7SecondPath

@[expose] public section

namespace HTTrees.Exterior
set_option maxHeartbeats 400000

open ForestAnalytic Section8 Separation ExactCover

/-- If the start support contains both protected pairs, every subsequent
step is ordinary. Bound the second rank at the final full covector. -/
theorem tree_j7_ordinary_path_from_below {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (r22 : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : c1ScalarRowReplay (min r 160)=true) (root : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hSM : (maxStar G r:ℚ)<F.card)
    {p q x y p' q' x' y' : Fin n}
    (e : SupportEdge G Finset.univ p q x y) (e' : SupportEdge G Finset.univ p' q' x' y')
    (dis : Disjoint ({p,q,x,y}:Finset (Fin n)) {p',q',x',y'})
    (α b : Fin n→ℚ) (ax : α x≠0) (ay : α y≠0)
    (mxx : minor α b x x'≠0) (myx : minor α b y x'≠0)
    (mxy : minor α b x y'≠0) (myy : minor α b y y'≠0)
    (C : Finset (Fin n)) (hC : ({x,y,x',y'}:Finset (Fin n))⊆C)
    (i : Fin 6) (T : GridCover (Fin (.j7 : System).ncut) Witness)
    (hT : T.valid (certificateCheck .j7 i.val atomColumns) (orderRequired .j7) (unitGrid .j7)) :
    let S := (faceSpan (K:=ℚ) F).map (contraction α)
    let row := j4[i.val]?.getD (0,0,0,0)
    let P := c1P G r
    let a := c1T G r
    (row.1:ℚ)/1000≤(Module.finrank ℚ S:ℚ)/P →
    (Module.finrank ℚ S:ℚ)/P≤(row.2.1:ℚ)/1000 →
    (Module.finrank ℚ (S.map (contraction (restrictCovector C b))):ℚ)/P<((row.2.2.1:ℚ)/1000)*a →
    (Module.finrank ℚ (S.map (contraction b)):ℚ)/P<((row.2.2.1:ℚ)/1000)*a := by
  intro S row P a hL hU hStart
  classical
  let l := ((Finset.univ : Finset (Fin n)) \ C).toList
  let cut (t : ℕ) := C∪(l.take t).toFinset
  let rank (t : ℕ) := (Module.finrank ℚ (S.map (contraction (restrictCovector (cut t) b))):ℚ)/P
  let lo := ((row.2.2.1:ℚ)/1000)*a
  let hi := ((row.2.2.2:ℚ)/1000)*a
  have Pairs (D : Finset (Fin n)) (hD : C⊆D) :
      ({x,y,x',y'}:Finset (Fin n))⊆D := hC.trans hD
  have cuts (t : ℕ) : C⊆cut t := Finset.subset_union_left
  have mex (D : Finset (Fin n)) (hD : C⊆D) {u w : Fin n}
      (hu : u∈({x,y,x',y'}:Finset (Fin n))) (hw : w∈({x,y,x',y'}:Finset (Fin n)))
      (h : minor α b u w≠0) : minor α (restrictCovector D b) u w≠0 := by
    rwa [restrictCovector_minor α b (Pairs D hD hu) (Pairs D hD hw)]
  have both (D : Finset (Fin n)) (hD : C⊆D) := j7_available_exactness
    (Or.inl e) (Or.inl e') dis α (restrictCovector D b) ax ay
    (mex D hD (by simp) (by simp) mxx) (mex D hD (by simp) (by simp) myx)
    (mex D hD (by simp) (by simp) mxy) (mex D hD (by simp) (by simp) myy)
  have ⟨_,a0,_,_,_,_,_,_⟩ := tree_large_counterexample_window hG r22 hm hReplay root hF hI hSM
  have aP : 0≤a := by change 0≤c1T G r; linarith only [a0]
  have lowHi : lo≤hi := by
    apply mul_le_mul_of_nonneg_right _ aP
    change ((j4[i.val]?.getD (0,0,0,0)).2.2.1:ℚ)/1000≤((j4[i.val]?.getD (0,0,0,0)).2.2.2:ℚ)/1000
    fin_cases i <;> decide +kernel
  have start : rank 0<lo := by
    have e0 : cut 0=C := by simp only [cut,List.take_zero,List.toFinset_nil,Finset.union_empty]
    change (Module.finrank ℚ (S.map (contraction (restrictCovector (cut 0) b))):ℚ)/P<lo
    rw [e0]
    exact hStart
  have band (t : ℕ) (_ : t≤l.length) (h0 : lo≤rank t) (h1 : rank t≤hi) : False :=
    tree_j5_no_middle_rank hG r22 hm hReplay root hF hI hSM α (restrictCovector (cut t) b)
      (both (cut t) (cuts t)).2.1 (both (cut t) (cuts t)).2.2 i hL hU h0 h1
  have jump (t : ℕ) (ht : t<l.length) (h0 : rank t<lo) (h1 : hi<rank (t+1)) : False := by
    let v := l[t]
    have hv : v∉C := (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.getElem_mem ht))).2
    have vNot {u : Fin n} (hu : u∈({x,y,x',y'}:Finset (Fin n))) : v≠u :=
      fun h=>hv (h.symm ▸ hC hu)
    have E : cut (t+1)=insert v (cut t) := by
      unfold cut
      rw [List.take_succ_eq_append_getElem ht,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.insert_empty]
      ext z
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,v]
      tauto
    let γ := restrictCovector (cut t) b
    let γ' := restrictCovector (insert v (cut t)) b
    have hγ : ∀ u∈({x,y,x',y'}:Finset (Fin n)), γ' u=γ u := by
      intro u hu
      have Hu := Pairs (cut t) (cuts t) hu
      simp [γ,γ',restrictCovector,Hu,Finset.mem_insert_of_mem Hu]
    have high : hi≤(Module.finrank ℚ (S.map (contraction γ')):ℚ)/P := by
      have I := h1.le
      change hi≤(Module.finrank ℚ (S.map (contraction (restrictCovector (cut (t+1)) b))):ℚ)/P at I
      rwa [E] at I
    have hx : x∈({x,y,x',y'}:Finset (Fin n)) := by simp
    have hy : y∈({x,y,x',y'}:Finset (Fin n)) := by simp
    have hx' : x'∈({x,y,x',y'}:Finset (Fin n)) := by simp
    have hy' : y'∈({x,y,x',y'}:Finset (Fin n)) := by simp
    have old : (Module.finrank ℚ (S.map (contraction γ)):ℚ)/P≤lo := h0.le
    exact tree_j7_ordinary_no_jump hG r22 hm hReplay root v hF hI hSM e e' dis
      (vNot hx) (vNot hy) (vNot hx') (vNot hy') α γ γ' ax ay
      (mex _ (cuts t) hx hx' mxx) (mex _ (cuts t) hy hx' myx)
      (mex _ (cuts t) hx hy' mxy) (mex _ (cuts t) hy hy' myy)
      hγ (fun w hw=>contraction_restrict_insert_agree b w hw) i T hT hL hU old high

  have End := second_path_stays_below rank l.length lowHi start band jump _ le_rfl
  have E : cut l.length=Finset.univ := by
    change C∪(l.take l.length).toFinset=Finset.univ
    rw [List.take_length]
    change C∪(((Finset.univ : Finset (Fin n)) \ C).toList.toFinset)=Finset.univ
    rw [Finset.toList_toFinset]
    ext z
    by_cases hz : z∈C <;> simp [hz]
  have Eq : restrictCovector (Finset.univ : Finset (Fin n)) b=b := by ext z; simp [restrictCovector]
  change (Module.finrank ℚ (S.map (contraction (restrictCovector (cut l.length) b))):ℚ)/P<lo at End
  rw [E,Eq] at End
  exact End

#print axioms tree_j7_ordinary_path_from_below

end HTTrees.Exterior
