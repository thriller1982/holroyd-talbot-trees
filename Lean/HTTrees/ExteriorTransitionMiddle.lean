module

public import HTTrees.ExteriorBranchCuts

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {n : ℕ}

local notation "Vₙ" => Fin n

noncomputable def transitionBranchAmbient (G : SimpleGraph Vₙ) (a : Vₙ → ℚ) (imageCase : Bool)
    (J : Finset Vₙ) : ExteriorAmbient n :=
  if imageCase then ExteriorAmbient.forestImage G J a else ExteriorAmbient.forestKernel G J a

noncomputable def transitionBranchPairs (G : SimpleGraph Vₙ) (X : Submodule ℚ (E ℚ Vₙ))
    (a : Vₙ → ℚ) (imageCase : Bool) (k : ℕ) (D : Finset Vₙ) :
    List Vₙ → List (Submodule ℚ (E ℚ Vₙ) × ExteriorAmbient n)
  | [] => []
  | u::l => (branchPiece G D u k X,transitionBranchAmbient G a imageCase (outsideClosed G D u)) ::
    transitionBranchPairs G X a imageCase k (D.erase u) l

theorem transitionBranchPairs_map_fst (G : SimpleGraph Vₙ) (X : Submodule ℚ (E ℚ Vₙ))
    (a : Vₙ → ℚ) (imageCase : Bool) (k : ℕ) (D : Finset Vₙ) (l : List Vₙ) :
    (transitionBranchPairs G X a imageCase k D l).map Prod.fst = branchPieces G X k D l := by
  induction l generalizing D with
  | nil => rfl
  | cons u l ih => simp only [transitionBranchPairs,branchPieces,List.map_cons,ih]

theorem transitionBranchPairs_map_snd (G : SimpleGraph Vₙ) (X : Submodule ℚ (E ℚ Vₙ))
    (a : Vₙ → ℚ) (imageCase : Bool) (k : ℕ) (D : Finset Vₙ) (l : List Vₙ) :
    (transitionBranchPairs G X a imageCase k D l).map Prod.snd =
      (branchDeletingDomains G D l).map (transitionBranchAmbient G a imageCase) := by
  induction l generalizing D with
  | nil => rfl
  | cons u l ih => simp only [transitionBranchPairs,branchDeletingDomains,List.map_cons,ih]

theorem transition_branch_pairs_valid (G : SimpleGraph Vₙ) {D H J : Finset Vₙ} (hDH : D⊆H)
    (X Y : Submodule ℚ (E ℚ Vₙ)) (k : ℕ) (a : Vₙ → ℚ) (imageCase : Bool)
    (l : List Vₙ)
    (hXY : WedgeZero X Y) (hY : Y≤degreeSpace G J (k+1)) (hDJ : J⊆D \ l.toFinset)
    (hX : X≤FirstImage (contraction a) (degreeSpace G H (k+2)))
    (ha : imageCase=true → ∀ u∉D, a u=0)
    (haL : imageCase=true → ∀ u∈l, a u=0)
    (hdep : ∀ F∈branchDeletingDomains G D l, (transitionBranchAmbient G a imageCase F).HasDepth (2*k+2)) :
    ∀ P∈transitionBranchPairs G X a imageCase k D l,
      P.1≤P.2.rational.piece k ∧ P.2.HasDepth (2*k+2) ∧ WedgeZero P.1 Y := by
  classical
  induction l generalizing D with
  | nil => intro P h; simp [transitionBranchPairs] at h
  | cons u l ih =>
    have Hd : D.erase u \ l.toFinset = D \ (u::l).toFinset := by
      ext w
      simp [Finset.mem_erase,and_assoc,and_left_comm]
    have hJ' : J⊆D.erase u \ l.toFinset := Hd.symm ▸ hDJ
    intro P hP
    rw [transitionBranchPairs,List.mem_cons] at hP
    rcases hP with rfl | hP
    · refine ⟨?_,hdep _ List.mem_cons_self,branchPiece_wedgeZero G D u k (k+1) hXY
        (hY.trans (degreeSpace_mono G (hJ'.trans Finset.sdiff_subset) _))⟩
      cases imageCase with
      | false =>
        exact branchPiece_le_cycle G D u k X a (hX.trans (fun x hx => by
          obtain ⟨z,hz,rfl⟩ := hx
          exact contraction_sq_eq_zero a z))
      | true =>
        exact branchPiece_le_image_of_support G hDH u k X a (ha rfl) hX
    · apply ih ((Finset.erase_subset _ _).trans hDH) hJ' ?_ ?_ ?_ P hP
      · intro h x hx
        by_cases e : x=u
        · exact e.symm ▸ haL h u List.mem_cons_self
        · exact ha h x (fun Hx => hx (Finset.mem_erase.mpr ⟨e,Hx⟩))
      · exact fun h x hx => haL h x (List.mem_cons_of_mem u hx)
      · exact fun C hC => hdep C (List.mem_cons_of_mem _ hC)

/-- The middle row of T5 for a list of first-neighbor domains. The
subtracted link rank is exactly the total of the branch ranks. -/
theorem exterior_transition_middle_cut {G : SimpleGraph Vₙ} {D : Finset Vₙ}
    {F : Finset (Finset Vₙ)} {k : ℕ} (hk : 0<k)
    (hF : ∀ s∈F, s∈degreeFaces G D (k+2)) (hI : Intersecting F)
    (v : Vₙ) (a : Vₙ → ℚ) (hn : 2*k+2≤n) (imageCase : Bool)
    (l : List Vₙ)
    (hLJ : D.erase v \ l.toFinset = outsideClosed G D v)
    (hX₀ : (∀ x∉outsideClosed G D v, a x=0) ∨
      ExactAt (contraction a) (degreeSpace G (outsideClosed G D v) (k+1))
        (degreeSpace G (outsideClosed G D v) (k+2)))
    (ha : imageCase=true → ∀ u∉D.erase v, a u=0)
    (haL : imageCase=true → ∀ u∈l, a u=0)
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G D v) a).HasDepth (2*k+2))
    (hB : (ExteriorAmbient.forestKernel G (outsideClosed G D v) a).HasDepth (2*k+2))
    (hdep : ∀ E∈branchDeletingDomains G (D.erase v) l,
      (transitionBranchAmbient G a imageCase E).HasDepth (2*k+2)) :
    let A := ExteriorAmbient.forestImage G (outsideClosed G D v) a
    let B := ExteriorAmbient.forestKernel G (outsideClosed G D v) a
    let X := transitionX F v a
    let X₀ := transitionX₀ G D F v a k
    let Y := transitionV F v a
    ∃ s : ℚ, 0≤s ∧ s≤1 ∧
      (Module.finrank ℚ X₀ : ℚ)≤A.cutMass (k+1) (k+1) s ∧
      ((Module.finrank ℚ X-Module.finrank ℚ X₀ : ℕ) : ℚ)≤
        ((branchDeletingDomains G (D.erase v) l).map (fun E =>
          (transitionBranchAmbient G a imageCase E).cutMass k (k+2) s)).sum ∧
      (Module.finrank ℚ Y : ℚ)≤B.cutMass (k+1) (k+1) (1-s) := by
  let A := ExteriorAmbient.forestImage G (outsideClosed G D v) a
  let B := ExteriorAmbient.forestKernel G (outsideClosed G D v) a
  let X := transitionX F v a
  let X₀ := transitionX₀ G D F v a k
  let Y := transitionV F v a
  let H := D.erase v
  let J := outsideClosed G D v
  let P := transitionBranchPairs G X a imageCase k H l
  obtain ⟨hX,_,_,hY⟩ := transition_space_memberships hF v a
  obtain ⟨_,hXY,_,_⟩ := transition_wedge_relations hF hI v a
  have hP := transition_branch_pairs_valid G (D:=H) (H:=H) (J:=J) le_rfl X Y k a imageCase l
    hXY (hY.trans inf_le_left) (by rw [hLJ]) hX ha haL hdep
  obtain ⟨s,hs0,hs1,hsX,hSum,hsY⟩ := joint_branch_cut hk hn A B hA hB
    (transitionX₀_le_image hF v a hX₀) hY (wedgeZero_mono hXY inf_le_left le_rfl) P hP
  have hXR : X ⊓ degreeSpace G H (k+1) = X := inf_eq_left.mpr
    (hX.trans (contraction_map_degree_le G H a (k+1)))
  have rank := branchPieces_rank_split G X k H l
  rw [hXR,hLJ] at rank
  have HL : P.map Prod.fst = branchPieces G X k H l :=
    transitionBranchPairs_map_fst G X a imageCase k H l
  have HR : P.map Prod.snd = (branchDeletingDomains G H l).map (transitionBranchAmbient G a imageCase) :=
    transitionBranchPairs_map_snd G X a imageCase k H l
  have HS (f : ExteriorAmbient n → ℚ) :
      P.map (fun C => f C.2) = (branchDeletingDomains G H l).map (fun E => f (transitionBranchAmbient G a imageCase E)) := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map f) HR
  have HT (f : Submodule ℚ (E ℚ (Fin n)) → ℕ) :
      P.map (fun C => f C.1) = (branchPieces G X k H l).map f := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map f) HL
  rw [branchRankSum, HT (fun S => Module.finrank ℚ ↥S), HS (fun C => C.cutMass k (k+2) s)] at hSum
  have eqRank : (Module.finrank ℚ X-Module.finrank ℚ X₀ : ℕ) =
      ((branchPieces G X k H l).map (fun S : Submodule ℚ (E ℚ (Fin n)) => Module.finrank ℚ ↥S)).sum := by
    change Module.finrank ℚ X = _ + Module.finrank ℚ X₀ at rank
    omega
  refine ⟨s,hs0,hs1,hsX,?_,hsY⟩
  change ((Module.finrank ℚ X-Module.finrank ℚ X₀ : ℕ) : ℚ)≤
    ((branchDeletingDomains G H l).map (fun E =>
      (transitionBranchAmbient G a imageCase E).cutMass k (k+2) s)).sum
  rw [eqRank]
  exact hSum

#print axioms transition_branch_pairs_valid
#print axioms exterior_transition_middle_cut

end HTTrees.Exterior
