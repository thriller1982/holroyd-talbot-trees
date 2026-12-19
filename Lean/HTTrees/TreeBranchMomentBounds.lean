module

public import HTTrees.TreeBranchOrderedList
public import HTTrees.ExteriorAtomicPostorder
public import HTTrees.SupportLeafMoment

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type*} [LinearOrder V] [Fintype V]

noncomputable def domainMoment (G : SimpleGraph V) (D : Finset V) (k : ℕ) (f : ℚ⟦X⟧) : ℚ :=
  coeff k (independenceSeries G D (X : ℚ⟦X⟧)*momentSubst f)

theorem domainMoment_mono {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D E : Finset V} (hDE : D⊆E) {k M : ℕ} (hk : k≤M)
    (hD : IsAdmissible G D (M : ℤ)) (hE : IsAdmissible G E (M : ℤ)) {f : ℚ⟦X⟧} (hf : CoeffNN f) :
    domainMoment G D k f≤domainMoment G E k f := by
  have H := forestCoefficientComparison_of_acyclic hG D E M hDE hD hE
  have L := phi_nonneg k M (H.mul hf)
  rw [sub_mul,phi_sub,forest_phi_actual_coeff G E hk,forest_phi_actual_coeff G D hk] at L
  exact sub_nonneg.mp L

private theorem branchDeletingDomain_sum_le (G : SimpleGraph V) {D U : Finset V}
    (hDU : D⊆U) {l : List V} (μ : Finset V → ℚ)
    (large : Finset V → Prop)
    (hsmall : ∀ F∈branchDeletingDomains G D l, large F)
    (hlarge : ∀ v∈l,large (outsideClosed G U v))
    (hmono : ∀ ⦃F H⦄, F⊆H → large F → large H → μ F≤μ H) :
    ((branchDeletingDomains G D l).map μ).sum≤(l.map fun v => μ (outsideClosed G U v)).sum := by
  induction l generalizing D with
  | nil => simp [branchDeletingDomains]
  | cons v l ih =>
    simp only [branchDeletingDomains,List.map_cons,List.sum_cons]
    apply add_le_add
    · exact hmono (fun x hx => by
        obtain ⟨hxD,hne,hno⟩ := mem_outsideClosed.mp hx
        exact mem_outsideClosed.mpr ⟨hDU hxD,hne,hno⟩)
        (hsmall _ List.mem_cons_self) (hlarge _ List.mem_cons_self)
    · apply ih ((Finset.erase_subset _ _).trans hDU)
      · exact fun E hE => hsmall E (List.mem_cons_of_mem _ hE)
      · exact fun x hx => hlarge x (List.mem_cons_of_mem _ hx)

theorem vertexMomentL_eq_domainMoment (G : SimpleGraph V) (D : Finset V) (v : V)
    {r : ℕ} (hr : 0<r) (f : ℚ⟦X⟧) :
    vertexMomentL G D v r f=domainMoment G (outsideClosed G D v) (r-1) f := by
  unfold vertexMomentL domainMoment
  conv_lhs => rw [mul_assoc,← show r-1+1=r by omega,coeff_succ_X_mul]

theorem tree_branch_moment_upper {G : SimpleGraph V} (hG : G.IsTree) (v : V)
    {r : ℕ} (hr : 0<r) (hm : MinRankOn G Finset.univ (2*r))
    {f : ℚ⟦X⟧} (hf : CoeffNN f) :
    momentL G Finset.univ r (X*f) - vertexMomentL G Finset.univ v r f ≤
      ∑ u ∈ (branchOrderedNeighbors hG v).toFinset, vertexMomentL G Finset.univ u r (X*f) := by
  classical
  let D : Finset V := Finset.univ
  let J := outsideClosed G D v
  let l := branchOrderedNeighbors hG v
  let B := branchDeletingDomains G (D.erase v) l
  let Z (D : Finset V) := independenceSeries G D (X : ℚ⟦X⟧)
  have hl : l.Nodup := branchOrderedNeighbors_nodup hG v
  have hL : ∀ u∈l,u∈D.erase v := fun u hu =>
    Finset.mem_erase.mpr ⟨((mem_branchOrderedNeighbors_iff hG v).mp hu).ne.symm,Finset.mem_univ _⟩
  have hJ : D.erase v \ l.toFinset=J := erase_sdiff_branchOrderedNeighbors hG v
  have hsplit : Z D=(1+X)*Z J+X*(B.map Z).sum := by
    dsimp only [Z]
    rw [independenceSeries_delete G D (Finset.mem_univ v),rat_independenceSeries_branch_split l hl hL hJ]
    change _ = _ + X*((branchDeletingDomains G (D.erase v) l).map _).sum
    ring
  have hM : momentL G D r (X*f) - vertexMomentL G D v r f =
      (B.map (fun E => domainMoment G E (r-1) (X*f))).sum := by
    change coeff r (Z D*momentSubst (X*f)) - coeff r (X*Z J*momentSubst f) = _
    rw [hsplit,map_mul momentSubst,momentSubst_X,add_mul,map_add]
    have C : ((1+X)*Z J)*(ForestAnalytic.toZ*momentSubst f)=X*Z J*momentSubst f := by
      calc
        _ = ((1+X)*ForestAnalytic.toZ)*Z J*momentSubst f := by ring
        _ = _ := by rw [toZ_cancel]
    rw [C,add_sub_cancel_left]
    rw [mul_assoc X, ← show r-1+1=r by omega,coeff_succ_X_mul]
    have E (A : List (Finset V)) :
        coeff (r-1) ((A.map Z).sum*(ForestAnalytic.toZ*momentSubst f)) =
          (A.map (fun E => domainMoment G E (r-1) (X*f))).sum := by
      induction A with
      | nil => simp
      | cons a A ih =>
        rw [List.map_cons,List.sum_cons,add_mul,map_add,ih,List.map_cons,List.sum_cons]
        congr 1
        rw [domainMoment,map_mul momentSubst,momentSubst_X]
    exact E B
  have M (E : Finset V) (hE : MinRankOn G E (2*r-1)) :
      IsAdmissible G E ((2*r-1 : ℕ) : ℤ) := by
    simpa [IsAdmissible] using hE
  have U := branchDeletingDomain_sum_le G (Finset.erase_subset v D)
    (l:=l) (μ:=fun E => domainMoment G E (r-1) (X*f))
    (fun E => IsAdmissible G E ((2*r-1 : ℕ) : ℤ))
    (fun E hE => M E (branchOrderedDomains_minRank hG v hm hE))
    (fun u _ => M _ (hm.outsideClosed (Finset.mem_univ u)))
    (fun F H h hD hE => domainMoment_mono hG.isAcyclic h (M:=2*r-1) (k:=r-1) (by omega) hD hE (coeffNN_X.mul hf))
  rw [hM]
  refine U.trans_eq ?_
  change _ = ∑ u ∈ l.toFinset, _
  rw [List.sum_toFinset _ hl]
  congr 1
  apply List.map_congr_left
  intro u hu
  exact (vertexMomentL_eq_domainMoment G D u hr (X*f)).symm

#print axioms domainMoment_mono
#print axioms tree_branch_moment_upper

end HTTrees.Exterior
