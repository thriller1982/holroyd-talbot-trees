module

public import HTTrees.TreeJ5Feasible

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic ExactCover Section8 PowerSeries
open scoped PowerSeries

/-- An actual second-contraction band inside a high-rank counterexample
would give a feasible instance of the finite J5 linear constraints. -/
theorem tree_j5_band_implies_feasible {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hr : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : c1ScalarRowReplay (min r 160)=true) (v : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hSM : (maxStar G r : ℚ)<F.card) (α γ : Fin n→ℚ)
    (exa : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (α x)))
      (forestSpan G Finset.univ))
    (exb : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (γ x)))
      (CycleSpace (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (α x)))
        (forestSpan G Finset.univ))) (i : Fin 6) :
    let S := (faceSpan (K:=ℚ) F).map (contraction α)
    let T := (j4[i.val]?.getD (0,0,0,0))
    let P := c1P G r
    let x := (Module.finrank ℚ (S.map (contraction γ)):ℚ)/P
    let y := (Module.finrank ℚ (CycleSpace (contraction γ) S):ℚ)/P
    (T.1:ℚ)/1000≤x+y → x+y≤(T.2.1:ℚ)/1000 →
    ((T.2.2.1:ℚ)/1000)*c1T G r≤x → x≤((T.2.2.2:ℚ)/1000)*c1T G r →
    ∃ cuts, (∀ j,0≤cuts j) ∧ (∀ j,cuts j≤1) ∧ relaxedFeasible .j5 i.val atomColumns cuts := by
  dsimp only
  intro L U L' U'
  have ⟨R,A0,A1,Q0,Q1,Q2,Q3,N⟩ :=
    tree_large_counterexample_window hG hr hm hReplay v hF hI hSM
  have Adm : IsAdmissible G Finset.univ (2*r:ℤ) := by
    change MinRankOn G Finset.univ (2*(r:ℤ)).toNat
    simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
  have PP := c1P_pos hG.isAcyclic (by omega : 0<r) Adm
  have hn : 4*r≤n := by
    have I : InRange G r := ⟨by omega,fun A hA => hm A (maximalIn_univ_iff.mpr hA)⟩
    simpa only [Fintype.card_fin] using IsTree_four_mul_le_card hG I
  have Hf : F⊆degreeFaces G Finset.univ r := by
    intro A hA
    obtain ⟨h0,h1⟩ := hF A hA
    exact mem_degreeFaces.mpr ⟨Finset.subset_univ _,h1,h0⟩
  obtain ⟨s,t,hs,hst,ht,htt,C₁,C₂,CW₀,CW₁⟩ :=
    second_band_cross_cuts hG.isAcyclic R hm (by omega) Hf hI α γ exa exb
  let S := (faceSpan (K:=ℚ) F).map (contraction α)
  let W := CycleSpace (contraction α) (faceSpan (K:=ℚ) F)
  let P := c1P G r
  let x : Fin 2 → ℚ := fun j => if j.val=0 then
    (Module.finrank ℚ (S.map (contraction γ)):ℚ)/P
    else (Module.finrank ℚ (CycleSpace (contraction γ) S):ℚ)/P
  have hx (j : Fin 2) : 0≤x j := by unfold x; split <;> positivity
  have HU : x 0+x 1≤(489/1000:ℚ) := by
    apply U.trans
    fin_cases i <;> norm_num [j4]
  have hx' (j : Fin 2) : x j≤1 := by
    have A := hx 0
    have B := hx 1
    have hj : j.val=0 ∨ j.val=1 := by have := j.isLt; omega
    rcases hj with H|H
    · have E : j=0 := Fin.eq_of_val_eq H
      rw [E]
      linarith only [HU,B]
    · have E : j=1 := Fin.eq_of_val_eq H
      rw [E]
      linarith only [HU,A]
  have B : templateQ0 (c1T G r)+(53/100)/(r:ℚ)≤(F.card:ℚ)/P :=
    Q1.trans (div_le_div_of_nonneg_right hSM.le PP.le)
  let cut : Fin (.j5:System).ncut→ℚ := fun j => if j.val=0 then s else t
  refine ⟨cut,(fun j => by unfold cut; split <;> assumption),
    (fun j => by unfold cut; split <;> assumption),?_⟩
  refine j5_forest_relaxed_feasible hG.isAcyclic R Adm i.val hs hst ht htt x hx hx' PP
    (forest_laurent_bound_five hG.isAcyclic hm (by omega) PP.le (by linarith)) (c1T G r)
    (by unfold c1T c1P; rw [pow_two]) A0.le A1 ?_ L U L' U' ?_
  · simpa only [c1T,c1P,← pow_two,mul_div_assoc] using div_le_div_of_nonneg_right
      (forest_third_moment_upper hG.isAcyclic (by omega) Adm (by simpa using hn)) PP.le
  · intro p q u v hp hq hu hv sp tq su tv
    exact j5_box_rank_rows hG.isAcyclic R Adm F α γ PP B (d:=12) (by decide)
      hp hq hu hv sp tq su tv C₁ C₂ CW₀ CW₁

#print axioms tree_j5_band_implies_feasible


/-- Finish exclusion of an actual J5 band from a kernel-verified finite
cover for its table row. This isolates the arithmetic certificate dependency. -/
theorem tree_j5_band_excluded_of_cover {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hr : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : c1ScalarRowReplay (min r 160)=true) (v : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hSM : (maxStar G r : ℚ)<F.card) (α γ : Fin n→ℚ)
    (exa : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (α x)))
      (forestSpan G Finset.univ))
    (exb : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (γ x)))
      (CycleSpace (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (α x)))
        (forestSpan G Finset.univ))) (i : Fin 6)
    (cover : Separation.GridCover (Fin (.j5:System).ncut) Witness)
    (hc : cover.valid (certificateCheck .j5 i.val atomColumns)
      (orderRequired .j5) (unitGrid .j5)) :
    let S := (faceSpan (K:=ℚ) F).map (contraction α)
    let T := (j4[i.val]?.getD (0,0,0,0))
    let P := c1P G r
    let x := (Module.finrank ℚ (S.map (contraction γ)):ℚ)/P
    let y := (Module.finrank ℚ (CycleSpace (contraction γ) S):ℚ)/P
    (T.1:ℚ)/1000≤x+y → x+y≤(T.2.1:ℚ)/1000 →
    ((T.2.2.1:ℚ)/1000)*c1T G r≤x → x≤((T.2.2.2:ℚ)/1000)*c1T G r → False := by
  intro S T P x y L U L' U'
  obtain ⟨cuts,h0,h1,h⟩ :=
    tree_j5_band_implies_feasible hG hr hm hReplay v hF hI hSM α γ exa exb i L U L' U'
  exact relaxedInfeasible_of_gridCover .j5 i.val atomColumns cover hc h0 h1 h

#print axioms tree_j5_band_excluded_of_cover

end HTTrees.Exterior
