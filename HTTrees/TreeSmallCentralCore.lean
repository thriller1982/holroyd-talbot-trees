module

public import HTTrees.TreeSmallSharpCuts
public import HTTrees.ExteriorCentralCutDomination

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

set_option maxHeartbeats 1500000 in
/-- The actual small-rank central transition with one, rather than two
independent, error budgets. All domination inputs are exact values or
one-sided quota comparisons; no admissibility assumption on the refined cut. -/
theorem exterior_tree_small_t7_core
    {k I : ℕ} (hk : 2≤k) (hI : I=0 ∨ I=2) (hn : 2*k+2≤n)
    (A B : ExteriorAmbient n) (hL : A.HasDepth (2*k+2))
    {U W : Submodule ℚ (E ℚ (Fin n))} (hU : U≤A.rational.piece (k+1))
    (near : ∃ t : ℚ, 0≤t ∧ t≤1 ∧
      RefinedNearError (continuedBadCount (n:=2*k+2) k I t)
        (continuedBadCount (n:=2*k+2) (k+1) (if k=2 then 2 else 3) (1-t))
        ((Module.finrank ℚ U : ℚ)-A.atomicCutMass (k+1) (k+1) t)
        ((Module.finrank ℚ W : ℚ)-B.atomicCutMass (k+2) k (1-t)))
    (h4 : k=2 → I=2 → coeff 0 (A.normalization (2*k+2))=1 ∧ 4≤coeff 1 (A.normalization (2*k+2)))
    (N : CentralNumerators)
    (mA : Monotone (fun s => N.A k s-N.Et k s))
    (mB : Monotone (fun s => N.B k s+N.Et k s))
    (mC : Monotone (fun s => N.C k s-N.P k s))
    (mI : Monotone (fun s => N.B k s-N.Eq k s))
    (mEt : Monotone (N.Et k)) (mEq : Monotone (N.Eq k)) (mP : Monotone (N.P k))
    (mD : Monotone (fun s => N.D k s+N.Eq k s+N.P k s))
    (transB : ∀ s, 0≤s → s≤1 →
      A.atomicCutMass (k+1) (k+1) s≤
        N.B k s+N.Et k s)
    (transD : ∀ s, 0≤s → s≤1 →
      B.atomicCutMass (k+2) k s≤
        N.D k s+N.Eq k s+N.P k s)
    {s z u₀ y x0 x1 vv ii : ℚ} (hs0 : 1/3≤s) (hs1 : s≤2/3) (hz : z≤1) (hu₀ : 0≤u₀)
    (hy : y≤N.A k z-N.Et k z)
    (hwz : (Module.finrank ℚ W : ℚ)≤N.D k (1-z)+N.Eq k (1-z)+N.P k (1-z))
    (hx0 : x0≤N.B k s-N.Eq k s) (hx1 : x1≤N.C k s-N.P k s)
    (hv : vv≤N.B k (1-s)+N.Et k (1-s))
    (hU₀ : (Module.finrank ℚ U : ℚ)≤N.B k u₀+N.Et k u₀)
    (hi₀ : ii≤N.B k (1-u₀)-N.Eq k (1-u₀))
    (hrank : x0+vv=(Module.finrank ℚ U : ℚ)+ii)
    (hlarge : (N.A k (2/3)-N.Et k (2/3))+(N.C k (2/3)-N.P k (2/3))+
      (N.B k (2/3)+N.Et k (2/3))+smallNearError k < y+x1+Module.finrank ℚ U) :
    ∃ beta u, 2/3≤beta ∧ beta≤1 ∧ 0≤u ∧ u≤beta ∧
      y+(Module.finrank ℚ W : ℚ)+x1+x0+vv≤N.A k beta+N.D k (1-beta)+N.C k s+
        min (N.B k s+N.B k (1-s)) (N.B k u+N.B k (1-u))+smallRefinedBudget k I ∧
      (u<2/3 → N.A k (2/3)+N.B k (2/3)<N.A k beta+N.B k u) := by
  let e := smallNearError k
  let J := if k=2 then 2 else 3
  obtain ⟨t,t0,t1,H⟩ := near
  let x := (Module.finrank ℚ U : ℚ)-A.atomicCutMass (k+1) (k+1) t
  let w := (Module.finrank ℚ W : ℚ)-B.atomicCutMass (k+2) k (1-t)
  let ex := max 0 x
  let ew := max 0 w
  have E := smallRefinedError_both_le_common (show 0<J by dsimp [J]; split <;> omega) H
  have he : 0≤e := by unfold e smallNearError; positivity
  have exe : ex≤e := E.1
  have hxt : (Module.finrank ℚ U : ℚ)≤N.B k t+N.Et k t+ex := by
    have X := le_max_right 0 x
    have L := transB t t0 t1
    dsimp [ex,x] at X
    change (Module.finrank ℚ U : ℚ)-A.atomicCutMass (k+1) (k+1) t≤ex at X
    linarith only [X,L]
  have hwt : (Module.finrank ℚ W : ℚ)≤N.D k (1-t)+N.Eq k (1-t)+N.P k (1-t)+ew := by
    have X := le_max_right 0 w
    have L := transD (1-t) (by linarith) (by linarith)
    change (Module.finrank ℚ W : ℚ)-B.atomicCutMass (k+2) k (1-t)≤ew at X
    linarith only [X,L]
  have hmin : (Module.finrank ℚ U : ℚ)≤N.B k (min u₀ t)+N.Et k (min u₀ t)+e := by
    rcases le_total u₀ t with r|r
    · rw [min_eq_left r]; linarith only [hU₀,he]
    · rw [min_eq_right r]; linarith only [hxt,exe]
  have late (ht : 2/3≤t) : ex+ew≤smallRefinedBudget k I := by
    apply smallRefinedError_late_le_budget hk hI ht t1 _ H
    intro ht'
    rw [ht']
    exact sub_nonpos.mpr (A.finrank_le_atomicCutMass_one hU)
  have early (ht : t<2/3) : ex≤smallRefinedBudget k I ∨
      (Module.finrank ℚ U : ℚ)≤N.B k (2/3)+N.Et k (2/3) := by
    exact (smallRefinedError_early_le_budget_or_fallback hk hI A (by omega) hL h4 ht H).imp id
      (fun p => p.trans (transB _ (by norm_num) (by norm_num)))
  have hb := transition_refined_beta _ _ _ mA mB mC hy hx1 hmin hs1 hlarge
  obtain ⟨beta,u,ex',ew',b0,b1,u0,ub,zb,x0',w0',xe',error',hU',hI',hW'⟩ :=
    transition_prepare_refined_errors (fun s => N.B k s+N.Et k s) (fun s => N.B k s-N.Eq k s)
      (fun s => N.D k s+N.Eq k s+N.P k s) mI mD hu₀ t0 hz t1 he (smallRefinedBudget_nonneg k I)
      hU₀ hi₀ hwz (le_max_left 0 x) (le_max_left 0 w) exe hxt hwt hb late early
  have Q := transition_central_cuts_refined (N.A k) (N.B k) (N.C k) (N.D k) (N.Et k) (N.Eq k) (N.P k)
    mA mC mEt mEq mP x0' xe' error' hs0 hs1 b0 zb ub hy hW' hx0 hx1 hv hU' hI' hrank hlarge
  exact ⟨beta,u,b0,b1,u0,ub,Q.1,Q.2⟩

#print axioms exterior_tree_small_t7_core

end HTTrees.Exterior
