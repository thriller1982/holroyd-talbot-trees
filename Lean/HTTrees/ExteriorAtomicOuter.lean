module

public import HTTrees.AtomicAlternatingEndpoint
public import HTTrees.ExteriorAtomicT13

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

namespace CentralNumerators

variable (N : CentralNumerators) (k : ℕ)

theorem outer_of_lower {s y w x₁ x₀ v e : ℚ}
    (hs : s   ≤   1/3)
    (hB : Monotone (fun s => N.B k s-N.Eq k s))
    (hC : Monotone (fun s => N.C k s-N.P k s))
    (hC₀ : Monotone (N.C k))
    (hx : x₀   ≤   N.B k s-N.Eq k s) (hx₁ : x₁   ≤   N.C k s-N.P k s)
    (hw : w   ≤   N.D k (1/3)+N.Eq k (1/3)+N.P k (1/3)+e)
    (hSingle : y+v   ≤   N.A k (2/3)+N.B k (2/3)) :
    y+w+x₁+x₀+v   ≤  
      N.A k (2/3)+N.B k (2/3)+N.C k (2/3)+N.B k (1/3)+N.D k (1/3)+e := by
  have E := hx.trans (hB hs)
  have E' := hx₁.trans (hC hs)
  have E'' := hC₀ (show (1/3 : ℚ)   ≤   2/3 by norm_num)
  linarith only [E,E',E'',hw,hSingle]

theorem outer_of_upper {s y w x₁ x₀ v e : ℚ}
    (hs : 2/3   ≤   s)
    (hB : Monotone (fun s => N.B k s+N.Et k s))
    (het : Monotone (N.Et k)) (heq : Monotone (N.Eq k)) (hp : Monotone (N.P k))
    (hv : v   ≤   N.B k (1-s)+N.Et k (1-s))
    (hw : w   ≤   N.D k (1/3)+N.Eq k (1/3)+N.P k (1/3)+e)
    (hBefore : y+x₁+x₀   ≤   N.A k (2/3)+N.B k (2/3)+N.C k (2/3)-
      N.Et k (2/3)-N.Eq k (2/3)-N.P k (2/3)+e) :
    y+w+x₁+x₀+v   ≤  
      N.A k (2/3)+N.B k (2/3)+N.C k (2/3)+N.B k (1/3)+N.D k (1/3)+2*e := by
  have E := hv.trans (hB (show 1-s   ≤   1/3 by linarith))
  have h : (1/3:ℚ)   ≤   2/3 := by norm_num
  have E₁ := het h
  have E₂ := heq h
  have E₃ := hp h
  linarith only [E,E₁,E₂,E₃,hw,hBefore]

end CentralNumerators

variable {V : Type*} [LinearOrder V] [Fintype V]

theorem forest_outer_endpoint_F (G : SimpleGraph V) {D : Finset V} {v : V}
    (hv : v∈D) (l : List V) (hl : l.Nodup) (hH : ∀ u∈l,u∈D.erase v)
    (hJ : D.erase v \ l.toFinset=outsideClosed G D v) (N : CentralNumerators)
    (hLink : N.link=geom (-1)*independenceSeries G (outsideClosed G D v) X)
    (hBranch : N.branches=geom (-1)*((branchDeletingDomains G (D.erase v) l).map
      (fun E => independenceSeries G E X)).sum) (k : ℕ) :
    N.A k (2/3)+N.B k (2/3)+N.C k (2/3)+N.B k (1/3)+N.D k (1/3) =
      momentL G D (k+2) momentF := by
  let Z := independenceSeries G D (X : ℚ⟦X⟧)
  let ZJ := independenceSeries G (outsideClosed G D v) (X : ℚ⟦X⟧)
  let ZB := ((branchDeletingDomains G (D.erase v) l).map (fun E => independenceSeries G E (X : ℚ⟦X⟧))).sum
  have E : Z=ZJ+X*ZJ+X*ZB := by
    dsimp only [Z,ZJ,ZB]
    rw [independenceSeries_delete G D hv X,rat_independenceSeries_branch_split l hl hH hJ]
    ring
  have E₁ : X^2*N.link+X*N.link+X^2*N.branches=Z*ForestAnalytic.toZ := by
    rw [hLink,hBranch,E,ForestAnalytic.toZ]
    change X^2*(geom (-1)*ZJ)+X*(geom (-1)*ZJ)+X^2*(geom (-1)*ZB) =
      (ZJ+X*ZJ+X*ZB)*(X*geom (-1))
    ring
  have E₂ : X*N.link+N.link+X*N.branches=Z*geom (-1) := by
    rw [hLink,hBranch,E]
    change X*(geom (-1)*ZJ)+geom (-1)*ZJ+X*(geom (-1)*ZB)=(ZJ+X*ZJ+X*ZB)*geom (-1)
    ring
  rw [momentF_eq_endpoint]
  change _ = coeff (k+2) (Z*momentSubst (X*momentR₀+(1-X)*momentT₀))
  have EQ : momentSubst (1-X)=geom (-1) := by
    rw [map_sub,map_one,momentSubst_X]
    calc
      _ = ((1+X)*geom (-1))*(1-ForestAnalytic.toZ) := by rw [one_add_X_mul_geom_neg,one_mul]
      _ = geom (-1)*((1+X)*(1-ForestAnalytic.toZ)) := by ring
      _ = _ := by rw [mul_sub,mul_one,toZ_cancel,add_sub_cancel_right,mul_one]
  rw [map_add momentSubst,map_mul momentSubst,map_mul momentSubst,momentSubst_X,EQ,
    mul_add,← mul_assoc,← E₁,← mul_assoc,← E₂]
  simp only [add_mul,map_add]
  unfold CentralNumerators.A CentralNumerators.B CentralNumerators.C CentralNumerators.D
  rw [numeratorAtomicMass_twoThirds_eq_coeff _ (by omega : k   ≤   k+2+1),
    numeratorAtomicMass_twoThirds_eq_coeff _ (by omega : k+1   ≤   k+1+1),
    numeratorAtomicMass_twoThirds_eq_coeff _ (by omega : k   ≤   k+2+1),
    numeratorAtomicMass_third_eq_coeff _ (by omega : k+1   ≤   k+1+2),
    numeratorAtomicMass_third_eq_coeff _ (by omega : k+2   ≤   k+2),
    numeratorAtomicMass_third_eq_coeff _ (by omega : k+1   ≤   k+1+2)]
  have HC (Q T : ℚ⟦X⟧) : coeff (k+2) ((X^2*Q)*T) = coeff k (T*Q) := by
    rw [mul_assoc,coeff_X_pow_mul',ite_eq_left (by omega : 2   ≤   k+2),mul_comm Q T]
    rfl
  have HB (Q T : ℚ⟦X⟧) : coeff (k+2) ((X*Q)*T) = coeff (k+1) (T*Q) := by
    rw [mul_assoc,coeff_succ_X_mul,mul_comm Q T]
  rw [HC,HC,HB,HB,HB,mul_comm N.link (momentSubst momentT₀)]
  ring

omit [Fintype V] in
theorem forest_single_threshold (G : SimpleGraph V) (J : Finset V) (N : CentralNumerators)
    (hLink : N.link=geom (-1)*independenceSeries G J X) (k : ℕ) :
    N.A k (2/3)+N.B k (2/3)=momentL G J (k+1) momentR₀ := by
  let Z := independenceSeries G J (X : ℚ⟦X⟧)
  have E : X*N.link+N.link=Z := by
    rw [hLink]
    change X*(geom (-1)*Z)+geom (-1)*Z=Z
    calc
      _ = ((1+X)*geom (-1))*Z := by ring
      _ = _ := by rw [one_add_X_mul_geom_neg,one_mul]
  change _ = coeff (k+1) (Z*momentSubst momentR₀)
  rw [← E,add_mul,map_add]
  unfold CentralNumerators.A CentralNumerators.B
  rw [numeratorAtomicMass_twoThirds_eq_coeff _ (by omega : k  ≤  k+2+1),
    numeratorAtomicMass_twoThirds_eq_coeff _ (by omega : k+1  ≤  k+1+1),
    mul_assoc,coeff_succ_X_mul,mul_comm N.link (momentSubst momentR₀)]

theorem forest_independent_before_threshold {G : SimpleGraph V} {D C : Finset V} {v : V}
    (hv : v∈D) (l : List V) (hl : l.Nodup) (hH : ∀ u∈l,u∈D.erase v)
    (hJ : D.erase v \ l.toFinset=outsideClosed G D v)
    (hC : C⊆outsideClosed G D v) (hCI : Independent G C)
    (a : V → CovectorField V) (ha : ∀ x∉C,a x=0) (han : ∀ x∈C,a x≠0) (k : ℕ) :
    let N := forestCentralNumerators G (D.erase v) (outsideClosed G D v) l a
    numeratorAtomicMass (ratSeries (imageSeries G D a)) (k+1) (k+1) (2/3) =
      N.A k (2/3)+N.B k (2/3)+N.C k (2/3)-N.Et k (2/3)-N.Eq k (2/3)-N.P k (2/3) := by
  let J := outsideClosed G D v
  let H := D.erase v
  let N := forestCentralNumerators G H J l a
  let a' : V → CovectorField V := fun x => if x=v then 1 else a x
  have ha' (x : V) (hx : x∉insert v C) : a' x=0 := by
    have H := Finset.mem_insert.not.mp hx
    have hxv : x≠v := fun h => H (Or.inl h)
    simp [a',hxv,ha x (fun h => H (Or.inr h))]
  have han' (x : V) (hx : x∈insert v C) : a' x≠0 := by
    rcases eq_or_ne x v with rfl|h
    · simp [a']
    · simp [a',h,han x ((Finset.mem_insert.mp hx).resolve_left h)]
  have E := (independent_support_transition_homology hv hC hCI a a' ha han ha' han').1
  have Z (P : ℤ⟦X⟧) : ratSeries (X*P)=X*ratSeries P := by
    rw [map_mul]
    exact congrArg (·*ratSeries P) (PowerSeries.map_X _)
  have ER : ratSeries (imageSeries G D a) =
      N.link+X*N.link+X*N.branches-X*N.linkHom-N.linkHom-N.afterHom := by
    rw [ratSeries_exterior_image_defect,E,map_add,Z,independenceSeries_delete G D hv X,
      rat_independenceSeries_branch_split l hl hH hJ]
    dsimp only [N,forestCentralNumerators]
    ring
  dsimp only
  rw [ER,numeratorAtomicMass_sub,numeratorAtomicMass_sub,numeratorAtomicMass_sub,
    numeratorAtomicMass_add,numeratorAtomicMass_add,numeratorAtomicMass_X_mul,
    numeratorAtomicMass_X_mul,numeratorAtomicMass_X_mul]
  dsimp only [CentralNumerators.A,CentralNumerators.B,CentralNumerators.C,CentralNumerators.Et,
    CentralNumerators.Eq,CentralNumerators.P]
  change numeratorAtomicMass N.link (k+1) (k+1) (2/3)+numeratorAtomicMass N.link k (k+1) (2/3)+
    numeratorAtomicMass N.branches k (k+1) (2/3)-numeratorAtomicMass N.linkHom k (k+1) (2/3)-
    numeratorAtomicMass N.linkHom (k+1) (k+1) (2/3)-numeratorAtomicMass N.afterHom (k+1) (k+1) (2/3)=_
  rw [← numeratorAtomicMass_reserve_failure_twoThirds N.link k (k+1) 1 (by omega),
    ← numeratorAtomicMass_reserve_failure_twoThirds N.branches k (k+1) 1 (by omega),
    ← numeratorAtomicMass_reserve_failure_twoThirds N.linkHom k (k+1) 1 (by omega),
    ← numeratorAtomicMass_reserve_failure_twoThirds N.afterHom (k+1) (k+1) 1 le_rfl]
  change _ = N.A k (2/3)+N.B k (2/3)+N.C k (2/3)-N.Et k (2/3)-N.Eq k (2/3)-N.P k (2/3)
  unfold CentralNumerators.A CentralNumerators.B CentralNumerators.C
    CentralNumerators.Et CentralNumerators.Eq CentralNumerators.P
  ring

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)

theorem forest_postorder_large_threshold {G : SimpleGraph Vₙ} {D : Finset Vₙ} {v : Vₙ}
    (hv : v∈D) (a : Vₙ → ℚ) (a' : Vₙ → Lₙ) (k : ℕ)
    (hJ : ∀ i ≤ k, ExactAt (contraction (fun x => algebraMap ℚ Lₙ (a x)))
      (degreeSpace G (outsideClosed G D v) i) (degreeSpace G (outsideClosed G D v) (i+1)))
    (hH : ∀ i ≤ k, ExactAt (contraction (fun x => algebraMap ℚ Lₙ (a x)))
      (degreeSpace G (D.erase v) i) (degreeSpace G (D.erase v) (i+1)))
    (hD : ∀ i ≤ k+1, ExactAt (contraction a') (degreeSpace G D i) (degreeSpace G D (i+1))) :
    (ExteriorAmbient.forestImage G (outsideClosed G D v) a).atomicCutMass k (k+2) (2/3)+
      (ExteriorAmbient.forestKernel G (D.erase v) a).atomicCutMass (k+1) (k+1) (2/3) =
      numeratorAtomicMass (ratSeries (imageSeries G D a')) (k+1) (k+1) (2/3) := by
  rw [ExteriorAmbient.forestImage_atomic_numerator,ExteriorAmbient.forestKernel_atomic_numerator,
    atomic_image_eq_q_independence_of_exact_prefix hJ,
    atomic_kernel_eq_q_independence_of_exact_prefix (fun i hi => hH i (by omega)),
    atomic_image_eq_q_independence_of_exact_prefix hD,
    independenceSeries_delete G D hv X,mul_add,mul_left_comm _ X,numeratorAtomicMass_add,
    numeratorAtomicMass_X_mul,
    numeratorAtomicMass_reserve_failure_twoThirds _ k (k+1) 1 (by omega)]
  ring

set_option maxHeartbeats 600000 in
theorem forest_postorder_tail {G : SimpleGraph Vₙ} {D : Finset Vₙ} {v : Vₙ}
    (hv : v∈D) {F : Finset (Finset Vₙ)} {k : ℕ} (hk : 0<k)
    (hF : ∀ x∈F,x∈degreeFaces G D (k+2)) (hI : Intersecting F)
    (a : Vₙ → ℚ) (a' : Vₙ → Lₙ) (hn : 2*k+2 ≤ n)
    (l : List Vₙ) (hl : l.Nodup) (hH : ∀ u∈l,u∈D.erase v)
    (hJ : D.erase v \ l.toFinset=outsideClosed G D v)
    (hA : (ExteriorAmbient.forestImage G (outsideClosed G D v) a).HasDepth (2*k+2))
    (hD : (ExteriorAmbient.forestKernel G (D.erase v) a).HasDepth (2*k+2))
    {e : ℚ} (hE : (ExteriorAmbient.forestKernel G (D.erase v) a).cutError (k+1) (k+1) ≤ e)
    (hE' : (ExteriorAmbient.forestKernel G (D.erase v) a).cutError (k+2) k ≤ e)
    (hexJ : ∀ i ≤ k, ExactAt (contraction (fun x => algebraMap ℚ Lₙ (a x)))
      (degreeSpace G (outsideClosed G D v) i) (degreeSpace G (outsideClosed G D v) (i+1)))
    (hexH : ∀ i ≤ k+1, ExactAt (contraction (fun x => algebraMap ℚ Lₙ (a x)))
      (degreeSpace G (D.erase v) i) (degreeSpace G (D.erase v) (i+1)))
    (hexD : ∀ i ≤ k+1, ExactAt (contraction a') (degreeSpace G D i) (degreeSpace G D (i+1)))
    (hlarge : numeratorAtomicMass (ratSeries (imageSeries G D a')) (k+1) (k+1) (2/3)+e <
      (Module.finrank ℚ (transitionY F v a) : ℚ)+
        (Module.finrank ℚ ↥(transitionX F v a ⊔ transitionV F v a) : ℚ)) :
      (Module.finrank ℚ (transitionW F v a) : ℚ)  ≤ 
        (forestPostorderNumerators G (D.erase v) (outsideClosed G D v) l).D k (1/3)+e := by
  rw [← forest_postorder_large_threshold hv a a' k hexJ (fun i hi => hexH i (by omega)) hexD] at hlarge
  obtain ⟨hX,_,_,hV⟩ := transition_space_memberships hF v a
  have Hsub : outsideClosed G D v⊆D.erase v := fun x hx =>
    Finset.mem_erase.mpr ⟨(mem_outsideClosed.mp hx).2.1,(mem_outsideClosed.mp hx).1⟩
  have HV : transitionV F v a ≤ (ExteriorAmbient.forestKernel G (D.erase v) a).rational.piece (k+1) :=
    hV.trans (inf_le_inf (degreeSpace_mono G Hsub (k+1)) le_rfl)
  have HX : transitionX F v a ≤ (ExteriorAmbient.forestKernel G (D.erase v) a).rational.piece (k+1) :=
    hX.trans (image_le_kernel (fun _ hz => contraction_mem_degreeSpace G _ a _ hz) (contraction_sq_eq_zero a))
  have E := exterior_transition_atomic_large_cut hk hF hI v a hn _ hD (sup_le HX HV) hA hD hE hE' hlarge
  rw [ExteriorAmbient.forestKernel_atomic_numerator,
    forestPostorderNumerators_D l hl hH hJ _ k hexH (Or.inr rfl)] at E
  exact E

#print axioms CentralNumerators.outer_of_lower
#print axioms CentralNumerators.outer_of_upper
#print axioms forest_outer_endpoint_F
#print axioms forest_single_threshold
#print axioms forest_independent_before_threshold
#print axioms forest_postorder_tail

end HTTrees.Exterior
