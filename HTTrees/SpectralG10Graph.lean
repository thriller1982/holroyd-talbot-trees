module

public import HTTrees.SpectralG10Summation
public import HTTrees.SpectralForestWeights
public import HTTrees.SpectralG5Domain
public import HTTrees.TreeSupportMatchingReduction
public import HTTrees.CentralQuotaForest

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic SpectralCert
open scoped BigOperators PowerSeries

variable {n : ℕ}

theorem spectral_graph_moment_eqs (G : SimpleGraph (Fin n)) (r : ℕ) (hr : 2≤r) :
    let H := forestH G Finset.univ ((2*r:ℕ):ℤ)
    c1P G r = phi (r-1) (2*r-1) H ∧
    momentL G Finset.univ r (X*X) = phi (r-2) (2*r-2) H ∧
    momentL G Finset.univ r 1 = phi r (2*r) H := by
  intro H
  have E : ((2*r:ℕ):ℤ)=2*(r:ℤ) := by push_cast; rfl
  have A (f : ℚ⟦X⟧) : momentL G Finset.univ r (X*f)=phi (r-1) (2*r-1) (f*H) := by
    rw [momentL_eq_phi,← E,mul_assoc]
    have K := phi_X_mul (r-1) (2*r-1) (f*H)
    rw [show r-1+1=r by omega,show 2*r-1+1=2*r by omega] at K
    exact K
  refine ⟨?_,?_,?_⟩
  · simpa only [c1P,mul_one,one_mul] using A 1
  · rw [A,← phi_X_mul (r-2) (2*r-2) H]
    congr 1 <;> omega
  · rw [momentL_eq_phi,one_mul,← E]

theorem spectral_graph_G10 {s : ℕ} (hs : 61≤s) {G : SimpleGraph (Fin n)}
    (hG : G.IsTree) (hn : 4*(s+1)≤n) (root : Fin n) (hm : MinRankOn G Finset.univ (2*(s+1)))
    (hTwo : ∀ v,(leavesAt G Finset.univ v).card ≤ 2)
    (hNo : ∀ v∈supportVertices G,(leavesAt G Finset.univ v).card=2 →
      ∀ w∈supportVertices G, ¬G.Adj v w)
    (α : Fin n→ℚ)
    (exa : ExactOn (contraction (fun x=>algebraMap ℚ (CovectorField (Fin n)) (α x)))
      (forestSpan G Finset.univ))
    (d : DualRow) (hlo : d.etaLo ≤ (n:ℚ)/((s+1:ℕ):ℚ)-4) (hhi : (n:ℚ)/((s+1:ℕ):ℚ)-4 ≤ d.etaHi)
    (hy : 0≤d.y) (hY : ∀ i∈Finset.range 6, 0≤d.yExtra[i]?.getD 0) (hw : 0≤d.w)
    (htest : ∀ u v : ℚ, 0≤u → u≤1 → 0≤v → v≤1/62 → 0<g10 d u v)
    (hp : 0<c1P G (s+1)) (hB : 0<c1P G (s+1)-momentL G Finset.univ (s+1) (X*X)) :
    let K := headDeletion (spectralForestFamily G α)
    let P := c1P G (s+1)
    let a := c1T G (s+1)
    let b := momentL G Finset.univ (s+1) 1/P
    (P-momentL G Finset.univ (s+1) (X*X))*spectralOutputBudget K s <
      P*rowJ d a b (1/((s+1:ℕ):ℚ)) := by
  intro K P a b
  let r := s+1
  let H := forestH G Finset.univ ((2*r:ℕ):ℤ)
  let η := (n:ℚ)/(r:ℚ)-4
  have rpos : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  have A : (2+η)*(r:ℚ)=(n:ℚ)-2*r := by
    dsimp [η]; field_simp [rpos.ne']; ring
  have B : (4*η-2)*(r:ℚ)=4*(n:ℚ)-18*r := by
    dsimp [η]; field_simp [rpos.ne']; ring
  have enr : ((2*r:ℕ):ℤ)=2*(r:ℤ) := by push_cast; rfl
  have adm : IsAdmissible G Finset.univ ((2*r:ℕ):ℤ) := by
    change MinRankOn G Finset.univ (((2*r:ℕ):ℤ).toNat)
    simpa only [Int.toNat_natCast] using hm
  have hC := coeffNN_forestH hG.isAcyclic adm
  have hD := forest_differential hG.isAcyclic Finset.univ adm
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,Int.cast_natCast,Int.cast_mul,Int.cast_ofNat,Nat.cast_mul] at hD
  have hD' : SmoothNN (differentialE ((2+η)*(r:ℚ)) H) := by rw [A]; exact hD
  have h0 : 0<coeff 0 H := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    rw [forestH_constantCoeff_nat]
    norm_num
  have plus := spectral_g9_plus (by omega : 2≤r) H d.etaLo η hlo hD' hC
    (rowF_monotone hy hY) (fun j _=>rowF_nonnegative hy hY (by unfold spectralMomentU; positivity))
  obtain ⟨R₁,R₂,q₁,q₂,hR⟩ := spectral_graph_reverse hG (by simpa only [Fintype.card_fin] using (show 3≤n by omega))
    root hm (by simpa only [Fintype.card_fin] using hn) hTwo hNo
  simp only [Fintype.card_fin] at hR
  have hR' : (C ((2+η)*r)+C ((4*η-2)*r)*X)*H-(1-X^2)*derivative H=R₁+(1-X)*R₂ := by
    rw [A,B]
    exact hR
  have minus := spectral_g9_minus (by omega : 62≤r) H η d.etaHi d.w hhi hw q₁ q₂ hC hR'
  have ⟨eqP,eqZ,eqP₀⟩ := spectral_graph_moment_eqs G r (by omega)
  change P = phi (r-1) (2*r-1) H at eqP
  change momentL G Finset.univ r (X*X)=phi (r-2) (2*r-2) H at eqZ
  change momentL G Finset.univ r 1=phi r (2*r) H at eqP₀
  have hsumm := spectral_g10_sum (by omega : 62≤r) H d hC h0 plus minus htest (eqP ▸ hp)
  dsimp only at hsumm
  rw [← eqP,← eqZ,← eqP₀] at hsumm
  obtain ⟨hd,hS,he,hCf⟩ := spectralForest_deletion_ambient hG.isAcyclic hm (by omega : 2*(s+1)≤n) α exa
  have he' : FacesExtendTo K (2*s) := by simpa [K,show 2*(s+1)-2=2*s by omega] using he
  have hCf' : ∀ j ≤ s+1, coeff j (shiftedNormalized K (2*s)) = coeff j H := by
    intro j hj
    simpa [K,H,r,show 2*(s+1)-2=2*s by omega] using hCf j (by omega)
  obtain ⟨Wb,_⟩ := spectral_forest_weight_sums (s:=s) (by omega) α hCf' hd hS he'
  have hM : ∀ j ≤ s, (markerMultiplicity K (2*s) j:ℚ)=coeff j H := by
    intro j hj
    rw [← hCf' j (by omega)]
    exact markerMultiplicity_eq_coeff hd hS he' (by omega : j<2*s)
  rw [spectral_budget_eq_moments K s (by omega) H hM _ Wb hB.ne']
  exact hsumm

#print axioms spectral_graph_G10
end HTTrees.Exterior
