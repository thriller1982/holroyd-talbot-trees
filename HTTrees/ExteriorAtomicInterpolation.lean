module

public import HTTrees.AtomicComplementaryQuota
public import HTTrees.ExteriorAtomicTelescope

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

namespace CentralNumerators

variable (N : CentralNumerators) (k : ℕ)

theorem left_interval_mass (Q : ℚ⟦X⟧) {p q d : ℕ} (hp : d<p) (hq : d<q)
    {c : ℚ} (hc : 0≤c ∧ c≤1) :
    numeratorAtomicMass Q p q (alternatingCut d (c/2)) -
      numeratorAtomicMass Q p q (alternatingCut d 0) =
      atomicQuotaMass (numeratorNormalize (p+q) Q) (p-d-1) (q-d) c := by
  unfold numeratorAtomicMass
  rw [atomicQuotaMass_alternating_sub _ p q d ⟨by linarith [hc.1],by linarith [hc.2]⟩
    (by norm_num) hp.le hq,atomicQuotaMass_zero,sub_zero]
  have E := atomicQuotaMass_left_rescale (numeratorNormalize (p+q) Q) (p-d-1) (q-d-1) hc.2
  rwa [show p-d-1+1=p-d by omega,show q-d-1+1=q-d by omega] at E

theorem left_interval_compl_mass (Q : ℚ⟦X⟧) {p q d : ℕ} (hp : d<p) (hq : d<q)
    {c : ℚ} (hc : 0≤c ∧ c≤1) :
    numeratorAtomicMass Q p q (1-alternatingCut d (c/2)) -
      numeratorAtomicMass Q p q (1-alternatingCut d 0) =
      atomicQuotaMass (numeratorNormalize (p+q) Q) (p-d) (q-d-1) (1-c) -
      quotaWeight (numeratorNormalize (p+q) Q) (p-d) (q-d-1) := by
  unfold numeratorAtomicMass
  rw [atomicQuotaMass_alternating_compl_sub _ p q d ⟨by linarith [hc.1],by linarith [hc.2]⟩
    (by norm_num) hp hq.le,sub_zero,atomicQuotaMass_one]
  rw [show 1-c/2=(1+(1-c))/2 by ring]
  have E := atomicQuotaMass_right_rescale (numeratorNormalize (p+q) Q) (p-d-1) (q-d-1)
    (show 0≤1-c by linarith [hc.2])
  rw [show p-d-1+1=p-d by omega,show q-d-1+1=q-d by omega] at E
  rw [E,show p-d=p-d-1+1 by omega,show q-d=q-d-1+1 by omega,quotaWeight_split]
  rw [show p-d-1+1=p-d by omega,show q-d-1+1=q-d by omega]
  ring

/-- Left-hand interpolation (T11) on every nonterminal interval.
The maximum can be taken over the two aggregate normalized laws. -/
theorem T11_on_interval {d : ℕ} (hd : d<k) {c : ℚ} (hc : 0≤c ∧ c≤1)
    (hB : CoeffNN (numeratorNormalize (2*k+2) N.link))
    (hC : CoeffNN (numeratorNormalize (2*k+2) N.branches)) :
    let h := alternatingCut d (c/2)
    ∃ ell : ℚ, 0≤ell ∧ ell≤1 ∧
      N.C k h≤(1-ell)*N.V k d+ell*N.V k (d+1) ∧
      N.B k h≤(1-ell)*N.B k (alternatingCut d 0)+ell*N.B k (alternatingCut (d+1) 0) ∧
      N.B k h+N.B k (1-h)≤(1-ell)*N.G k d+ell*N.G k (d+1) ∧
      atomicQuotaMass (numeratorNormalize (2*k+2) N.link) (k+1-d-1) (k+1-d) c ≤
        ell*quotaWeight (numeratorNormalize (2*k+2) N.link) (k+1-d-1) (k+1-d) := by
  let H := numeratorNormalize (k+1+(k+1)) N.link
  let K := numeratorNormalize (k+(k+2)) N.branches
  have Hnn : CoeffNN H := by change CoeffNN (numeratorNormalize (k+1+(k+1)) N.link); rwa [show k+1+(k+1)=2*k+2 by omega]
  have Knn : CoeffNN K := by change CoeffNN (numeratorNormalize (k+(k+2)) N.branches); rwa [show k+(k+2)=2*k+2 by omega]
  let a := atomicQuotaMass H (k+1-d-1) (k+1-d) c
  let b := atomicQuotaMass K (k-d-1) (k+2-d) c
  let c₀ := atomicQuotaMass H (k+1-d) (k+1-d-1) (1-c)
  let A := quotaWeight H (k+1-d-1) (k+1-d)
  let B := quotaWeight K (k-d-1) (k+2-d)
  let C := quotaWeight H (k+1-d) (k+1-d-1)
  have hAC : a*C+A*c₀≤A*C :=
    atomicQuotaMass_complement (fun i _ => Hnn i) (fun i _ => Hnn i) hc (by omega) (by omega)
  have hBC : b*C+B*c₀≤B*C :=
    atomicQuotaMass_complement (fun i _ => Knn i) (fun i _ => Hnn i) hc (by omega) (by omega)
  obtain ⟨ell,hell0,hell1,hellA,hellB,hellC⟩ := complementary_interp_scalar
    (atomicQuotaMass_bounds_prefix (fun i _ => Hnn i) c)
    (atomicQuotaMass_bounds_prefix (fun i _ => Knn i) c)
    (atomicQuotaMass_bounds_prefix (fun i _ => Hnn i) (1-c)) hAC hBC
  have EB (c : ℚ) (hc : 0≤c ∧ c≤1) :
      N.B k (alternatingCut d (c/2))-N.B k (alternatingCut d 0) =
        atomicQuotaMass H (k+1-d-1) (k+1-d) c :=
    left_interval_mass N.link (by omega) (by omega) hc
  have EC (c : ℚ) (hc : 0≤c ∧ c≤1) :
      N.C k (alternatingCut d (c/2))-N.V k d =
        atomicQuotaMass K (k-d-1) (k+2-d) c :=
    left_interval_mass N.branches (by omega) (by omega) hc
  have ER (c : ℚ) (hc : 0≤c ∧ c≤1) :
      N.B k (1-alternatingCut d (c/2))-N.B k (1-alternatingCut d 0) =
        atomicQuotaMass H (k+1-d) (k+1-d-1) (1-c)-C :=
    left_interval_compl_mass N.link (by omega) (by omega) hc
  have EH : alternatingCut d (1/2)=alternatingCut (d+1) 0 := by
    rw [alternatingCut_succ_inner]; norm_num
  have EB1 := EB 1 (by norm_num)
  have EC1 := EC 1 (by norm_num)
  have ER1 := ER 1 (by norm_num)
  rw [EH,atomicQuotaMass_one] at EB1 EC1
  rw [EH,sub_self,atomicQuotaMass_zero,zero_sub] at ER1
  change _ = A at EB1
  change N.V k (d+1)-N.V k d = B at EC1
  have HBc := EB c hc
  have HCc := EC c hc
  have HRc := ER c hc
  change _ = a at HBc
  change _ = b at HCc
  change _ = c₀-C at HRc
  change a≤ell*A at hellA
  change b≤ell*B at hellB
  change c₀≤(1-ell)*C at hellC
  dsimp only
  refine ⟨ell,hell0,hell1,?_,?_,?_,?_⟩
  · rw [← EC1] at hellB
    nlinarith only [hellB,HCc]
  · rw [← EB1] at hellA
    nlinarith only [hellA,HBc]
  · rw [N.G_at_left k d (by omega),N.G_at_left k (d+1) (by omega)]
    rw [← EB1] at hellA
    have ERell := congrArg (ell * ·) ER1
    nlinarith only [hellA,hellC,HBc,HRc,ERell]

  · rw [← show k+1+(k+1)=2*k+2 by omega]
    exact hellA

theorem right_interval_mass (Q : ℚ⟦X⟧) {p q d : ℕ} (hp : d<p) (hq : d+2≤q)
    {c : ℚ} (hc : 0≤c ∧ c≤1) :
    numeratorAtomicMass Q p q (alternatingCut d ((3+c)/4)) -
      numeratorAtomicMass Q p q (alternatingCut d 1) =
      atomicQuotaMass (numeratorNormalize (p+q) Q) (p-d) (q-d-2) c -
        quotaWeight (numeratorNormalize (p+q) Q) (p-d) (q-d-2) := by
  unfold numeratorAtomicMass
  rw [atomicQuotaMass_alternating_sub _ p q d ⟨by linarith [hc.1],by linarith [hc.2]⟩
    (by norm_num) hp.le (by omega),atomicQuotaMass_one]
  let H := numeratorNormalize (p+q) Q
  have E := atomicQuotaMass_right_rescale H (p-d-1) (q-d-1)
    (show 0≤(1+c)/2 by linarith [hc.1])
  have E' := atomicQuotaMass_right_rescale H (p-d-1) (q-d-2) hc.1
  have S := quotaWeight_split H (p-d-1) (q-d-1)
  have S' := quotaWeight_split H (p-d-1) (q-d-2)
  rw [show p-d-1+1=p-d by omega,show q-d-1+1=q-d by omega] at E S
  rw [show p-d-1+1=p-d by omega,show q-d-2+1=q-d-1 by omega] at E' S'
  rw [show (3+c)/4=(1+(1+c)/2)/2 by ring,E,E',S,S']
  ring

theorem right_interval_compl_mass (Q : ℚ⟦X⟧) {p q d : ℕ} (hp : d+2≤p) (hq : d<q)
    {c : ℚ} (hc : 0≤c ∧ c≤1) :
    numeratorAtomicMass Q p q (1-alternatingCut d ((3+c)/4)) -
      numeratorAtomicMass Q p q (1-alternatingCut d 1) =
      atomicQuotaMass (numeratorNormalize (p+q) Q) (p-d-2) (q-d) (1-c) := by
  unfold numeratorAtomicMass
  rw [atomicQuotaMass_alternating_compl_sub _ p q d ⟨by linarith [hc.1],by linarith [hc.2]⟩
    (by norm_num) (by omega) hq.le,sub_self,atomicQuotaMass_zero,sub_zero,
    show 1-(3+c)/4=((1-c)/2)/2 by ring]
  let H := numeratorNormalize (p+q) Q
  have E := atomicQuotaMass_left_rescale H (p-d-1) (q-d-1) (show (1-c)/2≤1 by linarith [hc.1])
  have E' := atomicQuotaMass_left_rescale H (p-d-2) (q-d-1) (show 1-c≤1 by linarith [hc.1])
  rw [show p-d-1+1=p-d by omega,show q-d-1+1=q-d by omega] at E
  rw [show p-d-2+1=p-d-1 by omega,show q-d-1+1=q-d by omega] at E'
  rw [E,E']

noncomputable def rightParameterB (N : CentralNumerators) (k d : ℕ) (c : ℚ) :=
  let H := numeratorNormalize (2*k+2) N.link
  atomicLossParameter (quotaWeight H (k+1-d) (k+1-d-2)) (atomicQuotaMass H (k+1-d) (k+1-d-2) c)

noncomputable def rightParameterA (N : CentralNumerators) (k d : ℕ) (c : ℚ) :=
  let H := numeratorNormalize (2*k+2) N.link
  atomicLossParameter (quotaWeight H (k-d) (k-d)) (atomicQuotaMass H (k-d) (k-d) c)

theorem rightParameterB_antitone (N : CentralNumerators) (k d : ℕ)
    (hB : CoeffNN (numeratorNormalize (2*k+2) N.link)) : Antitone (N.rightParameterB k d) := by
  intro s t hst
  exact atomicLossParameter_antitone _ (phi_nonneg _ _ hB) (atomicQuotaMass_mono hB _ _ hst)

/-- Right-hand interpolation (T12) before the final residual interval. -/
theorem T12_on_interval {d : ℕ} (hd : d<k) {c : ℚ} (hc : 0≤c ∧ c≤1)
    (hB : CoeffNN (numeratorNormalize (2*k+2) N.link))
    (hC : CoeffNN (numeratorNormalize (2*k+2) N.branches)) :
    let h := alternatingCut d ((3+c)/4)
    (let ell := N.rightParameterB k d c;
      0≤ell ∧ ell≤1 ∧
      N.A k h+N.D k (1-h)≤(1-ell)*N.U k d+ell*N.U k (d+1) ∧
      N.B k h+N.B k (1-h)≤(1-ell)*N.G k d+ell*N.G k (d+1)) ∧
    (let ell := N.rightParameterA k d c;
      0≤ell ∧ ell≤1 ∧
      N.A k h+N.D k (1-h)≤(1-ell)*N.U k d+ell*N.U k (d+1) ∧
      N.A k h=(1-ell)*N.A k (alternatingCut d 1)+ell*N.A k (alternatingCut (d+1) 1)) := by
  let H := numeratorNormalize (2*k+2) N.link
  let K := numeratorNormalize (2*k+2) N.branches
  let A := quotaWeight H (k-d) (k-d)
  let B := quotaWeight H (k+1-d) (k+1-d-2)
  let C := quotaWeight K (k+1-d-2) (k+1-d)
  let R := quotaWeight H (k+1-d-2) (k+1-d)
  let a := atomicQuotaMass H (k-d) (k-d) c
  let b := atomicQuotaMass H (k+1-d) (k+1-d-2) c
  let x := atomicQuotaMass K (k+1-d-2) (k+1-d) (1-c)
  let y := atomicQuotaMass H (k+1-d-2) (k+1-d) (1-c)
  let z := atomicQuotaMass H (k-d) (k-d) (1-c)
  have HAz : a*A+A*z≤A*A := atomicQuotaMass_complement (fun i _ => hB i) (fun i _ => hB i) hc le_rfl le_rfl
  have HAx : a*C+A*x≤A*C := atomicQuotaMass_complement (fun i _ => hB i) (fun i _ => hC i) hc (by omega) (by omega)
  have HBx : b*C+B*x≤B*C := atomicQuotaMass_complement (fun i _ => hB i) (fun i _ => hC i) hc le_rfl le_rfl
  have HBy : b*R+B*y≤B*R := atomicQuotaMass_complement (fun i _ => hB i) (fun i _ => hB i) hc le_rfl le_rfl
  have HB₀ : 0≤b ∧ b≤B := atomicQuotaMass_bounds_prefix (fun i _ => hB i) c
  have HA₀ : 0≤a ∧ a≤A := atomicQuotaMass_bounds_prefix (fun i _ => hB i) c
  have HX₀ : 0≤x ∧ x≤C := atomicQuotaMass_bounds_prefix (fun i _ => hC i) (1-c)
  have HY₀ : 0≤y ∧ y≤R := atomicQuotaMass_bounds_prefix (fun i _ => hB i) (1-c)
  have HZ₀ : 0≤z ∧ z≤A := atomicQuotaMass_bounds_prefix (fun i _ => hB i) (1-c)
  let ell := N.rightParameterB k d c
  let ell' := N.rightParameterA k d c
  obtain ⟨⟨h₀,h₁,hU,hG⟩,h₀',h₁',hU',hA'⟩ :=
    complementary_interp_T12_scalar HA₀ HB₀ HX₀ HY₀ HZ₀ HAz HAx HBx HBy
  have EA (t : ℚ) (ht : 0≤t ∧ t≤1) :
      N.A k (alternatingCut d ((3+t)/4))-N.A k (alternatingCut d 1) =
        atomicQuotaMass H (k-d) (k-d) t-A := by
    have E := right_interval_mass N.link (p:=k) (q:=k+2) (d:=d) (by omega) (by omega) ht
    simpa only [CentralNumerators.A,H,A, show k+(k+2)=2*k+2 by omega,show k+2-d-2=k-d by omega] using E
  have EB (t : ℚ) (ht : 0≤t ∧ t≤1) :
      N.B k (alternatingCut d ((3+t)/4))-N.B k (alternatingCut d 1) =
        atomicQuotaMass H (k+1-d) (k+1-d-2) t-B := by
    have E := right_interval_mass N.link (p:=k+1) (q:=k+1) (d:=d) (by omega) (by omega) ht
    simpa only [CentralNumerators.B,H,B, show k+1+(k+1)=2*k+2 by omega] using E
  have ER (t : ℚ) (ht : 0≤t ∧ t≤1) :
      N.B k (1-alternatingCut d ((3+t)/4))-N.B k (1-alternatingCut d 1) =
        atomicQuotaMass H (k+1-d-2) (k+1-d) (1-t) := by
    have E := right_interval_compl_mass N.link (p:=k+1) (q:=k+1) (d:=d) (by omega) (by omega) ht
    simpa only [CentralNumerators.B,H,show k+1+(k+1)=2*k+2 by omega] using E
  have ED (t : ℚ) (ht : 0≤t ∧ t≤1) :
      N.D k (1-alternatingCut d ((3+t)/4))-N.D k (1-alternatingCut d 1) =
        atomicQuotaMass H (k-d) (k-d) (1-t)+atomicQuotaMass K (k+1-d-2) (k+1-d) (1-t) := by
    have E := right_interval_compl_mass N.link (p:=k+2) (q:=k) (d:=d) (by omega) (by omega) ht
    have E' := right_interval_compl_mass N.branches (p:=k+1) (q:=k+1) (d:=d) (by omega) (by omega) ht
    rw [show k+2+k=2*k+2 by omega,show k+2-d-2=k-d by omega] at E
    rw [show k+1+(k+1)=2*k+2 by omega] at E'
    unfold D
    linear_combination E+E'
  have EH : alternatingCut d ((3+(0:ℚ))/4)=alternatingCut (d+1) 1 := by
    rw [alternatingCut_succ_inner]; norm_num
  have A0 := EA 0 (by norm_num)
  have B0 := EB 0 (by norm_num)
  have D0 := ED 0 (by norm_num)
  have R0 := ER 0 (by norm_num)
  rw [EH,atomicQuotaMass_zero,zero_sub] at A0 B0
  rw [EH,sub_zero,atomicQuotaMass_one,atomicQuotaMass_one] at D0
  rw [EH,sub_zero,atomicQuotaMass_one] at R0
  change _ = A+C at D0
  change _ = R at R0
  have HU : N.U k (d+1)-N.U k d=C := by unfold U; linarith only [A0,D0]
  have HG : N.G k (d+1)-N.G k d=R-B := by unfold G; linarith only [B0,R0]
  have AA := EA c hc
  have AB := EB c hc
  have AD := ED c hc
  have AR := ER c hc
  change _ = a-A at AA
  change _ = b-B at AB
  change _ = z+x at AD
  change _ = y at AR
  dsimp only
  change a-A+z+x≤ell*C at hU
  change b-B+y≤ell*(R-B) at hG
  change a-A+z+x≤ell'*C at hU'
  change a-A= -ell'*A at hA'
  refine ⟨⟨h₀,h₁,?_,?_⟩,h₀',h₁',?_,?_⟩
  · rw [← HU] at hU
    unfold U at hU ⊢
    nlinarith only [hU,AA,AD]
  · rw [← HG] at hG
    unfold G at hG ⊢
    nlinarith only [hG,AB,AR]
  · rw [← HU] at hU'
    unfold U at hU' ⊢
    nlinarith only [hU',AA,AD]
  · have E := congrArg (ell' * ·) A0
    nlinarith only [hA',AA,E]

theorem alternatingCut_fixed_twoThirds (d : ℕ) : alternatingCut d (2/3)=2/3 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [alternatingCut,ih]; norm_num

theorem terminal_AB (N : CentralNumerators) (k : ℕ) :
    N.A k (alternatingCut k 1)+N.B k (alternatingCut k 0)=N.A k (2/3)+N.B k (2/3) := by
  let H := numeratorNormalize (2*k+2) N.link
  have E := atomicQuotaMass_alternating_sub H k (k+2) k
    (s:=1) (t:=2/3) (by norm_num) (by norm_num) le_rfl (by omega)
  have E' := atomicQuotaMass_alternating_sub H (k+1) (k+1) k
    (s:=2/3) (t:=0) (by norm_num) (by norm_num) (by omega) (by omega)
  rw [alternatingCut_fixed_twoThirds,Nat.sub_self,show k+2-k=2 by omega,
    atomicQuotaMass_zero_success,atomicQuotaMass_zero_success] at E
  norm_num at E
  rw [alternatingCut_fixed_twoThirds,show k+1-k=1 by omega,atomicQuotaMass_zero,sub_zero,
    atomicQuotaMass_rec H 0 0 (2/3),ite_eq_right (by norm_num : ¬ (2/3:ℚ)≤1/2),
    show 2*(2/3:ℚ)-1=1/3 by norm_num] at E'
  have H0 : atomicQuotaMass H 1 0 (1/3)=0 := by
    norm_num [atomicQuotaMass,Finset.sum_range_succ,atomicQuotaLayer]
  have HW : quotaWeight H 0 1 = coeff 0 H := by simp [quotaWeight,phi]
  rw [H0,add_zero,HW,coeff_zero_eq_constantCoeff] at E'
  unfold A B numeratorAtomicMass
  rw [show k+(k+2)=2*k+2 by omega,show k+1+(k+1)=2*k+2 by omega]
  dsimp only [H] at E E'
  linarith only [E,E']

theorem terminal_G_le (N : CentralNumerators) (k : ℕ) {s : ℚ} (hs : 0≤s ∧ s≤1)
    (hB : CoeffNN (numeratorNormalize (2*k+2) N.link)) :
    N.B k (alternatingCut k s)+N.B k (1-alternatingCut k s)≤N.G k k := by
  let H := numeratorNormalize (2*k+2) N.link
  have E := atomicQuotaMass_alternating_sub H (k+1) (k+1) k hs (t:=0) (by norm_num) (by omega) (by omega)
  have E' := atomicQuotaMass_alternating_compl_sub H (k+1) (k+1) k hs (t:=0)
    (by norm_num) (by omega) (by omega)
  rw [show k+1-k=1 by omega,atomicQuotaMass_zero,sub_zero] at E
  rw [show k+1-k=1 by omega,sub_zero,atomicQuotaMass_one] at E'
  let W := quotaWeight H 1 1
  have Hs := atomicQuotaMass_bounds_prefix (p:=1) (q:=1) (fun i _ => hB i) s
  have Hs' := atomicQuotaMass_bounds_prefix (p:=1) (q:=1) (fun i _ => hB i) (1-s)
  have C : atomicQuotaMass H 1 1 s+atomicQuotaMass H 1 1 (1-s)≤W := by
    rcases eq_or_lt_of_le (Hs.1.trans Hs.2) with H0|H0
    · change 0=W at H0
      linarith only [Hs.2,Hs'.2,H0]
    · have Hr := atomicQuotaMass_complement (p:=1) (q:=1) (p':=1) (q':=1)
        (fun i _ => hB i) (fun i _ => hB i) hs le_rfl le_rfl
      apply le_of_mul_le_mul_right _ H0
      nlinarith only [Hr]
  rw [N.G_at_left k k le_rfl]
  unfold B numeratorAtomicMass
  rw [show k+1+(k+1)=2*k+2 by omega]
  change _ ≤ _
  dsimp only [W,H] at C E E'
  linarith only [E,E',C]

theorem terminal_V_eq (N : CentralNumerators) (k : ℕ) {s : ℚ} (hs₀ : 0≤s) (hs : s<1) :
    N.C k (alternatingCut k s)=N.V k k := by
  let H := numeratorNormalize (k+(k+2)) N.branches
  have E := atomicQuotaMass_alternating_sub H k (k+2) k ⟨hs₀,hs.le⟩ (t:=0)
    (by norm_num) le_rfl (by omega)
  rw [Nat.sub_self,atomicQuotaMass_zero_success,ite_eq_right (not_le_of_gt hs),
    atomicQuotaMass_zero,sub_zero] at E
  exact sub_eq_zero.mp E

theorem atomic_two_success_no_fail_le (H : ℚ⟦X⟧) (hH : 0≤coeff 0 H)
    {s : ℚ} (hs : s≤1/3) : atomicQuotaMass H 2 0 s≤coeff 0 H := by
  rw [atomicQuotaMass,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
  norm_num [atomicQuotaLayer]
  have h0 : ¬(1:ℚ)≤s := by linarith
  have h1 : ¬(1:ℚ)≤2*s := by linarith
  simp only [ite_eq_right h0,ite_eq_right h1,add_zero]
  split
  · simp
  · simpa only [coeff_zero_eq_constantCoeff] using hH

theorem atomic_one_success_one_fail_zero (H : ℚ⟦X⟧) {s : ℚ} (hs : s≤1/3) :
    atomicQuotaMass H 1 1 s=0 := by
  rw [atomicQuotaMass_rec H 0 0 s,ite_eq_left (by linarith : s≤1/2),atomicQuotaMass_zero_success,
    ite_eq_right (by linarith : ¬1≤2*s)]

theorem terminal_U_le (N : CentralNumerators) (k : ℕ) {s : ℚ}
    (hs : (2/3:ℚ)≤s ∧ s≤1) (hB : 0≤coeff 0 (numeratorNormalize (2*k+2) N.link)) :
    N.A k (alternatingCut k s)+N.D k (1-alternatingCut k s)≤N.U k k := by
  rcases eq_or_lt_of_le hs.2 with rfl|hs1
  · exact le_rfl
  have h0 : 0≤s := by linarith [hs.1]
  have h1 : 1-s≤1/3 := by linarith [hs.1]
  let H := numeratorNormalize (2*k+2) N.link
  let K := numeratorNormalize (2*k+2) N.branches
  have E := atomicQuotaMass_alternating_sub H k (k+2) k ⟨h0,hs.2⟩
    (t:=1) (by norm_num) le_rfl (by omega)
  have E' := atomicQuotaMass_alternating_compl_sub H (k+2) k k ⟨h0,hs.2⟩
    (t:=1) (by norm_num) (by omega) le_rfl
  have E'' := atomicQuotaMass_alternating_compl_sub K (k+1) (k+1) k ⟨h0,hs.2⟩
    (t:=1) (by norm_num) (by omega) (by omega)
  rw [Nat.sub_self,show k+2-k=2 by omega,atomicQuotaMass_zero_success,ite_eq_right (not_le_of_gt hs1),
    atomicQuotaMass_one,zero_sub] at E
  have HE : quotaWeight H 0 2 = coeff 0 H := by simp [quotaWeight,phi]
  rw [HE] at E
  rw [show k+2-k=2 by omega,Nat.sub_self,sub_self,atomicQuotaMass_zero,sub_zero] at E'
  rw [show k+1-k=1 by omega,sub_self,atomicQuotaMass_zero,sub_zero,
    atomic_one_success_one_fail_zero K h1] at E''
  have F := atomic_two_success_no_fail_le H hB h1
  unfold U A D numeratorAtomicMass
  rw [show k+(k+2)=2*k+2 by omega,show k+2+k=2*k+2 by omega,show k+1+(k+1)=2*k+2 by omega]
  dsimp only [H,K] at E E' E'' F
  linarith only [E,E',E'',F]

end CentralNumerators

theorem forest_atomic_transition_coeffNN {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {H J : Finset V}
    (l : List V) (N : CentralNumerators)
    (hLink : N.link=geom (-1)*independenceSeries G J X)
    (hBranch : N.branches=geom (-1)*((branchDeletingDomains G H l).map (fun E => independenceSeries G E X)).sum)
    (m : ℕ) (hJ : MinRankOn G J (m+1))
    (hB : ∀ E∈branchDeletingDomains G H l,MinRankOn G E (m+1)) :
    CoeffNN (numeratorNormalize m N.link) ∧ CoeffNN (numeratorNormalize m N.branches) := by
  have E (J : Finset V) (hJ : MinRankOn G J (m+1)) :
      CoeffNN (numeratorNormalize (m+1) (independenceSeries G J X)) := by
    rw [numeratorNormalize_independence]
    apply coeffNN_forestH hG
    simpa only [IsAdmissible,Int.toNat_natCast] using hJ
  constructor
  · rw [hLink,numeratorNormalize_geom_neg_mul]
    exact E J hJ
  · rw [hBranch,numeratorNormalize_geom_neg_mul]
    let S := branchDeletingDomains G H l
    have H₀ (S : List (Finset V)) (h : ∀ E∈S,MinRankOn G E (m+1)) :
        CoeffNN (numeratorNormalize (m+1) (S.map (fun E => independenceSeries G E X)).sum) := by
      induction S with
      | nil =>
        simp only [List.map_nil,List.sum_nil,numeratorNormalize,map_zero,mul_zero]
        exact coeffNN_zero
      | cons x L ih =>
        rw [List.map_cons,List.sum_cons,numeratorNormalize_add]
        exact (E x (h x List.mem_cons_self)).add (ih fun J hJ => h J (List.mem_cons_of_mem _ hJ))
    exact H₀ S hB

#print axioms CentralNumerators.T11_on_interval
#print axioms CentralNumerators.right_interval_mass
#print axioms CentralNumerators.right_interval_compl_mass
#print axioms CentralNumerators.T12_on_interval
#print axioms forest_atomic_transition_coeffNN
#print axioms CentralNumerators.terminal_AB
#print axioms CentralNumerators.terminal_G_le
#print axioms CentralNumerators.terminal_V_eq
#print axioms CentralNumerators.terminal_U_le

end HTTrees.Exterior
