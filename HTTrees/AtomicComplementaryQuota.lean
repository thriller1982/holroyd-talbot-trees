module

public import HTTrees.AtomicAlternatingCuts
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

theorem atomicQuotaLayer_right_rescale (k b : ℕ) {s : ℚ} (hs : 0≤s) :
    atomicQuotaLayer (k+1) (b+1) ((1+s)/2)= ((k+(b+1)).choose k : ℚ)+atomicQuotaLayer (k+1) b s := by
  rcases eq_or_lt_of_le hs with rfl|hs
  · rw [show (1+(0:ℚ))/2=1/2 by norm_num,atomicQuotaLayer,ite_eq_left le_rfl,
      show 2*(1/2:ℚ)=1 by norm_num,atomicQuotaLayer_one,atomicQuotaLayer_zero,add_zero]
  · rw [atomicQuotaLayer,ite_eq_right (by linarith : ¬(1+s)/2≤1/2),
      show 2*((1+s)/2)-1=s by ring]

private theorem choose_complement_rat (p q : ℕ) :
    ((p+q).choose p : ℚ) = ((q+p).choose q : ℚ) := by
  rw [Nat.add_comm q p]
  exact_mod_cast (Nat.choose_symm_add (a:=p) (b:=q))

theorem atomicQuotaLayer_complement {s : ℚ} (hs0 : 0≤s) (hs1 : s≤1) (p q : ℕ) :
    atomicQuotaLayer p q s + atomicQuotaLayer q p (1-s) ≤ ((p+q).choose p : ℚ) := by
  induction n : p+q using Nat.strong_induction_on generalizing p q s with
  | ind N ih =>
    have Hzero (b : ℕ) (u : ℚ) : atomicQuotaLayer 0 b u=if 1≤u then 1 else 0 := by
      cases b <;> simp [atomicQuotaLayer]
    have Hswap (p q : ℕ) (s : ℚ) (H : atomicQuotaLayer q p (1-s)+
        atomicQuotaLayer p q (1-(1-s))≤((q+p).choose q : ℚ)) :
        atomicQuotaLayer p q s+atomicQuotaLayer q p (1-s)≤((p+q).choose p : ℚ) := by
      rw [show 1-(1-s)=s by ring] at H
      rw [choose_complement_rat p q,add_comm]
      exact H
    have Hbase (q : ℕ) (s : ℚ) (hs : s≤1) :
        atomicQuotaLayer 0 q s+atomicQuotaLayer q 0 (1-s)≤((0+q).choose 0 : ℚ) := by
      rw [Hzero,atomicQuotaLayer]
      by_cases h : 1≤s
      · have E : s=1 := le_antisymm hs h
        rw [E]
        norm_num
      · simp only [ite_eq_right h,Nat.choose_zero_right,Nat.cast_one,zero_add]
        split <;> norm_num
    have Hstep (p q : ℕ) (u : ℚ) (hu : 0≤u) (hu' : u≤1/2) (he : p+1+(q+1)=N) :
        atomicQuotaLayer (p+1) (q+1) u+atomicQuotaLayer (q+1) (p+1) (1-u)≤
          ((p+1+(q+1)).choose (p+1) : ℚ) := by
      have E := ih (p+(q+1)) (by omega) (by linarith : 0≤2*u) (by linarith : 2*u≤1) p (q+1) rfl
      rw [atomicQuotaLayer,ite_eq_left hu',show 1-u=(1+(1-2*u))/2 by ring,
        atomicQuotaLayer_right_rescale q p (by linarith)]
      have HC : ((p+1+(q+1)).choose (p+1) : ℚ) =
          ((p+(q+1)).choose p : ℚ)+((q+(p+1)).choose q : ℚ) := by
        rw [show p+1+(q+1)=p+(q+1)+1 by omega,Nat.choose_succ_succ,Nat.cast_add,
          choose_complement_rat (q:=p+1) q]
        rw [show p+(q+1)=p+1+q by omega]
      rw [HC]
      linarith only [E]
    cases p with
    | zero => rw [← n]; exact Hbase q s hs1
    | succ p =>
      cases q with
      | zero => rw [← n]; exact Hswap _ _ _ (Hbase (p+1) (1-s) (by linarith))
      | succ q =>
        rw [← n]
        by_cases h : s≤1/2
        · exact Hstep p q s hs0 h n
        · exact Hswap _ _ _ (Hstep q p (1-s) (by linarith) (by linarith) (by omega))

noncomputable def atomicLayerFraction (p q : ℕ) (s : ℚ) : ℚ :=
  atomicQuotaLayer p q s / ((p+q).choose p : ℚ)

theorem atomicLayerFraction_bounds (p q : ℕ) (s : ℚ) :
    0≤atomicLayerFraction p q s ∧ atomicLayerFraction p q s≤1 := by
  have hp : (0:ℚ)<((p+q).choose p : ℚ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_right p q)
  exact ⟨div_nonneg (atomicQuotaLayer_bounds p q s).1 hp.le,
    (div_le_iff₀ hp).mpr (by simpa using (atomicQuotaLayer_bounds p q s).2)⟩

theorem atomicLayerFraction_recur (p q : ℕ) (s : ℚ) :
    atomicLayerFraction (p+1) (q+1) s =
    if s≤1/2 then ((p+1 : ℕ) : ℚ)/(p+1+(q+1) : ℕ) * atomicLayerFraction p (q+1) (2*s)
    else 1-(((q+1 : ℕ) : ℚ)/(p+1+(q+1) : ℕ))*(1-atomicLayerFraction (p+1) q (2*s-1)) := by
  have E := Nat.add_one_mul_choose_eq (p+(q+1)) p
  have E' := Nat.choose_mul_succ_eq (p+1+q) (p+1)
  rw [show p+1+q+1=p+1+(q+1) by omega,show p+1+(q+1)-(p+1)=q+1 by omega] at E'
  have HC (i j : ℕ) : (0:ℚ)<((i+j).choose i : ℚ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_right i j)
  have he₁ : ((p+1+(q+1) : ℕ) : ℚ)*((p+(q+1)).choose p : ℚ) =
      ((p+1 : ℕ) : ℚ)*((p+1+(q+1)).choose (p+1) : ℚ) := by
    exact_mod_cast (by simpa only [show p+(q+1)+1=p+1+(q+1) by omega] using (E.trans (Nat.mul_comm _ _)))
  have he₂ : ((p+1+(q+1) : ℕ) : ℚ)*((p+1+q).choose (p+1) : ℚ) =
      ((q+1 : ℕ) : ℚ)*((p+1+(q+1)).choose (p+1) : ℚ) := by
    exact_mod_cast ((Nat.mul_comm _ _).trans (E'.trans (Nat.mul_comm _ _)))
  have he₃ : ((p+1+(q+1)).choose (p+1) : ℚ) =
      ((p+(q+1)).choose p : ℚ)+((p+1+q).choose (p+1) : ℚ) := by
    rw [show p+1+(q+1)=p+(q+1)+1 by omega,Nat.choose_succ_succ,Nat.cast_add,
      show p+(q+1)=p+1+q by omega]
  have d0 : (((p+1+(q+1):ℕ):ℚ)) ≠ 0 := by positivity
  have d1 := (HC (p+1) (q+1)).ne'
  have d2 := (HC p (q+1)).ne'
  have d3 := (HC (p+1) q).ne'
  have HL := (div_eq_div_iff d1 d0).2 (by linarith only [he₁] :
    ((p+(q+1)).choose p : ℚ)*((p+1+(q+1) : ℕ) : ℚ) =
      ((p+1 : ℕ) : ℚ)*((p+1+(q+1)).choose (p+1) : ℚ))
  have HR := (div_eq_div_iff d1 d0).2 (by linarith only [he₂] :
    ((p+1+q).choose (p+1) : ℚ)*((p+1+(q+1) : ℕ) : ℚ) =
      ((q+1 : ℕ) : ℚ)*((p+1+(q+1)).choose (p+1) : ℚ))
  unfold atomicLayerFraction
  rw [atomicQuotaLayer]
  split
  · rw [← HL]
    field_simp
  · rw [← HR]
    field_simp
    linarith only [he₃]

theorem atomicLayerFraction_zero_success (b : ℕ) (s : ℚ) :
    atomicLayerFraction 0 b s = if 1≤s then 1 else 0 := by
  cases b <;> simp [atomicLayerFraction,atomicQuotaLayer]

theorem atomicLayerFraction_zero_failures (p : ℕ) (s : ℚ) :
    atomicLayerFraction p 0 s = if 1≤(2:ℚ)^p*s then 1 else 0 := by
  simp [atomicLayerFraction,atomicQuotaLayer]

theorem atomicLayerFraction_add_failure (p q : ℕ) (s : ℚ) :
    atomicLayerFraction p (q+1) s≤atomicLayerFraction p q s := by
  induction n : p+q using Nat.strong_induction_on generalizing p q s with
  | ind N ih =>
    cases p with
    | zero => rw [atomicLayerFraction_zero_success,atomicLayerFraction_zero_success]
    | succ p =>
      cases q with
      | zero =>
        rw [atomicLayerFraction_zero_failures]
        split
        · exact (atomicLayerFraction_bounds _ _ _).2
        · rename_i h
          have hs : s≤1/2 := by
            by_contra ht
            have ht' := lt_of_not_ge ht
            have he : (1:ℚ)≤2^p := one_le_pow₀ (by norm_num)
            have H := mul_le_mul_of_nonneg_right he (show 0≤2*s by linarith)
            rw [one_mul,← mul_assoc,← pow_succ] at H
            exact h (by linarith)
          rw [atomicLayerFraction_recur,ite_eq_left hs]
          have E := ih p (by omega) p 0 (2*s) rfl
          rw [atomicLayerFraction_zero_failures] at E
          have h' : ¬1≤(2:ℚ)^p*(2*s) := by simpa only [← mul_assoc,← pow_succ] using h
          rw [ite_eq_right h'] at E
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) E
      | succ q =>
        rw [atomicLayerFraction_recur p (q+1) s,atomicLayerFraction_recur p q s]
        by_cases hs : s≤1/2
        · rw [ite_eq_left hs,ite_eq_left hs]
          apply mul_le_mul
          · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact_mod_cast (show p+1+(q+1)≤p+1+(q+1+1) by omega)
          · exact ih (p+q+1) (by omega) p (q+1) (2*s) (by omega)
          · exact (atomicLayerFraction_bounds _ _ _).1
          · positivity
        · rw [ite_eq_right hs,ite_eq_right hs]
          apply sub_le_sub_left
          apply mul_le_mul
          · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
            push_cast
            nlinarith
          · exact sub_le_sub_left (ih (p+1+q) (by omega) (p+1) q (2*s-1) rfl) 1
          · exact sub_nonneg.mpr (atomicLayerFraction_bounds _ _ _).2
          · positivity

theorem atomicLayerFraction_antitone_failure (p : ℕ) (s : ℚ) :
    Antitone (fun q => atomicLayerFraction p q s) :=
  antitone_nat_of_succ_le (fun q => atomicLayerFraction_add_failure p q s)

theorem atomicLayerFraction_complement {s : ℚ} (hs0 : 0≤s) (hs1 : s≤1)
    {p q p' q' : ℕ} (h : p≤q') (h' : p'≤q) :
    atomicLayerFraction p q s+atomicLayerFraction p' q' (1-s)≤1 := by
  apply (add_le_add (atomicLayerFraction_antitone_failure p s h')
    (atomicLayerFraction_antitone_failure p' (1-s) h)).trans
  dsimp only [atomicLayerFraction]
  rw [← choose_complement_rat p p',← add_div]
  exact (div_le_iff₀ (by exact_mod_cast Nat.choose_pos (Nat.le_add_right p p'))).mpr
    (by simpa using atomicQuotaLayer_complement hs0 hs1 p p')

noncomputable def atomicLayerWeight (H : ℚ⟦X⟧) (p q i : ℕ) : ℚ :=
  coeff i H * (((p-i+q).choose (p-i) : ℕ) : ℚ)

theorem quotaWeight_eq_sum_layers (H : ℚ⟦X⟧) (p q : ℕ) :
    quotaWeight H p q = ∑ i∈Finset.range (p+1),atomicLayerWeight H p q i := by
  unfold quotaWeight phi atomicLayerWeight
  apply Finset.sum_congr rfl
  intro i hi
  rw [show p+q-i=p-i+q by have := Finset.mem_range.mp hi; omega]

theorem atomicQuotaMass_eq_sum_layers (H : ℚ⟦X⟧) (p q : ℕ) (s : ℚ) :
    atomicQuotaMass H p q s =
      ∑ i∈Finset.range (p+1),atomicLayerWeight H p q i*atomicLayerFraction (p-i) q s := by
  unfold atomicQuotaMass atomicLayerWeight atomicLayerFraction
  apply Finset.sum_congr rfl
  intro i hi
  have E : (((p-i+q).choose (p-i) : ℕ) : ℚ)≠0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right (p-i) q)).ne'
  field_simp [E]

/-- Complementary tails are disjoint in normalized mass, including
finite mixtures and equality endpoints. The cross-multiplied statement
requires no convention for an empty layer. -/
theorem atomicQuotaMass_complement {H K : ℚ⟦X⟧} {p q p' q' : ℕ} {s : ℚ}
    (hH : ∀ i≤p, 0≤coeff i H) (hK : ∀ i≤p', 0≤coeff i K)
    (hs : 0≤s ∧ s≤1) (h : p≤q') (h' : p'≤q) :
    atomicQuotaMass H p q s*quotaWeight K p' q' +
      quotaWeight H p q*atomicQuotaMass K p' q' (1-s)≤
        quotaWeight H p q*quotaWeight K p' q' := by
  rw [atomicQuotaMass_eq_sum_layers,atomicQuotaMass_eq_sum_layers,
    quotaWeight_eq_sum_layers,quotaWeight_eq_sum_layers]
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  have HE := atomicLayerFraction_complement hs.1 hs.2
    (show p-j≤q' by omega) (show p'-i≤q by omega)
  have HI : 0≤atomicLayerWeight H p q j := by
    exact mul_nonneg (hH j (by have := Finset.mem_range.mp hj; omega)) (by positivity)
  have HJ : 0≤atomicLayerWeight K p' q' i := by
    exact mul_nonneg (hK i (by have := Finset.mem_range.mp hi; omega)) (by positivity)
  have Hres := mul_le_mul_of_nonneg_left HE (mul_nonneg HI HJ)
  rw [mul_add,mul_one] at Hres
  convert Hres using 1; ring

theorem atomicQuotaMass_bounds_prefix {H : ℚ⟦X⟧} {p q : ℕ}
    (hH : ∀ i≤p, 0≤coeff i H) (s : ℚ) :
    0≤atomicQuotaMass H p q s ∧ atomicQuotaMass H p q s≤quotaWeight H p q := by
  rw [atomicQuotaMass_eq_sum_layers,quotaWeight_eq_sum_layers]
  have hw (i : ℕ) (hi : i∈Finset.range (p+1)) : 0≤atomicLayerWeight H p q i :=
    mul_nonneg (hH i (by have := Finset.mem_range.mp hi; omega)) (by positivity)
  refine ⟨Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (atomicLayerFraction_bounds _ _ _).1,
    Finset.sum_le_sum fun i hi => ?_⟩
  simpa using mul_le_mul_of_nonneg_left (atomicLayerFraction_bounds (p-i) q s).2 (hw i hi)

theorem complementary_interp_scalar {A B C a b c : ℚ}
    (ha : 0≤a ∧ a≤A) (hb : 0≤b ∧ b≤B) (hc : 0≤c ∧ c≤C)
    (hAC : a*C+A*c≤A*C) (hBC : b*C+B*c≤B*C) :
    ∃ ell : ℚ, 0≤ell ∧ ell≤1 ∧ a≤ell*A ∧ b≤ell*B ∧ c≤(1-ell)*C := by
  let x := a/A
  let y := b/B
  have H (A a : ℚ) (ha : 0≤a ∧ a≤A) (h : a*C+A*c≤A*C) :
      0≤a/A ∧ a/A≤1 ∧ a=(a/A)*A ∧ c≤(1-a/A)*C := by
    rcases eq_or_lt_of_le (ha.1.trans ha.2) with h0|h0
    · have hA : A=0 := h0.symm
      have ha0 : a=0 := by linarith
      simp [hA,ha0,hc.2]
    · have hA : A≠0 := h0.ne'
      refine ⟨div_nonneg ha.1 h0.le,(div_le_iff₀ h0).mpr (by simpa using ha.2),
        (div_mul_cancel₀ _ hA).symm,?_⟩
      have H' := div_mul_cancel₀ a hA
      apply (le_of_mul_le_mul_right _ h0)
      have E := congrArg (fun z : ℚ => z*C) H'
      nlinarith only [E,h]
  obtain ⟨hx0,hx1,hx,hxc⟩ := H A a ha hAC
  obtain ⟨hy0,hy1,hy,hyc⟩ := H B b hb hBC
  refine ⟨max x y,hx0.trans (le_max_left _ _),max_le hx1 hy1,?_,?_,?_⟩
  · rw [hx]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (ha.1.trans ha.2)
  · rw [hy]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hb.1.trans hb.2)
  · rcases le_total x y with h|h
    · simpa only [max_eq_right h,y] using hyc
    · simpa only [max_eq_left h,x] using hxc

noncomputable def atomicLossParameter (A a : ℚ) : ℚ := if A=0 then 1 else 1-a/A

theorem atomicLossParameter_antitone (A : ℚ) (hA : 0≤A) :
    Antitone (atomicLossParameter A) := by
  intro x y h
  by_cases H : A=0
  · simp [atomicLossParameter,H]
  · simp only [atomicLossParameter,ite_eq_right H]
    exact sub_le_sub_left (div_le_div_of_nonneg_right h hA) _

/-- Use the normalized loss at the right cut as the interpolation
parameter. If that layer is empty, the full gain is a valid bound. -/
theorem complementary_interp_right_scalar {A B C a b c : ℚ}
    (ha : 0≤a ∧ a≤A) (hb : 0≤b ∧ b≤B) (hc : 0≤c ∧ c≤C)
    (hAB : a*B+A*b≤A*B) (hAC : a*C+A*c≤A*C) :
    let ell := atomicLossParameter A a
    0≤ell ∧ ell≤1 ∧ a=(1-ell)*A ∧ b≤ell*B ∧ c≤ell*C := by
  rcases eq_or_lt_of_le (ha.1.trans ha.2) with H|H
  · have hA : A=0 := H.symm
    have h' : a=0 := by linarith
    simp [atomicLossParameter,hA,h',hb.2,hc.2]
  · let ell := 1-a/A
    have E₀ : a/A≤1 := (div_le_iff₀ H).mpr (by simpa using ha.2)
    have E₁ : 0≤a/A := div_nonneg ha.1 H.le
    have E₂ : (a/A)*A=a := div_mul_cancel₀ _ H.ne'
    have EE (B b : ℚ) (h : a*B+A*b≤A*B) : b≤ell*B := by
      apply le_of_mul_le_mul_right _ H
      have E := congrArg (fun z : ℚ => z*B) E₂
      dsimp only [ell]
      nlinarith only [E,h]
    simp only [atomicLossParameter,ite_eq_right H.ne']
    refine ⟨sub_nonneg.mpr E₀,by linarith only [E₁],?_,EE B b hAB,EE C c hAC⟩
    simpa only [ell,sub_sub_cancel] using E₂.symm

/-- The arithmetic of the right-hand comparison after separating the
returning link component and the additional branch component. -/
theorem complementary_interp_T12_scalar {A B C R a b x y z : ℚ}
    (ha : 0≤a ∧ a≤A) (hb : 0≤b ∧ b≤B)
    (hx : 0≤x ∧ x≤C) (hy : 0≤y ∧ y≤R) (hz : 0≤z ∧ z≤A)
    (hAz : a*A+A*z≤A*A) (hAx : a*C+A*x≤A*C)
    (hBx : b*C+B*x≤B*C) (hBy : b*R+B*y≤B*R) :
    (let ell := atomicLossParameter B b;
      0≤ell ∧ ell≤1 ∧ a-A+z+x≤ell*C ∧ b-B+y≤ell*(R-B)) ∧
    (let ell := atomicLossParameter A a;
      0≤ell ∧ ell≤1 ∧ a-A+z+x≤ell*C ∧ a-A= -ell*A) := by
  have HAz : a+z≤A := by
    rcases eq_or_lt_of_le (ha.1.trans ha.2) with H|H
    · linarith only [H,ha.2,hz.2]
    · apply le_of_mul_le_mul_right _ H
      nlinarith only [hAz]
  obtain ⟨h0,h1,hb',he₁,he₂⟩ := complementary_interp_right_scalar hb hx hy hBx hBy
  obtain ⟨h0',h1',ha',he₃,_⟩ := complementary_interp_right_scalar ha hx hx hAx hAx
  exact ⟨⟨h0,h1,by linarith only [HAz,he₁],by nlinarith only [hb',he₂]⟩,
    ⟨h0',h1',by linarith only [HAz,he₃],by nlinarith only [ha']⟩⟩

#print axioms atomicQuotaLayer_complement
#print axioms atomicLayerFraction_recur
#print axioms atomicLayerFraction_complement
#print axioms atomicQuotaMass_complement
#print axioms complementary_interp_scalar
#print axioms complementary_interp_right_scalar
#print axioms complementary_interp_T12_scalar

end HTTrees.ForestAnalytic
