module

public import HTTrees.TreeNormalizationPathLower
public import HTTrees.TreeFirstLargeReduction

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

def decayDen (r n : ℕ) : ℕ := (n-r+2).choose (r-1)

private theorem decayDen_pos {r n : ℕ} (h : 4*r≤n) : 0<decayDen r n :=
  Nat.choose_pos (by omega)

theorem transition_order_ratio_antitone {r : ℕ} (hr : 3≤r) {m n : ℕ}
    (hm : 4*r≤m) (hn : m≤n) :
    (n : ℚ)/decayDen r n≤(m : ℚ)/decayDen r m := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    refine le_trans ?_ ih
    have HN : 4*r≤n := hm.trans h
    have D0 : (0:ℚ)<decayDen r n := by exact_mod_cast decayDen_pos HN
    have D1 : (0:ℚ)<decayDen r (n+1) := by exact_mod_cast decayDen_pos (HN.trans (Nat.le_succ n))
    have R := Nat.choose_mul_succ_eq (n-r+2) (r-1)
    rw [show n-r+2+1=n+1-r+2 by omega,show n+1-r+2-(r-1)=n-2*r+4 by omega] at R
    change decayDen r n*(n+1-r+2)=decayDen r (n+1)*(n-2*r+4) at R
    have R' : (decayDen r n : ℚ)*(↑n-↑r+3)=
        (decayDen r (n+1) : ℚ)*(↑n-2*↑r+4) := by
      have E := congrArg (fun x : ℕ => (x : ℚ)) R
      push_cast at E
      rw [Nat.cast_sub (by omega : r≤n+1),Nat.cast_sub (by omega : 2*r≤n)] at E
      push_cast at E
      simpa only [show (n:ℚ)+1-r+2=(n:ℚ)-r+3 by ring] using E
    apply (div_le_div_iff₀ D1 D0).mpr
    have nn : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
    have rr : (3:ℚ)≤r := by exact_mod_cast hr
    have nr : 4*(r:ℚ)≤n := by exact_mod_cast HN
    let x : ℚ := (n:ℚ)-2*r+4
    have hx : 0<x := by dsimp [x]; linarith
    have C : ((n:ℚ)+1)*x≤(n:ℚ)*((n:ℚ)-r+3) := by
      dsimp [x]
      nlinarith only [rr,nn,mul_nonneg nn.le (show 0≤(r:ℚ)-2 by linarith)]
    apply le_of_mul_le_mul_right _ hx
    have E := mul_le_mul_of_nonneg_right C D0.le
    push_cast
    change (((n:ℚ)+1)*(decayDen r n : ℚ))*x≤((n:ℚ)*(decayDen r (n+1) : ℚ))*x
    rw [show ((n:ℚ)*(decayDen r (n+1) : ℚ))*x=(n:ℚ)*((decayDen r n : ℚ)*((n:ℚ)-r+3)) by
      rw [mul_assoc,show x=(n:ℚ)-2*r+4 from rfl,← R']]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using E

private theorem central_step_le_four {r : ℕ} (hr : 1≤r) :
    (2*r).choose r≤4*(2*r-2).choose (r-1) := by
  let a := 2*r-2
  have E : 2*r=a+2 := by dsimp [a]; omega
  have R : r=(r-1)+1 := by omega
  have M (j : ℕ) : a.choose j≤a.choose (r-1) := by
    have H := Nat.choose_le_middle j a
    rwa [show a/2=r-1 by dsimp [a]; omega] at H
  have T (j : ℕ) : (a+1).choose j≤2*a.choose (r-1) := by
    cases j with
    | zero => have := Nat.choose_pos (show r-1≤a by dsimp [a]; omega); simp; omega
    | succ j =>
      rw [Nat.choose_succ_succ']
      have h := M j
      have h' := M (j+1)
      omega
  have X := T (r-1)
  have Y := T (r-1+1)
  have C : (2*r).choose r=(a+1).choose (r-1)+(a+1).choose (r-1+1) := by
    conv_lhs => rw [E,R]
    exact Nat.choose_succ_succ' _ _
  rw [C,show 2*r-2=a from rfl]
  omega

private theorem long_binomial_step_ge_five {r : ℕ} (hr : 1≤r) :
    5*(3*r+2).choose (r-1)≤(3*r+5).choose r := by
  let n := 3*r+2
  let k := r-1
  have nr : r=k+1 := by dsimp [k]; omega
  have T : 2*n.choose k≤n.choose (k+1) := by
    have E := Nat.choose_succ_right_eq n k
    apply Nat.le_of_mul_le_mul_right _ (show 0<k+1 by omega)
    rw [E]
    calc
      _ = 2*(k+1)*n.choose k := by ring
      _ ≤ (n-k)*n.choose k := Nat.mul_le_mul_right _ (by dsimp [k,n]; omega)
      _ = _ := Nat.mul_comm _ _
  change 5*n.choose k≤(n+3).choose r
  have E₁ : (n+3).choose r=(n+2).choose k+(n+2).choose (k+1) := by
    conv_lhs => rw [show n+3=(n+2)+1 by omega,nr]
    exact Nat.choose_succ_succ' _ _
  have E₂ : (n+2).choose (k+1)=(n+1).choose k+(n+1).choose (k+1) := Nat.choose_succ_succ' _ _
  have E₃ : (n+1).choose (k+1)=n.choose k+n.choose (k+1) := Nat.choose_succ_succ' _ _
  have U : n.choose k≤(n+1).choose k := Nat.choose_le_succ _ _
  have U' : n.choose k≤(n+2).choose k := Nat.choose_le_choose _ (by omega)
  omega

def transitionErrorMajorant (r : ℕ) : ℚ :=
  (16:ℚ)*r^2*((2*r-2).choose (r-1))/( ((r : ℚ)-2)*((3*r+2).choose (r-1)))

theorem transitionErrorMajorant_step {r : ℕ} (hr : 22≤r) :
    transitionErrorMajorant (r+1)≤transitionErrorMajorant r := by
  have R : (22:ℚ)≤r := by exact_mod_cast hr
  have N0 : (0:ℚ)<((3*r+2).choose (r-1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (show r-1≤3*r+2 by omega)
  have D0 : (0:ℚ)<((r:ℚ)-2)*((3*r+2).choose (r-1)) := mul_pos (by linarith) N0
  have D1 : (0:ℚ)<((↑(r+1):ℚ)-2)*((3*(r+1)+2).choose (r+1-1)) := by
    apply mul_pos (by push_cast; linarith)
    exact_mod_cast Nat.choose_pos (show r+1-1≤3*(r+1)+2 by omega)
  have B : (((2*(r+1)-2).choose (r+1-1) : ℕ) : ℚ)≤4*((2*r-2).choose (r-1)) := by
    exact_mod_cast (show (2*(r+1)-2).choose (r+1-1)≤4*(2*r-2).choose (r-1) by
      simpa only [show 2*(r+1)-2=2*r by omega,Nat.add_sub_cancel] using central_step_le_four (by omega : 1≤r))
  have C : 5*((3*r+2).choose (r-1) : ℚ)≤((3*(r+1)+2).choose (r+1-1)) := by
    exact_mod_cast (show 5*(3*r+2).choose (r-1)≤(3*(r+1)+2).choose (r+1-1) by
      simpa only [show 3*(r+1)+2=3*r+5 by omega,Nat.add_sub_cancel] using long_binomial_step_ge_five (by omega : 1≤r))
  have A : 4*((r:ℚ)+1)^2≤5*(r:ℚ)^2 := by
    have H := mul_nonneg (show 0≤(r:ℚ)-22 by linarith) (show 0≤(r:ℚ)+14 by linarith)
    nlinarith only [H]
  unfold transitionErrorMajorant
  apply (div_le_div_iff₀ D1 D0).mpr
  push_cast
  let a : ℚ := ((2*r-2).choose (r-1))
  let b : ℚ := ((3*r+2).choose (r-1))
  let a' : ℚ := ((2*(r+1)-2).choose (r+1-1))
  let b' : ℚ := ((3*(r+1)+2).choose (r+1-1))
  change 16*((r:ℚ)+1)^2*a'*((↑r-2)*b)≤16*(r:ℚ)^2*a*((↑r+1-2)*b')
  change a'≤4*a at B
  change 5*b≤b' at C
  have ra : 0≤a := by positivity
  have rb : 0≤b := by positivity
  have rb' : 0≤b' := by positivity
  have T : ((r:ℚ)+1)^2*a'≤5*(r:ℚ)^2*a :=
    (mul_le_mul_of_nonneg_left B (sq_nonneg _)).trans (by
      have U := mul_le_mul_of_nonneg_right A ra
      simpa only [mul_assoc,mul_left_comm,mul_comm] using U)
  have DC : ((r:ℚ)-2)*(5*b)≤((r:ℚ)+1-2)*b' :=
    (mul_le_mul_of_nonneg_left C (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) rb')
  calc
    _ = 16*(((r:ℚ)+1)^2*a')*((↑r-2)*b) := by ring
    _ ≤ 16*(5*(r:ℚ)^2*a)*((↑r-2)*b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left T (by norm_num)) (by
        exact mul_nonneg (by linarith) rb)
    _ = 16*(r:ℚ)^2*a*((↑r-2)*(5*b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left DC (by positivity)

theorem transitionErrorMajorant_le_at {r m : ℕ} (hm : 22≤m) (hr : m≤r) :
    transitionErrorMajorant r≤transitionErrorMajorant m := by
  induction r,hr using Nat.le_induction with
  | base => exact le_rfl
  | succ r h ih => exact (transitionErrorMajorant_step (hm.trans h)).trans ih

theorem transitionErrorMajorant_bounds {r : ℕ} (hr : 22≤r) :
    transitionErrorMajorant r<12/10000 ∧ (29≤r → transitionErrorMajorant r<5/100000) := by
  exact ⟨(lt_of_le_of_lt (transitionErrorMajorant_le_at (by decide : 22≤22) hr) (by decide +kernel)),
    fun h => (lt_of_le_of_lt (transitionErrorMajorant_le_at (by decide : 22≤29) h) (by decide +kernel))⟩

theorem forest_R2_error {n r : ℕ} (hr : 22≤r) (hn : 4*r≤n)
    {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic) (hm : IsAdmissible G Finset.univ (2*(r:ℤ))) :
    let P := momentL G Finset.univ r X
    let e := standardTransitionError (r-2)
    2*(r:ℚ)*e*n/(((r:ℚ)-2)*P)≤transitionErrorMajorant r := by
  let P := momentL G Finset.univ r X
  let e := standardTransitionError (r-2)
  have PP : (1/2:ℚ)*(decayDen r n : ℚ)≤P := by
    have H := forest_normalization_ge_half_path hG (D:=Finset.univ) (by omega : 0<r) hm
    simpa only [Finset.card_univ,Fintype.card_fin,show n+1-(r-1)=n-r+2 by omega,decayDen] using H
  have E : e=((2*r-2).choose (r-1) : ℚ) := by
    rw [show e=standardTransitionError (r-2) from rfl,standardTransitionError,
      show 2*(r-2)+2=2*r-2 by omega,show r-2+1=r-1 by omega]
  have R : (22:ℚ)≤r := by exact_mod_cast hr
  have bpos : (0:ℚ)<decayDen r n := by exact_mod_cast decayDen_pos hn
  have n0 : (0:ℚ)≤n := by positivity
  have e0 : 0≤e := by rw [E]; positivity
  have d0 : 0<(r:ℚ)-2 := by linarith
  have Qp : (0:ℚ)<((3*r+2).choose (r-1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (show r-1≤3*r+2 by omega)
  have H := transition_order_ratio_antitone (r:=r) (m:=4*r) (n:=n) (by omega) le_rfl hn
  have H' : (n:ℚ)/decayDen r n≤4*r/((3*r+2).choose (r-1) : ℚ) := by
    simpa only [decayDen,show 4*r-r+2=3*r+2 by omega,Nat.cast_mul,Nat.cast_ofNat] using H
  change 2*(r:ℚ)*e*n/(((r:ℚ)-2)*P)≤transitionErrorMajorant r
  calc
    _ ≤ 2*(r:ℚ)*e*n/(((r:ℚ)-2)*(1/2:ℚ)*decayDen r n) := by
      apply div_le_div_of_nonneg_left (by positivity)
      · positivity
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left PP d0.le
    _ = (4*(r:ℚ)*e/((r:ℚ)-2))*((n:ℚ)/decayDen r n) := by
      field_simp [d0.ne',bpos.ne'] <;> ring
    _ ≤ (4*(r:ℚ)*e/((r:ℚ)-2))*(4*r/((3*r+2).choose (r-1) : ℚ)) :=
      mul_le_mul_of_nonneg_left H' (by positivity)
    _ = _ := by
      rw [E,transitionErrorMajorant]
      field_simp [d0.ne',Qp.ne'] <;> ring

#print axioms transitionErrorMajorant_bounds
#print axioms forest_R2_error

end HTTrees.Exterior
