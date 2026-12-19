module

public import HTTrees.CentralQuotaForest
public import HTTrees.MomentBinom

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

private def centralBinom (r : ℕ) : ℚ := ((2*r-2).choose (r-1) : ℚ)

private def centralChoose (r j : ℕ) : ℚ := chooseMoment (2*r-1) (r-1) j

private theorem centralChoose_zero_bound {r : ℕ} (hr : 62≤r) :
    (49/25 : ℚ)*centralBinom r ≤ centralChoose r 0 := by
  have H := Nat.add_one_mul_choose_eq (2*r-2) (r-1)
  have he₁ : 2*r-2+1=2*r-1 := by omega
  have he₂ : r-1+1=r := by omega
  have hsym : (2*r-1).choose r=(2*r-1).choose (r-1) := by
    have H := Nat.choose_symm (n:=2*r-1) (k:=r-1) (by omega)
    rw [show 2*r-1-(r-1)=r by omega] at H
    exact H
  rw [he₁,he₂,hsym] at H
  have HH : ((2*r-1 : ℕ) : ℚ)*centralBinom r = centralChoose r 0*(r : ℚ) := by
    unfold centralBinom centralChoose
    rw [chooseMoment_zero]
    exact_mod_cast H
  rw [Nat.cast_sub (by omega : 1≤2*r),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at HH
  have hr' : (62 : ℚ)≤r := by exact_mod_cast hr
  have HD : 0≤centralBinom r := by unfold centralBinom; positivity
  apply (mul_le_mul_iff_left₀ (show (0 : ℚ)<r by positivity)).mp
  calc
    _ = ((49/25)*(r : ℚ))*centralBinom r := by ring
    _ ≤ (2*(r : ℚ)-1)*centralBinom r := mul_le_mul_of_nonneg_right (by linarith) HD
    _ = _ := HH

private theorem centralChoose_step_bound {r j : ℕ} (hr : 62≤r) (hj : j≤3)
    {c : ℚ} (hc : 0≤c) (hb : 2*c*(r : ℚ)≤(r : ℚ)-1-j) :
    c*centralChoose r j≤centralChoose r (j+1) := by
  have H := chooseMoment_succ_mul (n:=2*r-1) (K:=r-1) (j:=j) (by omega)
  change centralChoose r (j+1)*((2*r-1-j : ℕ) : ℚ) =
    centralChoose r j*((r-1-j : ℕ) : ℚ) at H
  push_cast [Nat.cast_sub (by omega : j≤2*r-1),Nat.cast_sub (by omega : 1≤2*r),
    Nat.cast_sub (by omega : j≤r-1),Nat.cast_sub (by omega : 1≤r)] at H
  have HN (l : ℕ) : 0≤centralChoose r l := by
    unfold centralChoose chooseMoment
    split <;> positivity
  have hr' : (0 : ℚ)<2*(r : ℚ) := by positivity
  apply (mul_le_mul_iff_left₀ hr').mp
  calc
    _ = (2*c*(r : ℚ))*centralChoose r j := by ring
    _ ≤ ((r : ℚ)-1-j)*centralChoose r j := mul_le_mul_of_nonneg_right hb (HN _)
    _ = centralChoose r (j+1)*(2*(r : ℚ)-1-j) := by rw [H]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by have hj0 : (0 : ℚ) ≤ j := Nat.cast_nonneg j; linarith) (HN _)

private theorem centralChoose_four_bound {r : ℕ} (hr : 62≤r) :
    (49/25*49/100*12/25*19/40*93/200 : ℚ)*centralBinom r≤centralChoose r 4 := by
  have hr' : (62 : ℚ)≤r := by exact_mod_cast hr
  have H0 := centralChoose_zero_bound hr
  have H1 := centralChoose_step_bound (j:=0) hr (by decide) (c:=49/100) (by norm_num) (by push_cast; linarith)
  have H2 := centralChoose_step_bound (j:=1) hr (by decide) (c:=12/25) (by norm_num) (by push_cast; linarith)
  have H3 := centralChoose_step_bound (j:=2) hr (by decide) (c:=19/40) (by norm_num) (by push_cast; linarith)
  have H4 := centralChoose_step_bound (j:=3) hr (by decide) (c:=93/200) (by norm_num) (by push_cast; linarith)
  linarith only [H0,H1,H2,H3,H4]

private theorem centralGrowth_four_bound {r : ℕ} (hr : 62≤r) :
    (2*(19/20)*(3/5)*(7/16) : ℚ)*(r : ℚ)^4 ≤ centralGrowth (2*(r : ℚ)) 4 := by
  have hr' : (62 : ℚ)≤r := by exact_mod_cast hr
  unfold centralGrowth
  rw [Finset.prod_range_succ,Finset.prod_range_succ,Finset.prod_range_succ,Finset.prod_range_succ]
  norm_num [Finset.prod_range_zero]
  have hi : ∀ i≤3, (0 : ℚ)≤2*(r : ℚ)-5*(i : ℕ) := by
    intro i hi
    have H : (i : ℚ)≤3 := by exact_mod_cast hi
    linarith
  have H0 : (0 : ℚ)≤2*(r : ℚ) := by positivity
  have H1 : (0 : ℚ)≤2*(r : ℚ)-5 := by linarith
  have H2 : (0 : ℚ)≤2*(r : ℚ)-10 := by linarith
  have H3 : (0 : ℚ)≤2*(r : ℚ)-15 := by linarith
  simp only [max_eq_left H0,max_eq_left H1,max_eq_left H2,max_eq_left H3]
  calc
    _ = (2*(r : ℚ))*((19/20)*(r : ℚ))*((3/5)*(r : ℚ))*((7/16)*(r : ℚ)) := by ring
    _ ≤ _ := by gcongr <;> linarith

/-- The fourth central-growth term alone dominates three cubic copies
of the central binomial coefficient for r ≥ 62. -/
theorem forest_centralCost_cubic_error {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (D : Finset V) {r : ℕ}
    (hr : 62≤r) (hm : IsAdmissible G D (2*r)) (hD : 4*r≤D.card) :
    (3 : ℚ)*(r : ℚ)^3*((2*r-2).choose (r-1) : ℚ) < momentL G D r X := by
  let c : ℚ := 49/25*49/100*12/25*19/40*93/200
  let g : ℚ := 2*(19/20)*(3/5)*(7/16)
  have hr' : (62 : ℚ)≤r := by exact_mod_cast hr
  have H0 : (0 : ℚ) < centralBinom r := by
    unfold centralBinom
    exact_mod_cast Nat.choose_pos (by omega : r-1≤2*r-2)
  have H1 : c*centralBinom r≤centralChoose r 4 := centralChoose_four_bound hr
  have H2 : g*(r : ℚ)^4≤centralGrowth (2*(r : ℚ)) 4 := centralGrowth_four_bound hr
  have H3 : (3 : ℚ)<c*g*(r : ℚ) := by dsimp [c,g]; linarith
  have H4 := forest_centralCost_bound hG D (by omega) hm hD
  have H5 : centralGrowth (2*(r : ℚ)) 4*centralChoose r 4 ≤ momentL G D r X := by
    apply le_trans _ H4
    have HH : 4∈Finset.range r := Finset.mem_range.mpr (by omega)
    rw [centralChoose,chooseMoment,ite_eq_left (by omega : 4≤r-1)]
    exact Finset.single_le_sum (f:=fun i => centralGrowth (2*(r : ℚ)) i *
      (((2*r-1-i).choose (r-1-i) : ℕ) : ℚ))
      (fun _ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)) HH
  change (3 : ℚ)*(r : ℚ)^3*centralBinom r < _
  calc
    _ < (c*g*(r : ℚ))*((r : ℚ)^3*centralBinom r) := by
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_right H3 (mul_pos (by positivity) H0)
    _ = (g*(r : ℚ)^4)*(c*centralBinom r) := by ring
    _ ≤ centralGrowth (2*(r : ℚ)) 4*centralChoose r 4 := by
      apply mul_le_mul H2 H1
      · exact mul_nonneg (by norm_num [c]) H0.le
      · exact H2.trans' (by dsimp [g]; positivity)
    _ ≤ _ := H5

theorem forest_centralCost_small_error {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (D : Finset V) {r : ℕ}
    (hr : 62≤r) (hm : IsAdmissible G D (2*r)) (hD : 4*r≤D.card) :
    ((2*r-2).choose r : ℚ) < (9/100000 : ℚ)/(r : ℚ)*momentL G D r X := by
  have HC := forest_centralCost_cubic_error hG D hr hm hD
  have Hr : (0 : ℚ)<r := by positivity
  have Hr' : (62 : ℚ)≤r := by exact_mod_cast hr
  have Hchoose : ((2*r-2).choose r : ℚ)≤centralBinom r := by
    unfold centralBinom
    have H := Nat.choose_le_middle r (2*r-2)
    rw [show (2*r-2)/2=r-1 by omega] at H
    exact_mod_cast H
  have Hpos : 0≤centralBinom r := by unfold centralBinom; positivity
  have H : (1 : ℚ)≤(9/100000)*3*(r : ℚ)^2 := by nlinarith
  have HB : centralBinom r ≤ (9/100000 : ℚ)/(r : ℚ)*(3*(r : ℚ)^3*centralBinom r) := by
    calc
      _ = 1*centralBinom r := by rw [one_mul]
      _ ≤ ((9/100000)*3*(r : ℚ)^2)*centralBinom r := mul_le_mul_of_nonneg_right H Hpos
      _ = _ := by field_simp
  exact Hchoose.trans_lt (HB.trans_lt (mul_lt_mul_of_pos_left HC (by positivity)))

#print axioms forest_centralCost_small_error

end HTTrees.ForestAnalytic
