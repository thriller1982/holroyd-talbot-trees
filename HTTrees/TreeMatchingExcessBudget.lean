module

public import HTTrees.TreeMatchingIsolateCap
public import HTTrees.TreeMatchingExcessScalar

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

noncomputable def matchingAdjusted (G : SimpleGraph V) (r : ℕ) (v : V) : ℚ :=
  max (c1D G r v) (c1E G r v/templateR)

noncomputable def matchingLinkIsolates (G : SimpleGraph V) (v : V) : ℕ :=
  (isolatedOn G (outsideClosed G Finset.univ v)).card

def matchingExcessFactor (r : ℚ) : ℚ := (23/200)*(218/1000)/((7/4)*(r-1)*templateR)

theorem matching_excess_per_vertex (hG : G.IsAcyclic) {r : ℕ} (hr : 62≤r)
    (hm : IsAdmissible G Finset.univ (2*(r:ℤ))) (v : V)
    (hCap : 10≤matchingLinkIsolates G v → c1D G r v≤218/1000) :
    matchingAdjusted G r v-c1D G r v≤matchingExcessFactor (r:ℚ)*(matchingLinkIsolates G v-2 : ℕ) := by
  let i := matchingLinkIsolates G v
  let d := c1D G r v
  let e := c1E G r v
  have rq : (62:ℚ)≤r := by exact_mod_cast hr
  have hp : (0:ℚ)<templateR := by norm_num [templateR]
  have F0 : 0≤matchingExcessFactor (r:ℚ) := by
    unfold matchingExcessFactor
    exact div_nonneg (by norm_num) (mul_nonneg (by linarith) hp.le)
  by_cases hI : i≤9
  · have E := matching_weights_ratio_bound hG hr hm hI (j:=2) (i:=9) (x:=templateR)
      (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
    change e<templateR*d at E
    have H := (div_le_iff₀ hp).mpr (show e≤d*templateR by linarith only [E.le, mul_comm d templateR])
    unfold matchingAdjusted
    rw [max_eq_left H,sub_self]
    positivity
  have cap := hCap (by omega)
  let y := c1LinkMean G Finset.univ r 2 v
  let D : ℚ := ((2*r-1-i : ℕ):ℚ)
  obtain ⟨y0,y1,test⟩ := c1_link_mean_constraints hG (Finset.mem_univ v) (by omega)
    (Or.inr (rfl : (2:ℕ)=2)) hm
  have eps : c1Epsilon (r-2)=1/(4*((r:ℚ)-3)) := by
    unfold c1Epsilon
    rw [if_neg (by omega),Nat.cast_sub (by omega : 2≤r)]
    congr 2
    ring
  change c1MomentTest (↑(2*r-2 : ℕ)) D (c1Epsilon (r-2)) y≤↑(r-2 : ℕ) at test
  rw [eps,Nat.cast_sub (by omega : 2≤2*r),Nat.cast_sub (by omega : 2≤r)] at test
  push_cast at test
  have D0 : 0≤D := by dsimp [D]; positivity
  have Dle : D≤2*(r:ℚ)-3 := by
    have K : 2*r-1-i≤2*r-3 := by omega
    exact (show D≤((2*r-3 : ℕ):ℚ) by dsimp [D]; exact_mod_cast K).trans_eq (by
      push_cast [Nat.cast_sub (show 3≤2*r by omega)]; ring)
  have Dgap : 2*(r:ℚ)-3-D≤((i-2 : ℕ):ℚ) := by
    have K : 2*r-3≤(2*r-1-i)+(i-2) := by omega
    have C : ((2*r-3 : ℕ):ℚ)≤D+((i-2 : ℕ):ℚ) := by dsimp [D]; exact_mod_cast K
    push_cast [Nat.cast_sub (show 3≤2*r by omega)] at C
    linarith only [C]
  have H := matching_next_excess rq D0 Dle y0 y1 test
  have H' := H.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Dgap (by norm_num)) (by linarith))
  obtain ⟨pX,_⟩ := matching_second_link_order hG (Finset.mem_univ v) (by omega) hm
  have p := c1P_pos hG (by omega : 0<r) hm
  have dp : 0<d := div_pos pX p
  have Ey : e=y*d := by
    change vertexMomentL G Finset.univ v r (X*X)/c1P G r=
      c1LinkMean G Finset.univ r 2 v*(vertexMomentL G Finset.univ v r X/c1P G r)
    rw [c1LinkMean,ite_eq_right (by decide : ¬(2:ℕ)=1),← mul_div_assoc,div_mul_cancel₀ _ pX.ne']
  have L : matchingAdjusted G r v-d=(d/templateR)*max 0 (y-templateR) := by
    unfold matchingAdjusted
    change max d (e/templateR)-d=_
    rw [Ey]
    by_cases h : y≤templateR
    · have X : y*d/templateR≤d := (div_le_iff₀ hp).mpr (by nlinarith only [mul_le_mul_of_nonneg_right h dp.le])
      rw [max_eq_left X,max_eq_left (sub_nonpos.mpr h),sub_self,mul_zero]
    · have X : d≤y*d/templateR := (le_div_iff₀ hp).mpr (by nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h) dp.le])
      rw [max_eq_right X,max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
      field_simp [hp.ne'] <;> ring
  rw [show matchingAdjusted G r v-c1D G r v=(d/templateR)*max 0 (y-templateR) from L]
  have R := mul_le_mul
    (div_le_div_of_nonneg_right cap hp.le) H' (le_max_left _ _) (by positivity : 0≤(218/1000:ℚ)/templateR)
  refine R.trans_eq ?_
  unfold matchingExcessFactor
  have Q : 0<(r:ℚ)-1 := by linarith
  field_simp [Q.ne',hp.ne']
  <;> ring

/-- M5. The remaining graph-side input is exactly the core bound
on d for links with at least ten isolated vertices. -/
theorem matching_excess_budget_of_cap (hG : G.IsTree) (hn : 3≤Fintype.card V)
    (root : V) {r : ℕ} (hr : 62≤r) (hm : IsAdmissible G Finset.univ (2*(r:ℤ)))
    {δ : ℚ} (hδ : (17745/100000:ℚ)<δ) (hQ : c1Q G r≤1-δ)
    (ht : (362/1000:ℚ)≤c1T G r) (ht' : c1T G r≤templateR)
    (hTwo : ∀ v,(leavesAt G Finset.univ v).card≤2)
    (hNo : ∀ v∈supportVertices G,(leavesAt G Finset.univ v).card=2 → (c1SupportNeighbors G v).card=0)
    (hOne : ∀ v∈supportVertices G,(c1SupportNeighbors G v).card≤3)
    (hCap : ∀ v,10≤matchingLinkIsolates G v → c1D G r v≤218/1000) :
    ∑ v, (matchingAdjusted G r v-c1D G r v)≤10/100 := by
  classical
  let C := matchingCore G
  let f := matchingExcessFactor (r:ℚ)
  let i := matchingLinkIsolates G
  have R : (62:ℚ)≤r := by exact_mod_cast hr
  have f0 : 0≤f := by
    dsimp [f, matchingExcessFactor]
    exact div_nonneg (by norm_num) (mul_nonneg (by linarith) (by norm_num [templateR]))
  have r0 : 0<r := by omega
  have p := c1P_pos hG.isAcyclic r0 hm
  have ilo (v : V) (hv : v∉C) : i v≤3 := by
    apply matching_low_isolates_on_support_or_leaf hG hn (fun w _ => hTwo w) hNo (by decide)
      (fun w hw _ => hOne w hw) v
    change v∉matchingCore G at hv
    rw [matching_core_mem,not_and_or,not_not,not_not] at hv
    exact hv.imp id (fun h => matching_leaves_mem.mp h)
  have iS (v : V) (hv : v∈supportVertices G) : i v≤3 :=
    ilo v (fun E => (matching_core_mem.mp E).1 hv)
  have e0 (v : V) (hi : i v≤9) : c1E G r v≤templateR*c1D G r v := by
    have H := matching_weights_ratio_bound hG.isAcyclic hr hm hi (j:=2) (i:=9) (x:=templateR)
      (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
    exact (show c1E G r v<templateR*c1D G r v from H).le
  have zero (v : V) (hv : v∉C) : matchingAdjusted G r v-c1D G r v=0 := by
    unfold matchingAdjusted
    rw [max_eq_left,sub_self]
    apply (div_le_iff₀ (by norm_num [templateR] : 0<templateR)).mpr
    simpa only [mul_comm] using e0 v ((ilo v hv).trans (by decide))
  have BD : ((c1TreeLeaves G).card:ℚ)*(c1T G r+(1/2-templateR)*δ)≤((r-1:ℕ):ℚ)+c1T G r := by
    apply tree_c1_leaf_mass_budget hG hn r0 hm (by linarith) (by norm_num [templateR]) (by norm_num [templateR])
      (fun v _ => hTwo v) _ (fun v hv => e0 v ((iS v hv).trans (by decide)))
    intro v hv
    obtain ⟨y,hy⟩ := mem_supportVertices.mp hv
    rw [c1_d_leaf_support p hy]
    have K := (c1Sigma_le_Q r0 p y).trans hQ
    linarith only [K]
  have BD' : ((c1TreeLeaves G).card:ℚ)≤(r:ℚ)/(38/100) := by
    apply (le_div_iff₀ (by norm_num : (0:ℚ)<38/100)).mpr
    have S : (38/100:ℚ)≤c1T G r+(1/2-templateR)*δ := by norm_num [templateR] at *; linarith only [ht,hδ]
    have J := mul_le_mul_of_nonneg_left S (show (0:ℚ)≤(c1TreeLeaves G).card by positivity)
    push_cast [Nat.cast_sub (by omega : 1≤r)] at BD
    norm_num [templateR] at ht'
    linarith only [J,BD,ht']
  have Iso := c1_core_isolate_excess_leaves hG (by omega) root C
    (fun v hv w hw => (matching_core_mem.mp hv).2 (matching_leaves_mem.mpr ⟨w,hw⟩)) hTwo
  change (∑ v∈C,(i v-2))≤(c1TreeLeaves G).card at Iso
  have IsoQ : (∑ v∈C,((i v-2 : ℕ):ℚ))≤(c1TreeLeaves G).card := by exact_mod_cast Iso
  have bound : f*((r:ℚ)/(38/100))≤10/100 := by
    dsimp [f,matchingExcessFactor]
    have K : 0<(r:ℚ)-1 := by linarith
    apply le_of_mul_le_mul_right _ K
    norm_num [templateR]
    field_simp [K.ne']
    linarith only [R]
  calc
    _ = ∑ v∈C,(matchingAdjusted G r v-c1D G r v) := by
      symm
      exact Finset.sum_subset (Finset.subset_univ C) (fun v _ hv => zero v hv)
    _ ≤∑ v∈C,f*((i v-2 : ℕ):ℚ) := Finset.sum_le_sum
      (fun v _ => matching_excess_per_vertex hG.isAcyclic hr hm v (hCap v))
    _ = f*(∑ v∈C,((i v-2 : ℕ):ℚ)) := by rw [Finset.mul_sum]
    _ ≤ f*(c1TreeLeaves G).card := mul_le_mul_of_nonneg_left IsoQ f0
    _ ≤ f*((r:ℚ)/(38/100)) := mul_le_mul_of_nonneg_left BD' f0
    _ ≤ _ := bound

#print axioms matching_excess_per_vertex
#print axioms matching_excess_budget_of_cap

end HTTrees.Exterior
