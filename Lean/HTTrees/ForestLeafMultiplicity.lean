module

public import HTTrees.ForestLeafLinkMoment
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace HTTrees

variable {V R : Type*} [DecidableEq V] [CommSemiring R] {G : SimpleGraph V}

theorem independenceSeries_union_isolated {D E : Finset V} (hd : Disjoint D E)
    (hi : ∀ x∈E, ∀ y∈D∪E, ¬ G.Adj x y) (z : R) :
    independenceSeries G (D∪E) z=(1+z)^E.card*independenceSeries G D z := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a E ha ih =>
    have Hsub : D∪E⊆D∪insert a E := by
      intro x hx
      exact Finset.mem_union.mpr ((Finset.mem_union.mp hx).imp id Finset.mem_insert_of_mem)
    have hD : a∉D := fun h => Finset.disjoint_left.mp hd h (Finset.mem_insert_self _ _)
    have hED : Disjoint D E := hd.mono_right (Finset.subset_insert ..)
    have Hiso : ∀ y∈D∪insert a E, ¬ G.Adj a y := hi a (Finset.mem_insert_self _ _)
    have he : (D∪insert a E).erase a=D∪E := by
      ext x
      by_cases hx : x=a
      · subst x; simp [hD,ha]
      · simp [hx]
    rw [independenceSeries_isolated G _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)) Hiso,
      he,ih hED (fun x hx y hy => hi x (Finset.mem_insert_of_mem hx) y (Hsub hy)),
      Finset.card_insert_of_notMem ha,pow_succ']
    rw [mul_assoc]

end HTTrees

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

variable {V : Type*} [DecidableEq V]

theorem coeff_independenceSeries_mono {G : SimpleGraph V} {D E : Finset V}
    (h : D⊆E) (r : ℕ) :
    coeff r (independenceSeries G D (X : ℚ⟦X⟧))≤coeff r (independenceSeries G E (X : ℚ⟦X⟧)) := by
  simp only [independenceSeries,map_sum,coeff_X_pow]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    obtain ⟨hs1,hs2⟩ := mem_independentFaces.mp hs
    exact mem_independentFaces.mpr ⟨hs1.trans h,hs2⟩
  · intro s hs hs'
    split <;> norm_num

theorem coeffNN_independenceSeries_X (G : SimpleGraph V) (D : Finset V) :
    CoeffNN (independenceSeries G D (X : ℚ⟦X⟧)) := by
  intro r
  simp only [independenceSeries,map_sum,coeff_X_pow]
  exact Finset.sum_nonneg (by intro s hs; split <;> norm_num)

private theorem add_X_pow_linear_remainder (m : ℕ) :
    CoeffNN (((1+X)^m-1-C (m : ℚ)*X) : ℚ⟦X⟧) := by
  induction m with
  | zero => simpa using coeffNN_zero
  | succ m ih =>
    have E : ((1+X)^(m+1)-1-C ((m+1 : ℕ) : ℚ)*X : ℚ⟦X⟧) =
        ((1+X)^m-1-C (m : ℚ)*X)*(1+X)+C (m : ℚ)*X^2 := by
      rw [pow_succ,Nat.cast_succ,map_add,map_one]
      ring
    rw [E]
    exact (ih.mul (coeffNN_one.add coeffNN_X)).add
      ((coeffNN_C (by positivity)).mul (coeffNN_X.pow 2))

set_option maxHeartbeats 1000000 in
theorem leaf_star_at_least_link_total_add_multiplicity {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {u w : V} (hu : u∈D) (hw : w∈leavesAt G D u)
    {r : ℕ} (hr : 2≤r) (hm : IsAdmissible G D (2*r)) :
    vertexMomentL G D u r 1+(((leavesAt G D u).card-1 : ℕ) : ℚ)*vertexMomentL G D u r X
      ≤vertexMomentL G D w r 1 := by
  let J := outsideClosed G D u
  let E := (leavesAt G D u).erase w
  let Z := independenceSeries G J (X : ℚ⟦X⟧)
  let m := E.card
  have hmcard : m=(leavesAt G D u).card-1 := Finset.card_erase_of_mem hw
  have hdis : Disjoint J E := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz he
    exact (mem_outsideClosed.mp hz).2.2 (mem_leavesAt.mp (Finset.mem_of_mem_erase he)).2.1.symm
  have hu' : u∉J∪E := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (mem_outsideClosed.mp h).2.1 rfl
    · exact (mem_leavesAt.mp (Finset.mem_of_mem_erase h)).2.1.ne rfl
  have hI : ∀ x∈E, ∀ y∈J∪E, ¬ G.Adj x y := by
    intro x hx y hy ha
    have hyD : y∈D := by
      rcases Finset.mem_union.mp hy with h | h
      · exact (mem_outsideClosed.mp h).1
      · exact (mem_leavesAt.mp (Finset.mem_of_mem_erase h)).1
    have E := (mem_leavesAt.mp (Finset.mem_of_mem_erase hx)).2.2 y hyD ha
    exact hu' (E ▸ hy)
  have hsub : J∪E⊆outsideClosed G D w := by
    intro x hx
    rw [outsideClosed_of_leaf hw]
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_erase.mpr ⟨fun h => hu' (h ▸ hx),?_⟩⟩
    · rcases Finset.mem_union.mp hx with h | h
      · exact fun E => (mem_outsideClosed.mp h).2.2 (E ▸ (mem_leavesAt.mp hw).2.1.symm)
      · exact (Finset.mem_erase.mp h).1
    · rcases Finset.mem_union.mp hx with h | h
      · exact (mem_outsideClosed.mp h).1
      · exact (mem_leavesAt.mp (Finset.mem_of_mem_erase h)).1
  have Hstar := coeff_independenceSeries_mono (G:=G) hsub (r-1)
  have Hd := independenceSeries_union_isolated (G:=G) hdis hI (X : ℚ⟦X⟧)
  rw [Hd] at Hstar
  change coeff (r-1) ((1+X)^m*Z) ≤ _ at Hstar
  have HZ := coeffNN_independenceSeries_X G J
  have Hrem := ((add_X_pow_linear_remainder m).mul HZ) (r-1)
  rw [sub_mul,sub_mul,one_mul,map_sub,map_sub,mul_assoc,coeff_C_mul,
    show r-1=(r-2)+1 by omega,coeff_succ_X_mul] at Hrem
  have Hd0 : 0≤coeff (r-2) (Z*toZ) := by
    rw [← momentSubst_X,← forest_phi_actual_coeff G J (hKM:=show r-2≤2*r-1 by omega)]
    have HJ : IsAdmissible G J ((2*r-1 : ℕ) : ℤ) := by
      rw [show ((2*r-1 : ℕ) : ℤ)=(2*r-1 : ℤ) by omega]
      exact hm.outsideClosed hu
    exact phi_nonneg (r-2) (2*r-1) ((coeffNN_forestH hG HJ).mul coeffNN_X)
  have Hz : coeff (r-2) (Z*geom (-1))≤coeff (r-2) Z := by
    have Eq : Z-Z*geom (-1)=Z*toZ := by
      rw [toZ]
      have hh := one_add_X_mul_geom_neg
      linear_combination -Z*hh
    rw [← Eq,map_sub] at Hd0
    exact sub_nonneg.mp Hd0
  have Es (v : V) : vertexMomentL G D v r 1=coeff (r-1) (independenceSeries G (outsideClosed G D v) (X : ℚ⟦X⟧)) := by
    rw [vertexMomentL,map_one,mul_one,← show r-1+1=r by omega,coeff_succ_X_mul,Nat.add_sub_cancel]
  have Ex : vertexMomentL G D u r X=coeff (r-2) (Z*geom (-1)) := by
    rw [vertexMomentL,momentSubst_X,toZ]
    change coeff r (X*Z*(X*geom (-1)))=_
    rw [show X*Z*(X*geom (-1))=X*(X*(Z*geom (-1))) by ring,
      ← show r-2+1+1=r by omega,coeff_succ_X_mul,coeff_succ_X_mul]
    rw [show r-2+1+1-2=r-2 by omega]
  rw [Es u,Es w,Ex,← hmcard]
  have Hp := mul_le_mul_of_nonneg_left Hz (show 0≤(m : ℚ) by positivity)
  have Er : r-2+1=r-1 := by omega
  rw [Er] at Hrem
  linarith only [Hp,Hrem,Hstar]

#print axioms leaf_star_at_least_link_total_add_multiplicity

end HTTrees.ForestAnalytic
