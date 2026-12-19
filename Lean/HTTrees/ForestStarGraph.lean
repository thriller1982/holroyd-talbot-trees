module

public import HTTrees.ForestStarDifferential
public import HTTrees.ForestNormalizedDeletion

@[expose] public section

namespace HTTrees

variable {V R : Type*} [DecidableEq V] [CommSemiring R]

@[simp] theorem independenceSeries_empty (G : SimpleGraph V) (z : R) :
    independenceSeries G ∅ z = 1 := by
  classical
  have H : independentFaces G ∅ = {∅} := by
    ext s
    simp [mem_independentFaces,Independent]
    intro hs
    subst s
    intro x hx
    simp at hx
  simp [independenceSeries,H]

/-- On an edgeless domain, every subset is allowed. -/
theorem independenceSeries_edgeless (G : SimpleGraph V) (D : Finset V)
    (h : ∀ a ∈ D, ∀ b ∈ D, ¬ G.Adj a b) (z : R) :
    independenceSeries G D z = (1+z)^D.card := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [independenceSeries_isolated G _ (Finset.mem_insert_self _ _)
      (fun y hy => h a (Finset.mem_insert_self _ _) y hy),Finset.erase_insert ha,
      ih (fun x hx y hy => h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)),
      Finset.card_insert_of_notMem ha,pow_succ']

structure StarDomain (G : SimpleGraph V) (D : Finset V) (v : V) : Prop where
  mem_centre : v ∈ D
  centre_adj : ∀ y ∈ D.erase v, G.Adj v y
  leaves_edgeless : ∀ a ∈ D.erase v, ∀ b ∈ D.erase v, ¬ G.Adj a b

theorem StarDomain.series {G : SimpleGraph V} {D : Finset V} {v : V}
    (h : StarDomain G D v) (z : R) :
    independenceSeries G D z = (1+z)^((D.erase v).card)+z := by
  have he : outsideClosed G D v = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyD,hyv,hn⟩ := mem_outsideClosed.mp hy
    exact hn (h.centre_adj y (Finset.mem_erase.mpr ⟨hyv,hyD⟩))
  rw [independenceSeries_delete G D h.mem_centre,he,independenceSeries_empty,mul_one,
    independenceSeries_edgeless G _ h.leaves_edgeless]

namespace ForestAnalytic

open PowerSeries
open scoped PowerSeries

theorem forest_differential_lower_iterated {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {m : ℤ} (hm : IsAdmissible G D m)
    (hE : SmoothNN (differentialE ((D.card : ℚ)-m) (forestH G D m))) (k : ℕ) :
    SmoothNN (differentialE ((D.card : ℚ)-((m-k : ℤ) : ℚ)) (forestH G D (m-k))) := by
  induction k with
  | zero => simpa using hE
  | succ k ih =>
    have hk : IsAdmissible G D (m-k) := fun s hs =>
      (show (m-(k : ℤ)).toNat ≤ m.toNat by omega).trans (hm s hs)
    have H := admissible_lower_parameter ((D.card : ℚ)-((m-k : ℤ) : ℚ))
      (forestH G D (m-k)) (coeffNN_forestH hG hk) ih
    rw [← forestH_lower] at H
    have Hstep : m-(k+1 : ℕ) = (m-k)-1 := by omega
    rw [Hstep,Int.cast_sub,Int.cast_one]
    rw [show (D.card : ℚ) - (((m-k : ℤ) : ℚ)-1) =
      (D.card : ℚ)-((m-k : ℤ) : ℚ)+1 by ring]
    exact H

theorem StarDomain.forestH_one {G : SimpleGraph V} {D : Finset V} {v : V}
    (h : StarDomain G D v) {k : ℕ} (hk : (D.erase v).card = k+1) :
    forestH G D 1 = geom 1^k + X := by
  have H := scaleAt_nat 1
  change scaleAt 1 = _ at H
  rw [forestH,h.series ratio,one_add_ratio_eq_geom,hk,H,pow_one,mul_add,q_mul_ratio,
    pow_succ,mul_comm (geom 1^k) (geom 1),← mul_assoc,q_mul_geom,one_mul]

theorem StarDomain.admissible_one {G : SimpleGraph V} {D : Finset V} {v : V}
    (h : StarDomain G D v) : IsAdmissible G D 1 := by
  intro s hs
  have hpos : 0 < s.card := by
    by_contra! hz
    have he : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
    obtain ⟨y,hy,_⟩ := hs.2.2 v h.mem_centre (by simp [he])
    simpa [he] using hy
  exact hpos

theorem StarDomain.differential {G : SimpleGraph V} {D : Finset V} {v : V}
    (hG : G.IsAcyclic) (h : StarDomain G D v) (hN : (D.erase v).Nonempty)
    {m : ℤ} (hm : m ≤ 1) :
    SmoothNN (differentialE ((D.card : ℚ)-m) (forestH G D m)) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hN)
  have hc := Finset.card_erase_add_one h.mem_centre
  have H : ((D.card : ℚ)-1) = ((k : ℚ)+1) := by
    have H₀ : D.card = k+2 := by omega
    rw [H₀,Nat.cast_add]
    norm_num <;> ring
  have hE : SmoothNN (differentialE ((D.card : ℚ)-(1 : ℤ)) (forestH G D 1)) := by
    rw [StarDomain.forestH_one h hk]
    simpa only [Int.cast_one,H] using differentialE_star_arbitrary k
  have hh : m = 1-((1-m).toNat : ℤ) := by omega
  have H' := forest_differential_lower_iterated hG (StarDomain.admissible_one h) hE (1-m).toNat
  rw [← hh] at H'
  exact H'

#print axioms StarDomain.differential

end ForestAnalytic
end HTTrees
