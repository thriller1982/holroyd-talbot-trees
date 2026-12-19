module

public import HTTrees.ForestLocalDifferential
public import HTTrees.ForestCone

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

theorem q_mul_geom : (1-X : ℚ⟦X⟧) * geom 1 = 1 := by
  simpa using one_sub_CX_mul_geom 1

noncomputable def qUnit : ℚ⟦X⟧ˣ where
  val := 1-X
  inv := geom 1
  val_inv := q_mul_geom
  inv_val := by rw [mul_comm,q_mul_geom]

/-- Division by (1-X) and negative normalizing exponents are represented
by actual units, not by an analytic convergence condition. -/
noncomputable def scaleAt (m : ℤ) : ℚ⟦X⟧ := ↑(qUnit ^ m)

theorem scaleAt_nat (m : ℕ) : scaleAt m = (1-X : ℚ⟦X⟧)^m := by
  simp [scaleAt,qUnit]

theorem scaleAt_neg (m : ℕ) : scaleAt (-((m : ℤ))) = (geom 1)^m := by
  simp [scaleAt,qUnit,zpow_neg]

theorem scaleAt_add_one (m : ℤ) : scaleAt (m+1) = scaleAt m * (1-X) := by
  simp [scaleAt,zpow_add,qUnit]

theorem scaleAt_sub_one (m : ℤ) : scaleAt (m-1) = scaleAt m * geom 1 := by
  simp [scaleAt,zpow_sub,div_eq_mul_inv,qUnit]

theorem q_mul_ratio : (1-X : ℚ⟦X⟧) * ratio = X := by
  unfold ratio
  rw [← mul_assoc,mul_comm (1-X) X,mul_assoc,q_mul_geom,mul_one]

theorem one_add_ratio_eq_geom : (1+ratio : ℚ⟦X⟧) = geom 1 := by
  have H := q_mul_geom
  rw [sub_mul,one_mul,← ratio] at H
  exact (add_comm 1 ratio).trans (eq_add_of_sub_eq' H).symm

theorem scaleAt_mul_ratio (m : ℤ) : scaleAt m * ratio = X * scaleAt (m-1) := by
  rw [scaleAt_sub_one,ratio]
  ac_rfl

theorem scaleAt_mul_one_add_ratio (m : ℤ) : scaleAt m * (1+ratio) = scaleAt (m-1) := by
  rw [one_add_ratio_eq_geom,scaleAt_sub_one]

variable {V : Type*} [DecidableEq V]

noncomputable def forestH (G : SimpleGraph V) (D : Finset V) (m : ℤ) : ℚ⟦X⟧ :=
  scaleAt m * independenceSeries G D ratio

def IsAdmissible (G : SimpleGraph V) (D : Finset V) (m : ℤ) : Prop :=
  MinRankOn G D m.toNat

theorem IsAdmissible.lower {G : SimpleGraph V} {D : Finset V} {m : ℤ}
    (h : IsAdmissible G D m) : IsAdmissible G D (m-1) :=
  fun s hs => (show (m-1).toNat ≤ m.toNat by omega).trans (h s hs)

theorem IsAdmissible.erase {G : SimpleGraph V} {D : Finset V} {m : ℤ}
    (h : IsAdmissible G D m) (x : V) : IsAdmissible G (D.erase x) (m-1) := by
  have H := MinRankOn.erase h x
  exact fun s hs => (show (m-1).toNat ≤ m.toNat-1 by omega).trans (H s hs)

theorem IsAdmissible.outsideClosed {G : SimpleGraph V} {D : Finset V} {m : ℤ}
    (h : IsAdmissible G D m) {x : V} (hx : x ∈ D) :
    IsAdmissible G (outsideClosed G D x) (m-1) := by
  have H := MinRankOn.outsideClosed h hx
  exact fun s hs => (show (m-1).toNat ≤ m.toNat-1 by omega).trans (H s hs)

theorem coeffNN_forestH {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {m : ℤ} (hm : IsAdmissible G D m) : CoeffNN (forestH G D m) := by
  let cone : AddSubmonoid ℚ⟦X⟧ := ⟨⟨{p | CoeffNN p},fun hp hq => CoeffNN.add hp hq⟩,coeffNN_zero⟩
  have H (k : ℕ) (hk : MinRankOn G D k) :
      CoeffNN ((1-X)^k * independenceSeries G D ratio) :=
    forest_scaled_series_in_cone hG (1-X) ratio (by rw [one_add_ratio_eq_geom,q_mul_geom])
      cone coeffNN_one (fun _ hp => coeffNN_ratio.mul hp)
      (fun p hp => by rw [q_mul_ratio]; exact coeffNN_X.mul hp) k D hk
  unfold forestH
  cases m with
  | ofNat m =>
    change CoeffNN (scaleAt (m : ℤ) * independenceSeries G D ratio)
    rw [scaleAt_nat]
    exact H m hm
  | negSucc m =>
    rw [show Int.negSucc m = -((m+1 : ℕ) : ℤ) by omega,scaleAt_neg]
    have hn0 : CoeffNN (independenceSeries G D ratio) := by
      simpa using H 0 (fun _ _ => Nat.zero_le _)
    exact ((coeffNN_geom (by decide : 0 ≤ (1 : ℚ))).pow _).mul hn0

theorem forestH_lower (G : SimpleGraph V) (D : Finset V) (m : ℤ) :
    forestH G D (m-1) = forestH G D m * geom 1 := by
  rw [forestH,forestH,scaleAt_sub_one]
  ac_rfl

theorem forestH_delete (G : SimpleGraph V) (D : Finset V)
    {x : V} (hx : x ∈ D) (m : ℤ) :
    forestH G D m =
      forestH G (D.erase x) m + X*forestH G (outsideClosed G D x) (m-1) := by
  simp only [forestH]
  rw [independenceSeries_delete G D hx,mul_add,← mul_assoc,scaleAt_mul_ratio,mul_assoc]

theorem forestH_leaf_neighbor (G : SimpleGraph V) (D : Finset V)
    {u v : V} (hu : u ∈ D) (hv : v ∈ D) (ha : G.Adj u v)
    (huv : ∀ w ∈ D, G.Adj u w → w = v) (m : ℤ) :
    forestH G D m = forestH G ((D.erase v).erase u) (m-1) +
      X*forestH G (outsideClosed G D v) (m-1) := by
  simp only [forestH]
  rw [independenceSeries_leaf_neighbor G D hu hv ha huv,mul_add,← mul_assoc,
    scaleAt_mul_one_add_ratio,← mul_assoc,scaleAt_mul_ratio,mul_assoc]

#print axioms coeffNN_forestH
#print axioms forestH_leaf_neighbor

end HTTrees.ForestAnalytic
