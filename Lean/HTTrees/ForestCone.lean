module

public import HTTrees.ForestReduction
public import Mathlib.Tactic.Ring

@[expose] public section

namespace HTTrees

variable {V R : Type*} [DecidableEq V] [CommSemiring R]

/-- Ordinary forest positivity in any semiring cone closed under addition
and multiplication by z and u*z, with u*(1+z)=1. This avoids generic
initial spaces for the first (nonnegativity) half of (E3). -/
theorem forest_scaled_series_in_cone {G : SimpleGraph V} (hG : G.IsAcyclic)
    (u z : R) (hu : u * (1 + z) = 1) (P : AddSubmonoid R)
    (h1 : (1 : R) ∈ P) (hZ : ∀ a ∈ P, z * a ∈ P) (hT : ∀ a ∈ P, (u * z) * a ∈ P)
    (m : ℕ) (D : Finset V) (hD : MinRankOn G D m) :
    u ^ m * independenceSeries G D z ∈ P := by
  classical
  induction m generalizing D with
  | zero =>
    simp only [pow_zero, one_mul, independenceSeries]
    apply P.sum_mem
    intro s _
    have hp (k : ℕ) : z ^ k ∈ P := by
      induction k with
      | zero => simpa using h1
      | succ k h => rw [pow_succ']; exact hZ _ h
    exact hp _
  | succ m ih =>
    have hn : D.Nonempty := by
      by_contra he
      have hh := Finset.not_nonempty_iff_eq_empty.mp he
      subst D
      have hzero : MaximalIn G (∅ : Finset V) ∅ := by
        refine ⟨?_, ?_, ?_⟩
        · exact fun _ h => h
        · intro a ha
          simp at ha
        · intro a ha
          simp at ha
      have hw := hD _ hzero
      simp at hw
    rcases forest_domain_leaf_or_isolated hG hn with ⟨x,hx,hi⟩ | ⟨x,hx,v,hv,ha,huniq⟩
    · have hsmall : MinRankOn G (D.erase x) m := by simpa using hD.erase x
      have hnew := ih (D.erase x) hsmall
      rw [independenceSeries_isolated G D hx hi z]
      have he : u ^ (m + 1) * ((1 + z) * independenceSeries G (D.erase x) z) =
          u ^ m * independenceSeries G (D.erase x) z := by
        rw [pow_succ, mul_assoc, ← mul_assoc u (1 + z), hu, one_mul]
      rw [he]
      exact hnew
    · have hsmall₁ : MinRankOn G ((D.erase v).erase x) m :=
        by simpa using hD.erase_leaf_and_neighbor hx ha huniq
      have hsmall₂ : MinRankOn G (outsideClosed G D v) m :=
        by simpa using hD.outsideClosed hv
      have hL := ih ((D.erase v).erase x) hsmall₁
      have hR := hT _ (ih _ hsmall₂)
      rw [independenceSeries_leaf_neighbor G D hx hv ha huniq z]
      have he (l r : R) : u ^ (m+1) * ((1+z)*l + z*r) = u^m*l + (u*z)*(u^m*r) := by
        rw [mul_add, pow_succ]
        calc
          u ^ m * u * ((1 + z) * l) + u ^ m * u * (z * r) =
              (u * (1 + z)) * (u ^ m * l) + (u * z) * (u ^ m * r) := by ac_rfl
          _ = _ := by rw [hu, one_mul]
      rw [he]
      exact P.add_mem hL hR

#print axioms forest_scaled_series_in_cone

end HTTrees
