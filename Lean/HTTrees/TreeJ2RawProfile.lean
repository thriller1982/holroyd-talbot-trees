module

public import HTTrees.TreeJ2Quota
public import HTTrees.ExteriorRankAtAddition
public import HTTrees.C1NormalizedMoments

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic ExactCover PowerSeries
open scoped PowerSeries

variable {n : ℕ}

/-- The four raw cuts and their unnormalized forest capacities. -/
def J2RawProfile {G : SimpleGraph (Fin n)} (hG : G.IsTree) (F : Finset (Finset (Fin n)))
    (v : Fin n) (a : Fin n→ℚ) (k : ℕ) : Prop :=
    let l := branchOrderedNeighbors hG v
    let x : Submodule ℚ (E ℚ (Fin n)) := transitionX F v a
    let y : Submodule ℚ (E ℚ (Fin n)) := transitionY F v a
    let w : Submodule ℚ (E ℚ (Fin n)) := transitionW F v a
    let z : Submodule ℚ (E ℚ (Fin n)) := transitionV F v a
    let u : Submodule ℚ (E ℚ (Fin n)) := transitionX₀ G Finset.univ F v a k
    let ε := (2/1000000)*c1P G (k+2)
    ∃ c s h t : ℚ, (0≤c ∧ c≤1) ∧ (0≤s ∧ s≤1) ∧ (0≤h ∧ h≤1) ∧ (0≤t ∧ t≤1) ∧
      (Module.finrank ℚ y:ℚ)≤j2QuotaA G v k c ∧
      (Module.finrank ℚ w:ℚ)≤j2QuotaD G v k (1-c) ∧
      (Module.finrank ℚ u:ℚ)≤j2QuotaB G v k s ∧
      ((Module.finrank ℚ x-Module.finrank ℚ u:ℕ):ℚ)≤j2QuotaC G v k l s ∧
      (Module.finrank ℚ z:ℚ)≤j2QuotaB G v k (1-s) ∧
      (Module.finrank ℚ ↥(u⊔z : Submodule ℚ (E ℚ (Fin n))):ℚ)≤j2QuotaB G v k h+ε ∧
      (Module.finrank ℚ ↥(u⊓z : Submodule ℚ (E ℚ (Fin n))):ℚ)≤j2QuotaB G v k (1-h) ∧
      (Module.finrank ℚ w:ℚ)≤j2QuotaD G v k (1-h)+ε ∧
      (Module.finrank ℚ ↥(x⊔z : Submodule ℚ (E ℚ (Fin n))):ℚ)≤j2QuotaS G v k t+ε ∧
      (Module.finrank ℚ w:ℚ)≤j2QuotaD G v k (1-t)+ε

end HTTrees.Exterior
