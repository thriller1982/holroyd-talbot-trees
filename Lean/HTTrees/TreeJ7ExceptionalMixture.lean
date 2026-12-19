module

public import HTTrees.TreeJ7GroupMixture
public import HTTrees.ExteriorHomologyPositivity
public import HTTrees.TreeJ7ExceptionalAmbient

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 PowerSeries ExactCover
open scoped BigOperators PowerSeries

/-- The corrected group moments are an exact positive atom mixture.
The moved homology is nonnegative through the success quota by the
homology depth lemma; positivity of the reduced link follows from
the depth of the actual twice-contracted image. -/
theorem j7_exceptional_group_mixture {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    (hr : 62≤r) (hn : 2*r-1≤n) (hm : IsAdmissible G Finset.univ (2*r:ℤ))
    (hP : 0<momentL G Finset.univ r X) (v : Fin n) (C : Finset (Fin n)) (hIC : Independent G C)
    (a : Fin n→CovectorField (Fin n)) (ha : ∀ x∉C, a x=0)
    (ha' : ∀ x∈C, a x≠0)
    (A : ExteriorAmbient n) (hA : A.HasDepth (2*r-3))
    (hNorm : A.normalization (2*r-3)=dimensionNormalize (2*r-1)
      (independenceSeries G (outsideClosed G Finset.univ v) X-
        homologySeries G (outsideClosed G Finset.univ v) a)) :
    let R := dimensionNormalize (2*r-1) (homologySeries G (outsideClosed G Finset.univ v) a)
    ∃ m : Fin 2 × AtomIndex→ℚ, (∀ a,0≤m a) ∧ (∑ a,m a=1) ∧
      (∀ j (h : Fin 16), h.val≤14 →
        (∑ a, m (j,a)*normalizedEntry a h)=j7Measure G Finset.univ v r R j (X^h.val)/momentL G Finset.univ r X) ∧
      (∑ a : Fin 2 × AtomIndex, m a*normalizedEntry a.2 15)≤1/((r:ℚ)-1) := by
  let J := outsideClosed G Finset.univ v
  let R := dimensionNormalize (2*r-1) (homologySeries G J a)
  have hM : MinRankOn G Finset.univ (2*r) := by
    change MinRankOn G Finset.univ (2*(r:ℤ)).toNat at hm
    simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
  have MJ : MinRankOn G J (2*r-1) := hM.outsideClosed (Finset.mem_univ v)
  have Rpos (i : ℕ) (hi : i≤r-1) : 0≤coeff i R := by
    apply forestHomology_normalized_prefix_nonneg hG (Finset.subset_univ J) MJ
      (by simpa using hn) hIC a ha (fun x hx=>ha' x (Finset.mem_inter.mp hx).2) (by omega)
  have jEq : j2KernelSeries G Finset.univ v r 1-R=A.normalization (2*r-3) := by
    rw [hNorm,dimensionNormalize_sub,dimensionNormalize_forestH]
    change j2KernelSeries G Finset.univ v r 1-R=
      forestH G J ((2*r-1:ℕ):ℤ)-R
    rw [show ((2*r-1:ℕ):ℤ)=2*(r:ℤ)-1 by omega]
    rfl
  have Jpos : CoeffNN (j2KernelSeries G Finset.univ v r 1-R) := by
    rw [jEq]
    exact A.normalization_nonneg (by omega) hA
  exact j7_group_atom_mixture hG (Finset.mem_univ v) hr hm hP R Rpos (fun i _=>Jpos i)

#print axioms j7_exceptional_group_mixture

end HTTrees.Exterior
