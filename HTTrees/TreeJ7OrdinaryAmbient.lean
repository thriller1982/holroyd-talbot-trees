module

public import HTTrees.TreeSecondStartDepth
public import HTTrees.TreeSecondStartCut
public import HTTrees.ExteriorAtomicTransitionCuts

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic ExactCover

/-- At each ordinary J7 domain both the second image and the second
kernel lie in the same bicycle ambient, at their respective grades. -/
theorem j7_second_pieces_le_bicycle {n k : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n))
    (a b : Fin n→ℚ) {U : Submodule ℚ (E ℚ (Fin n))}
    (hU : U≤CycleSpace (contraction a) (degreeSpace G D (k+1))) :
    let B := (ExteriorAmbient.forestKernel G D a).kernelAgain b
    U.map (contraction b)≤B.rational.piece k ∧ CycleSpace (contraction b) U≤B.rational.piece (k+1) := by
  let B := (ExteriorAmbient.forestKernel G D a).kernelAgain b
  constructor
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hw
    obtain ⟨hD,hZa⟩ := mem_cycleSpace.mp (hU hz)
    change contraction b z∈CycleSpace (contraction b)
      (CycleSpace (contraction a) (degreeSpace G D k))
    refine mem_cycleSpace.mpr ⟨mem_cycleSpace.mpr
      ⟨contraction_mem_degreeSpace G D b k hD,?_⟩,contraction_sq_eq_zero b z⟩
    rw [show contraction a (contraction b z)=-(contraction b (contraction a z)) from
      DFunLike.congr_fun (contraction_anticomm b a) z,hZa,map_zero,neg_zero]
  · change CycleSpace (contraction b) U≤CycleSpace (contraction b)
      (CycleSpace (contraction a) (degreeSpace G D (k+1)))
    exact inf_le_inf hU le_rfl

/-- Ordinary J7 ambient at a domain of minimum maximal-independent-set
rank 2k+3: two exact contractions leave depth 2k+1 and the unchanged
forest numerator. -/
theorem j7_ordinary_bicycle_ambient {n k : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    (hn : 2*k+3≤n) {D : Finset (Fin n)} (hm : MinRankOn G D (2*k+3)) (a b : Fin n→ℚ)
    (exa : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x))) (forestSpan G D))
    (exb : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (b x)))
      (CycleSpace (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x))) (forestSpan G D))) :
    let B := (ExteriorAmbient.forestKernel G D a).kernelAgain b
    B.HasDepth (2*k+1) ∧ ∀ p q : ℕ, p+q=2*k+1 → ∀ t : ℚ,
      B.atomicCutMass p q t = atomicQuotaMass (forestH G D (2*(k:ℤ)+3)) p q t := by
  let B := (ExteriorAmbient.forestKernel G D a).kernelAgain b
  have H := ExteriorAmbient.forestBicycle_depth_of_exact hG hn hm a b exa exb
  rw [show 2*k+3-2=2*k+1 by omega] at H
  refine ⟨H,?_⟩
  intro p q hpq t
  change atomicQuotaMass (B.normalization (p+q)) p q t=_
  rw [hpq,ExteriorAmbient.forestBicycle_normalization G D a b _ exa exb,
    show ((2*k+1+2:ℕ):ℤ)=2*(k:ℤ)+3 by omega]

#print axioms j7_second_pieces_le_bicycle
#print axioms j7_ordinary_bicycle_ambient

end HTTrees.Exterior
