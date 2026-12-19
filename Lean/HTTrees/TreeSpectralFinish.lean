module

public import HTTrees.TreeJ7Section7

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation ExactCover PowerSeries
open scoped PowerSeries

/-- At ranks above the unconditional finite replay, Section 7 and
the spectral lower bound are incompatible. This records the exact
interface still needed from Section 9. -/
theorem tree_no_counterexample_of_spectral {n k : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hk : 60≤k) (hm : MinRankOn G Finset.univ (2*k+4))
    (hReplay : c1ScalarRowReplay (min (k+2) 160)=true) (root : Fin n)
    (T₂ : GridCover (Fin (.j2 : System).ncut) Witness)
    (hT₂ : T₂.valid (certificateCheck .j2 0 atomColumns) (orderRequired .j2) (unitGrid .j2))
    (hT₇ : ∀ i : Fin 6, ∃ T : GridCover (Fin (.j7 : System).ncut) Witness,
      T.valid (certificateCheck .j7 i.val atomColumns) (orderRequired .j7) (unitGrid .j7))
    (spectral : ∀ (B : Finset (Finset (Fin n))) (α : Fin n→ℚ) (i : Fin 6),
      let L := CovectorField (Fin n)
      let α' : Fin n→L := fun v=>algebraMap ℚ L (α v)
      let S := (faceSpan (K:=ℚ) B).map (contraction α)
      let S' := (faceSpan (K:=L) B).map (contraction α')
      let P := c1P G (k+2)
      let a := c1T G (k+2)
      let row := j4[i.val]?.getD (0,0,0,0)
      UniformIndependent G (k+2) B → Intersecting B →
      (maxStar G (k+2):ℚ)<B.card →
      ExactOn (contraction α') (forestSpan G Finset.univ) →
      (row.1:ℚ)/1000≤(Module.finrank ℚ S:ℚ)/P →
      (Module.finrank ℚ S:ℚ)/P≤(row.2.1:ℚ)/1000 →
      ∃ β : Fin n→L, ((row.2.2.1:ℚ)/1000)*a <
        (Module.finrank L (S'.map (contraction β)):ℚ)/P)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G (k+2) F) (hI : Intersecting F) :
    F.card≤maxStar G (k+2) := by
  by_contra! h
  have H : (maxStar G (k+2):ℚ)<F.card := by exact_mod_cast h
  obtain ⟨B,hBF,hB,hBI,α,i,exα,hL,hU,hRank⟩ :=
    tree_two_covector_rank_bound hG hk hm hReplay root hF hI H T₂ hT₂ hT₇
  have badB : (maxStar G (k+2):ℚ)<B.card := by rwa [hBF]
  obtain ⟨β,hβ⟩ := spectral B α i hB hBI badB exα hL hU
  exact (not_lt_of_ge (hRank β).le) hβ

#print axioms tree_no_counterexample_of_spectral

end HTTrees.Exterior
