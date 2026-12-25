module

public import HTTrees.TreeJ7ExceptionalHomotopy
public import HTTrees.TreeJ7ExceptionalMasks
public import HTTrees.TreeJ7SecondAmbient
public import HTTrees.TreeJ7Normalization
public import HTTrees.ForestReduction
public import HTTrees.ExteriorAtomicTransitionCuts

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic ExactCover PowerSeries
open scoped PowerSeries

/-- Exceptional J7 ambient data from the two protected edges and
the independent first support. The two corrected numerator
series are linked by the same mask homology, and both satisfy
the same depth requirement as the ordinary ambient. -/
theorem j7_exceptional_ambient {n k : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hn : 2*k+3≤n) (hm : MinRankOn G Finset.univ (2*k+4))
    {v p y q p' q' x' y' : Fin n} (hv : LeafAt G v p) (hy : LeafAt G y q)
    (edge : G.Adj p q) (e3 : SupportEdge G Finset.univ p' q' x' y')
    (hxv : x'≠v) (hypv : y'≠v) (hxp : x'≠p) (hypp : y'≠p)
    {C : Finset (Fin n)} (hC : C⊆outsideClosed G Finset.univ v) (hyC : y∈C)
    (hIC : Independent G C) (a b : Fin n→ℚ)
    (ha : ∀ x∉C, a x=0) (han : ∀ x∈C, a x≠0)
    (ap' : a p'=0) (ax' : a x'=0) (ay' : a y'=0)
    (bp' : b p'=0) (bx' : b x'≠0) (by' : b y'≠0) :
    let J := outsideClosed G Finset.univ v
    let H := (Finset.univ : Finset (Fin n)).erase v
    let A := (ExteriorAmbient.forestImage G J a).kernelAgain b
    let B := (ExteriorAmbient.forestKernel G H a).kernelAgain b
    let hom := homologySeries G J (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x))
    A.HasDepth (2*k+1) ∧ B.HasDepth (2*k+1) ∧
    A.normalization (2*k+1)=dimensionNormalize (2*k+3) (independenceSeries G J X-hom) ∧
    B.normalization (2*k+1)=dimensionNormalize (2*k+3) (independenceSeries G H X+X*hom) := by
  let J := outsideClosed G Finset.univ v
  let H := (Finset.univ : Finset (Fin n)).erase v
  have HJ : J⊆H := fun z hz => Finset.mem_erase.mpr
    ⟨(mem_outsideClosed.mp hz).2.1,(mem_outsideClosed.mp hz).1⟩
  have inJ {w : Fin n} (hwv : w≠v) (hwp : w≠p) : w∈J :=
    mem_outsideClosed.mpr ⟨Finset.mem_univ _,hwv,fun h =>hwp (hv.2 w h)⟩
  have eJ : SupportEdge G J p' q' x' y' :=
    e3.restrict (Finset.subset_univ _) (inJ hxv hxp) (inJ hypv hypp)
  have eH : SupportEdge G H p' q' x' y' :=
    e3.restrict (Finset.subset_univ _) (HJ (inJ hxv hxp)) (HJ (inJ hypv hypp))
  let L := CovectorField (Fin n)
  let a' : Fin n→L := fun x => algebraMap ℚ L (a x)
  let b' : Fin n→L := fun x => algebraMap ℚ L (b x)
  have zeroA {x : Fin n} (h : a x=0) : a' x=0 := by simp [a',h]
  have zeroB {x : Fin n} (h : b x=0) : b' x=0 := by simp [b',h]
  have nzB {x : Fin n} (h : b x≠0) : b' x≠0 := by simp [b',h]
  have exJ := (j7_exceptional_second_exact eJ a' b' (zeroA ap') (zeroB bp')
    (zeroA ax') (zeroA ay') (nzB bx') (nzB by')).2
  have exH := (j7_exceptional_second_exact eH a' b' (zeroA ap') (zeroB bp')
    (zeroA ax') (zeroA ay') (nzB bx') (nzB by')).1
  have exJg := j7_exact_on_graded_image a b exJ
  have exHg := j7_exact_on_graded_kernel a b exH
  have hMJ : MinRankOn G J (2*k+3) := by simpa [J] using hm.outsideClosed (Finset.mem_univ v)
  have hMH : MinRankOn G H (2*k+3) := by simpa [H] using hm.erase v
  have Jdepth : (ExteriorAmbient.forestImage G J a).HasDepth (2*k+2) := by
    have d := (covector_ordered_support_depth hG hMJ a ha (fun x hx=>han x (Finset.mem_inter.mp hx).2) (Or.inl hIC)).2
    change (covectorForestImage G J a).HasDepth (covectorGround (Fin n) 0) Finset.univ (2*k+2)
    simpa only [show 2*k+3-1=2*k+2 by omega] using d
  have Hdepth : (ExteriorAmbient.forestKernel G H a).HasDepth (2*k+2) := by
    have d := (covector_ordered_support_depth hG hMH a ha (fun x hx=>han x (Finset.mem_inter.mp hx).2) (Or.inl hIC)).1
    change (covectorForestKernel G H a).HasDepth (covectorGround (Fin n) 0) Finset.univ (2*k+2)
    simpa only [show 2*k+3-1=2*k+2 by omega] using d
  have JD := ExteriorAmbient.kernelAgain_depth_of_exact _ (by omega) Jdepth b (fun j _=>exJg j)
  have HD := ExteriorAmbient.kernelAgain_depth_of_exact _ (by omega) Hdepth b (fun j _=>exHg j)
  rw [show 2*k+2-1=2*k+1 by omega] at JD HD
  have HE : homologySeries G H a'=homologySeries G J a' :=
    j7_exceptional_homology_eq hv hy edge hyC hC hIC a'
      (fun x hx=>zeroA (ha x hx)) (fun x hx=>by simp [a',han x hx])
  have ND := j7_exceptional_normalizations G J H a b exJg exHg HE (2*k+1)
  exact ⟨JD,HD,ND.1,ND.2⟩

#print axioms j7_exceptional_ambient

end HTTrees.Exterior
