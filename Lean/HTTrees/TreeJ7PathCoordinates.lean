module

public import HTTrees.TreeJ7OrdinaryJump
public import HTTrees.TreeJ5InitialBelow

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation ExactCover

variable {V : Type*} [LinearOrder V]

noncomputable def restrictCovector (S : Finset V) (b : V→ℚ) : V→ℚ :=
  fun x=>if x∈S then b x else 0

theorem restrictCovector_insert {S : Finset V} {v : V} (hv : v∉S) (b : V→ℚ) :
    restrictCovector (insert v S) b = fun x=>restrictCovector S b x+b v*(if x=v then 1 else 0) := by
  funext x
  by_cases h : x=v
  · subst x
    simp [restrictCovector,hv]
  · simp [restrictCovector,h]

theorem contraction_restrict_insert_agree {S : Finset V} {v : V} (b : V→ℚ)
    (w : E ℚ V) (hw : coordinate ℚ v w=0) :
    contraction (restrictCovector (insert v S) b) w=contraction (restrictCovector S b) w := by
  by_cases hv : v∈S
  · rw [Finset.insert_eq_of_mem hv]
  · rw [restrictCovector_insert hv]
    change contraction (restrictCovector S b+b v • (fun x=>if x=v then (1:ℚ) else 0)) w=_
    rw [show contraction (restrictCovector S b+b v • (fun x=>if x=v then (1:ℚ) else 0)) =
      contraction (restrictCovector S b)+b v • coordinate ℚ v from by
        exact (map_add (contractionLinear (K:=ℚ) (V:=V)) _ _).trans (by rw [map_smul]; rfl)]
    simp [hw]

theorem restrictCovector_minor {S : Finset V} {x y : V} (a b : V→ℚ) (hx : x∈S) (hy : y∈S) :
    minor a (restrictCovector S b) x y=minor a b x y := by
  simp [minor,restrictCovector,hx,hy]

/-- The excluded middle-rank interval stated directly for the second
image, so it can be used along a covector path. -/
theorem tree_j5_no_middle_rank {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hr : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : c1ScalarRowReplay (min r 160)=true) (root : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hSM : (maxStar G r : ℚ)<F.card) (α γ : Fin n→ℚ)
    (exa : ExactOn (contraction (fun x=>algebraMap ℚ (CovectorField (Fin n)) (α x))) (forestSpan G Finset.univ))
    (exb : ExactOn (contraction (fun x=>algebraMap ℚ (CovectorField (Fin n)) (γ x)))
      (CycleSpace (contraction (fun x=>algebraMap ℚ (CovectorField (Fin n)) (α x))) (forestSpan G Finset.univ)))
    (i : Fin 6) :
    let S := (faceSpan (K:=ℚ) F).map (contraction α)
    let T := j4[i.val]?.getD (0,0,0,0)
    let P := c1P G r
    let x := (Module.finrank ℚ (S.map (contraction γ)):ℚ)/P
    (T.1:ℚ)/1000≤(Module.finrank ℚ S:ℚ)/P →
    (Module.finrank ℚ S:ℚ)/P≤(T.2.1:ℚ)/1000 →
    ((T.2.2.1:ℚ)/1000)*c1T G r≤x → x≤((T.2.2.2:ℚ)/1000)*c1T G r → False := by
  intro S T P x hL hU h0 h1
  letI : Module.Finite ℚ (E ℚ (Fin n)) := Module.Finite.of_basis faceBasis
  let y := (Module.finrank ℚ (CycleSpace (contraction γ) S):ℚ)/P
  have E : x+y=(Module.finrank ℚ S:ℚ)/P := by
    change _/P+_/P=_
    rw [← add_div]
    congr 1
    exact_mod_cast (dimension_split (contraction γ) S).symm
  exact tree_j5_bands_excluded hG hr hm hReplay root hF hI hSM α γ exa exb i
    (E.symm ▸ hL) (E.symm ▸ hU) h0 h1

#print axioms contraction_restrict_insert_agree
#print axioms tree_j5_no_middle_rank

end HTTrees.Exterior
