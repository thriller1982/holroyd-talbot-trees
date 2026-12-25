module

public import HTTrees.TreeJ7RationalEndpoint
public import HTTrees.TreeJ7RationalSpecialization
public import HTTrees.TreeJ2TripleChoice
public import HTTrees.Section8J4Intervals

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation ExactCover PowerSeries
open scoped PowerSeries

/-- All of Section 7, conditional only on the numerical J2/J7 covers
and the already verified per-rank C1 row. The second rank upper bound
holds over the covector field, hence for a generic second covector. -/
theorem tree_two_covector_rank_bound {n k : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hk : 60≤k) (hm : MinRankOn G Finset.univ (2*k+4))
    (hReplay : c1ScalarRowReplay (min (k+2) 160)=true) (root : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G (k+2) F) (hI : Intersecting F)
    (hSM : (maxStar G (k+2):ℚ)<F.card)
    (T₂ : GridCover (Fin (.j2 : System).ncut) Witness)
    (hT₂ : T₂.valid (certificateCheck .j2 0 atomColumns) (orderRequired .j2) (unitGrid .j2))
    (hT₇ : ∀ i : Fin 6, ∃ T : GridCover (Fin (.j7 : System).ncut) Witness,
      T.valid (certificateCheck .j7 i.val atomColumns) (orderRequired .j7) (unitGrid .j7)) :
    ∃ B, B.card=F.card ∧ UniformIndependent G (k+2) B ∧ Intersecting B ∧
    ∃ (α : Fin n→ℚ) (i : Fin 6),
      let L := CovectorField (Fin n)
      let α' : Fin n→L := fun v=>algebraMap ℚ L (α v)
      let S := (faceSpan (K:=ℚ) B).map (contraction α)
      let S' := (faceSpan (K:=L) B).map (contraction α')
      let P := c1P G (k+2)
      let a := c1T G (k+2)
      let row := j4[i.val]?.getD (0,0,0,0)
      ExactOn (contraction α') (forestSpan G Finset.univ) ∧
      (row.1:ℚ)/1000≤(Module.finrank ℚ S:ℚ)/P ∧
      (Module.finrank ℚ S:ℚ)/P≤(row.2.1:ℚ)/1000 ∧
      ∀ β : Fin n→L, (Module.finrank L (S'.map (contraction β)):ℚ)/P<
        ((row.2.2.1:ℚ)/1000)*a := by
  obtain ⟨B,hBF,hB,hBI,p,q,x,y,p',q',x',y',p₃,q₃,x₃,y₃,e,e',e₃,dis13,dis23,lx,ly,lx',ly',lx₃,ly₃,
    dis12,sx,sy,sx',sy',C,hC,caseC,hL,hU,hMax,hMax₃⟩ :=
    tree_choose_first_covector_triple hG hk hm hReplay root hF hI hSM T₂ hT₂
  let L := CovectorField (Fin n)
  let α : Fin n→ℚ := supportCovector C
  let α' : Fin n→L := fun v => algebraMap ℚ L (α v)
  let S := (faceSpan (K:=ℚ) B).map (contraction α)
  let P := c1P G (k+2)
  have Hm : MinRankOn G Finset.univ (2*(k+2)) := by rwa [show 2*(k+2)=2*k+4 by omega]
  have adm : IsAdmissible G Finset.univ (2*((k+2:ℕ):ℤ)) := by
    change MinRankOn G Finset.univ (2*((k+2:ℕ):ℤ)).toNat
    simpa only [show (2*((k+2:ℕ):ℤ)).toNat=2*k+4 by omega] using hm
  have PP : 0<P := c1P_pos hG.isAcyclic (by omega) adm
  obtain ⟨i,Li,Ui⟩ := j4_intervals_cover ((le_div_iff₀ PP).mpr (by norm_num at hL ⊢; exact hL)) ((div_le_iff₀ PP).mpr hU)
  obtain ⟨T,HT⟩ := hT₇ i
  have ax : α' x≠0 := by simp [α',α,supportCovector,hC (show x∈({x,y}:Finset (Fin n)) by simp)]
  have ay : α' y≠0 := by simp [α',α,supportCovector,hC (show y∈({x,y}:Finset (Fin n)) by simp)]
  have badB : (maxStar G (k+2):ℚ)<B.card := by rwa [hBF]
  have AL (b : Fin n→ℚ) :=
    tree_j7_rational_endpoint hG (by omega) Hm hReplay root hB hBI badB e e' e₃ dis12 dis13 dis23
      lx ly lx' C hC caseC i T HT hMax₃ hU Li Ui b
  refine ⟨B,hBF,hB,hBI,α,i,e.exact α' ax ay,Li,Ui,?_⟩
  intro β
  have E : scalarGroundSpan (Q:=L) S=(faceSpan (K:=L) B).map (contraction α') := by
    change scalarGroundSpan (Q:=L) ((faceSpan (K:=ℚ) B).map (contraction α))=_
    rw [← scalarGroundSpan_map _ _ (fun x=>(exteriorScalarEmbed_contraction α x).symm),
      scalarGroundSpan_faceSpan]
  obtain ⟨b,hb⟩ := contraction_rank_rational_specialization (scalarGroundSpan (Q:=L) S) β
  rw [scalarGroundSpan_map _ _ (fun x=>(exteriorScalarEmbed_contraction b x).symm),
    finrank_scalarGroundSpan,E] at hb
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hb) PP.le).trans_lt (AL b)

#print axioms tree_two_covector_rank_bound

end HTTrees.Exterior
