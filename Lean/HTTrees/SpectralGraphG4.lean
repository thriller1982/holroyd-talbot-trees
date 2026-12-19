module

public import HTTrees.SpectralGraphFamilies
public import HTTrees.SpectralG2
public import HTTrees.SpectralMainInequality

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)

/-- Section 9 through G4, in unnormalized masses. The only spectral input
is the numeric comparison of the simultaneous squared mode factors. -/
theorem spectral_graph_G4 {G : SimpleGraph Vₙ} (hG : G.IsTree)
    {s : ℕ} (hs : 61 ≤ s) (hn : 2*(s+1) ≤ n) (hm : MinRankOn G Finset.univ (2*(s+1)))
    {B : Finset (Finset Vₙ)} (hB : UniformIndependent G (s+1) B) (hI : Intersecting B)
    (a : Vₙ→ℚ)
    (exa : ExactOn (contraction (fun x=>algebraMap ℚ Lₙ (a x))) (forestSpan G Finset.univ))
    (lim d T : ℚ)
    (mode : ∀ k, 0<k → k<s → ∀ i, 1 ≤ i → i ≤ k →
      spectralDir k s i+(17/4)*spectralRect k s i*(1-spectralC k s*spectralHarmonicIndex k s i)^2
       ≤  ((k:ℚ)/s)^2+(17/4)*((k:ℚ)/s)^8) :
    let K := headDeletion (spectralForestFamily G a)
    let P := c1P G (s+1)
    let Z := momentL G Finset.univ (s+1) (X*X)
    let P₀ := momentL G Finset.univ (s+1) 1
    let B₀ := P-Z
    let C₀ := P₀-2*P+Z
    let X₀ := (Module.finrank ℚ ((faceSpan (K:=ℚ) B).map (contraction a)):ℚ)
    let γ := covectorMatrix n ⟨0,by omega⟩
    let X' := (faceSpan (K:=Lₙ) B).map (contraction (fun x=>algebraMap ℚ Lₙ (a x)))
    let V := X₀-lim
    (Module.finrank Lₙ (X'.map (contraction γ)):ℚ) ≤ lim →
    0<V → V<B₀ → 0<C₀ → X₀<d → d ≤ B.card → B₀+C₀-d+X₀ ≤ T →
    ∀ R : ℚ, 0 ≤ R → R^2≤(17/4)*B₀*C₀ →
    B₀*V/(B₀-V)*((B₀+(17/4)*C₀+2*R)/T-1-(17/4))  ≤ 
      B₀*spectralOutputBudget K s := by
  intro K P Z P₀ B₀ C₀ X₀ γ X' V hLim hV hVB hC hX hD hT R hR hSq
  have hn' : 0<n := by omega
  have hh := spectralForest_deletion_ambient hG.isAcyclic hm hn a exa
  obtain ⟨hd,hS,he,hCf⟩ := hh
  have he' : FacesExtendTo K (2*s) := by simpa [K,show 2*(s+1)-2=2*s by omega] using he
  have hCf' : ∀ j  ≤  s+1, coeff j (shiftedNormalized K (2*s)) =
      coeff j (forestH G Finset.univ ((2*(s+1):ℕ):ℤ)) := by
    intro j hj
    simpa [K,show 2*(s+1)-2=2*s by omega] using hCf j (by omega)
  obtain ⟨Wb,Wc⟩ := spectral_forest_weight_sums (s:=s) (by omega) a hCf' hd hS he'
  change (∑ j∈Finset.range (s+1),spectralBaseWeight K s s j)=B₀ at Wb
  change (∑ j∈Finset.range (s+2),spectralBaseWeight K (s+1) s j)=C₀ at Wc
  have hM : DownwardFaces (spectralForestFamily G a) := by
    rw [spectralForestFamily_eq_rational]
    let K₀ := ExteriorAmbient.forestKernel G Finset.univ a
    exact rationalGradedFaces_downward _ (graded_total_stable_contraction _ K₀.rationalContract)
  let U := faceSpan (K:=ℚ) B
  let X := U.map (contraction a)
  let W := CycleSpace (contraction a) U
  let A := headDeletion (rationalGradedFaces X)
  let H := headLink (rationalGradedFaces W)
  let J := headDeletion (rationalGradedFaces W)
  have ex := spectral_graph_families (s:=s) (by omega) hn' hB hI a hM
  dsimp only at ex
  obtain ⟨hA,hH,hJ,sA,sH,sJ,rA,rH,rJ,cH,cJ,sizeA,sizeW⟩ := ex
  change A.card+Module.finrank Lₙ (X'.map (contraction γ))=Module.finrank ℚ X at sizeA
  change H.card+J.card+Module.finrank ℚ X=B.card at sizeW
  have SA := congrArg (fun x : ℕ=>(x:ℚ)) sizeA
  have SW := congrArg (fun x : ℕ=>(x:ℚ)) sizeW
  push_cast at SA SW
  change (A.card:ℚ)+_ = X₀ at SA
  change (H.card:ℚ)+J.card+X₀ = B.card at SW
  have VA : V ≤ (A.card:ℚ) := by dsimp [V]; linarith only [SA,hLim]
  have NA : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hV.trans_le VA)
  have NH : H.Nonempty∨J.Nonempty := by
    by_contra! h
    have HZ := h.1
    have JZ := h.2
    simp [HZ,JZ] at SW
    linarith only [SW,hX,hD]
  have bpos : 0<B₀ := hV.trans hVB
  have ba : 0<∑ j∈Finset.range (s+1),spectralBaseWeight K s s j := Wb.symm ▸ bpos
  have G2 := spectral_G2_counts (by omega : 2 ≤ s) hd hS he' hA hH hJ sA sH sJ rA rH rJ ba
  dsimp only at G2
  rw [Wb,Wc] at G2
  obtain ⟨ua,uh,uj,GG⟩ := spectral_G3_average hs NA NH sA sH sJ rA rH rJ
    (fun C hc T ht=>Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp (cH C hc T ht))) cJ ba mode
  have hbudget : 0 ≤ spectralOutputBudget K s := by
    unfold spectralOutputBudget
    exact div_nonneg (Finset.sum_nonneg fun j _=>by unfold spectralBaseWeight; positivity) ba.le
  apply spectral_required_moment bpos hC ua uh uj hR hSq hV.le hVB (VA.trans G2.1) _ hbudget GG
  linarith only [G2.2,SW,hD,hT]

#print axioms spectral_graph_G4
end HTTrees.Exterior
