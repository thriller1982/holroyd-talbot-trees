module

public import HTTrees.TreeInitialPairDyadicGrid
public import HTTrees.TreeInitialPairLift
public import HTTrees.ExteriorSingleVertex
public import HTTrees.ExteriorAtomicError
public import HTTrees.CentralQuotaError

@[expose] public section

namespace HTTrees.Exterior

open ExactCover ForestAnalytic PowerSeries
open scoped PowerSeries

theorem initial_pair_grid_moment {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (D : Finset V) {p q d i : ℕ} (hi : i≤2^d) (hp : d≤p) (hq : d≤q) :
    atomicQuotaMass (forestH G D ((p+q:ℕ):ℤ)) p q ((i:ℚ)/2^d)=
      momentL G D p (initialGridPoly d i) := by
  rw [initial_grid_mass_eq_phi _ _ _ hi hp hq,forest_phi_actual_coeff _ _ (Nat.le_add_right p q)]
  rfl

theorem initial_pair_near_error {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {D : Finset V} {r : ℕ} (hr : 62≤r)
    (hm : IsAdmissible G D (2*r)) (hn : 4*r≤D.card) :
    ((2*r-2).choose (r-1):ℚ)<(2/1000000)*momentL G D r X := by
  have E := forest_centralCost_cubic_error hG D hr hm hn
  have Q : (62:ℚ)≤r := by exact_mod_cast hr
  have W : (1:ℚ)≤(2/1000000)*(3*(r:ℚ)^3) := by
    have T : (62:ℚ)^3≤(r:ℚ)^3 := pow_le_pow_left₀ (by norm_num) Q _
    linarith
  have N : 0≤((2*r-2).choose (r-1):ℚ) := by positivity
  calc
    _ ≤ ((2/1000000:ℚ)*(3*(r:ℚ)^3))*((2*r-2).choose (r-1):ℚ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right W N
    _ = (2/1000000:ℚ)*(3*(r:ℚ)^3*((2*r-2).choose (r-1):ℚ)) := by ring
    _ < _ := mul_lt_mul_of_pos_left E (by norm_num : (0:ℚ)<2/1000000)


/-- The two conclusions of P4 on the dyadic grid, after the actual traces
have been placed into their rank domains. -/
theorem initial_pair_grid_cross {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {D E U H : Finset (Fin n)}
    (hr : 62≤r) (hm : IsAdmissible G D (2*r)) (hn : 4*r≤D.card)
    (hE : MinRankOn G E (2*r-2)) (hU : MinRankOn G U (2*r-2)) (hH : MinRankOn G H (2*r-2))
    {M W J : Finset (Finset (Fin n))}
    (mE : M⊆degreeFaces G E r)
    (wH : W⊆degreeFaces G H (r-1))
    (jU : J⊆degreeFaces G U (r-2))
    (wc : ∀ A∈W,∀ B∈M,¬Disjoint A B)
    (jc : ∀ A∈J,∀ B∈M,¬Disjoint A B)
    {i : ℕ} (hi : i≤1024)
    (cut : momentL G E r (initialGridPoly 10 (1024-i))+
       (2/1000000)*momentL G D r X < (M.card:ℚ)) :
    (W.card:ℚ)≤momentL G H (r-1) (initialGridPoly 10 i)+(2/1000000)*momentL G D r X ∧
    (J.card:ℚ)≤momentL G U (r-2) (initialGridPoly 10 i) := by
  let s : ℚ := (i:ℚ)/1024
  let P := momentL G D r X
  let eps : ℚ := (2/1000000)*P
  let ambE := ExteriorAmbient.forestWhole G E
  let ambH := ExteriorAmbient.forestWhole G H
  let ambU := ExteriorAmbient.forestWhole G U
  have N : 2*r-2≤n := by have H := Finset.card_le_univ D; rw [Fintype.card_fin] at H; omega
  have C : 1-s=((1024-i:ℕ):ℚ)/2^10 := by
    dsimp [s]
    rw [Nat.cast_sub hi]
    norm_num
    ring
  have pow10 : (2:ℕ)^10=1024 := by decide
  have XHi : i≤2^10 := by omega
  have XLo : 1024-i≤2^10 := by omega
  have sEQ : s=(i:ℚ)/2^10 := by norm_num [s]
  have subW : faceSpan (K:=ℚ) W≤ambH.rational.piece (r-1) :=
    Submodule.span_mono (Set.image_mono wH)
  have subJ : faceSpan (K:=ℚ) J≤ambU.rational.piece (r-2) :=
    Submodule.span_mono (Set.image_mono jU)
  have subM : faceSpan (K:=ℚ) M≤ambE.rational.piece r :=
    Submodule.span_mono (Set.image_mono mE)
  have WC : WedgeZero (faceSpan (K:=ℚ) W) (faceSpan M) :=
    fun _ H₁ _ H₂ => faceSpan_mul_eq_zero wc H₁ H₂
  have JC : WedgeZero (faceSpan (K:=ℚ) J) (faceSpan M) :=
    fun _ H₁ _ H₂ => faceSpan_mul_eq_zero jc H₁ H₂
  have fin (F : Finset (Finset (Fin n))) : Module.finrank ℚ (faceSpan (K:=ℚ) F)=F.card :=
    (Module.finrank_eq_card_basis (faceSpanBasis (L:=ℚ) F)).trans (Fintype.card_coe _)
  have DE : ambE.HasDepth (2*r-2) := ExteriorAmbient.forestWhole_depth hG hE
  have DH : ambH.HasDepth (2*r-2) := ExteriorAmbient.forestWhole_depth hG hH
  have DU : ambU.HasDepth (2*r-2) := ExteriorAmbient.forestWhole_depth hG hU
  have ED (A : ExteriorAmbient n) (p q : ℕ) (h : p+q=2*r-2) : A.cutError p q≤eps := by
    have I := A.cutError_le_central (p:=p) (q:=q) (k:=r-2) (by omega)
    rw [show 2*(r-2)+2=2*r-2 by omega,show r-2+1=r-1 by omega] at I
    exact I.trans (initial_pair_near_error hG hr hm hn).le
  have EQ1 : (r-1)+r-1=2*r-2 := by omega
  obtain ⟨t,t0,t1,hw,hm'⟩ := ambH.atomic_near_cross_cut ambE (p:=r-1) (q:=r) (by omega) (by omega)
    (by omega) (by simpa only [EQ1] using DH) (by simpa only [EQ1] using DE) subW subM WC
  rw [fin,ExteriorAmbient.atomicCutMass] at hw hm'
  dsimp only [ambH,ambE] at hw hm'
  rw [ExteriorAmbient.forestWhole_normalization] at hw hm'
  have EW : (ExteriorAmbient.forestWhole G H).cutError (r-1) (r-1)≤eps := ED _ _ _ (by omega)
  have EM : (ExteriorAmbient.forestWhole G E).cutError r (r-1-1)≤eps := ED _ _ _ (by omega)
  dsimp only [eps,P] at EW EM
  have T : t≤s := by
    by_contra! h
    have H0 : CoeffNN (forestH G E ((r+(r-1-1):ℕ):ℤ)) := by
      apply coeffNN_forestH hG
      change MinRankOn G E ((r+(r-1-1):ℕ):ℤ).toNat
      rw [Int.toNat_natCast,show r+(r-1-1)=2*r-2 by omega]
      exact hE
    have B := (atomicQuotaMass_mono H0 r (r-1-1)) (show 1-t≤1-s by linarith)
    rw [C,initial_pair_grid_moment G E XLo (by omega) (by omega)] at B
    linarith only [hm',B,EM,cut]
  constructor
  · have H0 : CoeffNN (forestH G H ((r-1+(r-1):ℕ):ℤ)) := by
      apply coeffNN_forestH hG
      change MinRankOn G H ((r-1+(r-1):ℕ):ℤ).toNat
      rw [Int.toNat_natCast,show r-1+(r-1)=2*r-2 by omega]
      exact hH
    have B := (atomicQuotaMass_mono H0 (r-1) (r-1)) T
    rw [sEQ,initial_pair_grid_moment G H XHi (by omega) (by omega)] at B
    linarith only [hw,B,EW]
  · have EQ2 : r-2+r=2*r-2 := by omega
    obtain ⟨t,ht,hw,hm'⟩ := ambU.atomic_cross_cut ambE (p:=r-2) (q:=r) (by omega) (by omega)
      (by omega) (by simpa only [EQ2] using DU) (by simpa only [EQ2] using DE) subJ subM JC
    rw [fin,ExteriorAmbient.atomicCutMass] at hw hm'
    dsimp only [ambU,ambE] at hw hm'
    rw [ExteriorAmbient.forestWhole_normalization] at hw hm'
    have lt : t≤s := by
      by_contra! h
      have H0 : CoeffNN (forestH G E ((r+(r-2):ℕ):ℤ)) := by
        apply coeffNN_forestH hG
        change MinRankOn G E ((r+(r-2):ℕ):ℤ).toNat
        rw [Int.toNat_natCast,show r+(r-2)=2*r-2 by omega]
        exact hE
      have B := (atomicQuotaMass_mono H0 r (r-2)) (show 1-t≤1-s by linarith)
      rw [C,initial_pair_grid_moment G E XLo (by omega) (by omega)] at B
      have Z : 0≤eps := by
        dsimp only [eps,P]
        have W := forest_centralCost_cubic_error hG D hr hm hn
        exact mul_nonneg (by norm_num) ((by positivity : 0≤(3:ℚ)*(r:ℚ)^3*((2*r-2).choose (r-1):ℚ)).trans W.le)
      dsimp only [eps,P] at Z
      linarith only [hm',B,cut,Z]
    have H0 : CoeffNN (forestH G U ((r-2+r:ℕ):ℤ)) := by
      apply coeffNN_forestH hG
      change MinRankOn G U ((r-2+r:ℕ):ℤ).toNat
      rw [Int.toNat_natCast,EQ2]
      exact hU
    have B := (atomicQuotaMass_mono H0 (r-2) r) lt
    rw [sEQ,initial_pair_grid_moment G U XHi (by omega) (by omega)] at B
    exact hw.trans B

#print axioms initial_pair_near_error
#print axioms initial_pair_grid_cross

theorem initial_pair_actual_grid_cross {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {D : Finset (Fin n)} {x y p q : Fin n} (xy : x≠y)
    (edge : SupportEdge G D p q x y) (hp : p∈D) (hq : q∈D)
    (hl : ∀ w∈D, G.Adj x w → w=p) (hx : G.Adj x p) (hy : G.Adj y q)
    (hr : 62≤r) (hm : MinRankOn G D (2*r)) (hn : 4*r≤D.card)
    {F : Finset (Finset (Fin n))} (hF : F⊆degreeFaces G D r) (hI : Intersecting F)
    {i : ℕ} (hi : i≤1024) :
    let E := (D.erase x).erase y
    let U := (E.erase p).erase q
    let H := insert x U
    let eps := (2/1000000)*momentL G D r X
    momentL G E r (initialGridPoly 10 (1024-i))+eps < ((initialPairNone F x y).card:ℚ) →
      ((initialPairLifted F x y p q).card:ℚ)≤momentL G H (r-1) (initialGridPoly 10 i)+eps ∧
      ((initialPairBoth F x y).card:ℚ)≤momentL G U (r-2) (initialGridPoly 10 i) := by
  dsimp only
  intro hi'
  have ⟨de,_,_,du,dh⟩ := initial_pair_domains edge hp hq hx hy hm (by omega)
  have ⟨me,ju,wh⟩ := initial_pair_lifted_domains xy hl hx hy (by omega) hF
  have ⟨wc,jc⟩ := initial_pair_lifted_cross (by omega : 0<r)
    (fun A h => (mem_degreeFaces.mp (hF h)).2.2) hI x y p q
  have hm' : IsAdmissible G D (2*r:ℤ) := by
    change MinRankOn G D (2*r:ℤ).toNat
    simpa only [show (2*r:ℤ).toNat=2*r by omega] using hm
  have dh' : MinRankOn G (insert x (((((D.erase x).erase y).erase p).erase q))) (2*r-2) :=
    fun s hs => (show 2*r-2≤2*r-1 by omega).trans (dh s hs)
  have C := initial_pair_grid_cross hG hr hm' hn de du dh' me wh ju wc jc hi hi'
  rw [initial_pair_double_card] at C
  exact C

/-- Least admissible grid index, including the terminal fallback. -/
theorem initial_pair_grid_select {m w h : ℚ} (A B C : ℕ → ℚ)
    (hp : ∀ (i : ℕ), 513 ≤ i → i ≤ 1024 → A i < m → w ≤ B i ∧ h ≤ C i)
    (hlast : w ≤ B 1024 ∧ h ≤ C 1024) :
    ∃ (i : ℕ), 513 ≤ i ∧ i ≤ 1024 ∧ (w ≤ B i ∧ h ≤ C i) ∧ (513 < i → m ≤ A (i-1)) := by
  classical
  let P (j : ℕ) := 513 ≤ j ∧ (j=1024 ∨ A j < m)
  have ex : ∃ j, P j := ⟨1024,by decide,Or.inl rfl⟩
  let i := Nat.find ex
  have ispec : P i := Nat.find_spec ex
  have lo : 513 ≤ i := ispec.1
  have up : i ≤ 1024 := Nat.find_min' ex (by exact ⟨by decide,Or.inl rfl⟩)
  have atI : w ≤ B i ∧ h ≤ C i := by
    rcases ispec.2 with he|ha
    · simpa only [he] using hlast
    · exact hp i lo up ha
  refine ⟨i,lo,up,atI,?_⟩
  intro l
  by_contra! bad
  have E : P (i-1) := ⟨by omega,Or.inr bad⟩
  have F := Nat.find_min' ex E
  change i ≤ i-1 at F
  omega

#print axioms initial_pair_actual_grid_cross
#print axioms initial_pair_grid_select

end HTTrees.Exterior
