module

public import HTTrees.SpectralPositiveScaling
public import HTTrees.SpectralG10Graph
public import HTTrees.SpectralModesAll
public import HTTrees.SpectralGraphG4
public import HTTrees.TreeSpectralFinish

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic SpectralCert Section8
open scoped BigOperators PowerSeries

variable {n : ℕ}

def SpectralG10Tests : Prop :=
  ∀ (i : Fin 4) (u v : ℚ), 0≤u → u≤1 → 0≤v → v≤1/62 → 0<g10 (dualRow i) u v

def SpectralG11Tests : Prop :=
  ∀ (i : Fin 4) (j : Fin 6) (z : Fin 3 → ℚ), rootG11.Contains z → feasibleG11 z →
    let q := j4[j.val]?.getD (0,0,0,0)
    let g := (q.2.2.1:ℚ)/1000
    0<g11 (dualRow i) ((q.1:ℚ)/1000) g (z 0) (z 1) (z 2) ∧
    0<g11 (dualRow i) ((q.2.1:ℚ)/1000) g (z 0) (z 1) (z 2)

theorem spectral_graph_G1 {s : ℕ} (hs : 61≤s) {G : SimpleGraph (Fin n)}
    (hG : G.IsTree) (root : Fin n) (hm : MinRankOn G Finset.univ (2*(s+1)))
    (hReplay : c1ScalarRowReplay (min (s+1) 160)=true)
    (test10 : SpectralG10Tests) (test11 : SpectralG11Tests)
    (F : Finset (Finset (Fin n))) (α : Fin n→ℚ) (j : Fin 6)
    (hF : UniformIndependent G (s+1) F) (hI : Intersecting F)
    (bad : (maxStar G (s+1):ℚ)<F.card)
    (exα : ExactOn (contraction (fun z=>algebraMap ℚ (CovectorField (Fin n)) (α z))) (forestSpan G Finset.univ)) :
    let S := (faceSpan (K:=ℚ) F).map (contraction α)
    let L := CovectorField (Fin n)
    let S' := (faceSpan (K:=L) F).map (contraction (fun z=>algebraMap ℚ L (α z)))
    let P := c1P G (s+1)
    let a := c1T G (s+1)
    let q := j4[j.val]?.getD (0,0,0,0)
    (q.1:ℚ)/1000≤(Module.finrank ℚ S:ℚ)/P →
    (Module.finrank ℚ S:ℚ)/P≤(q.2.1:ℚ)/1000 →
    ∃ γ : Fin n→L, ((q.2.2.1:ℚ)/1000)*a < (Module.finrank L (S'.map (contraction γ)):ℚ)/P := by
  intro S L S' P a q hx hx'
  let r := s+1
  let Z := momentL G Finset.univ r (X*X)
  let P₀ := momentL G Finset.univ r 1
  let v : ℚ := 1/(r:ℚ)
  let b := P₀/P
  let X₀ := (Module.finrank ℚ S:ℚ)
  let x := X₀/P
  let l := (q.1:ℚ)/1000
  let hi := (q.2.1:ℚ)/1000
  let g := (q.2.2.1:ℚ)/1000
  let η := (n:ℚ)/(r:ℚ)-4
  let H := forestH G Finset.univ ((2*r:ℕ):ℤ)
  let dₙ := templateQ0 a+(53/100)/(r:ℚ)
  let B := 1-a
  let C₀ := b-2+a
  let V := x-a*g
  let T := b-2+x+(1/2-a)/(61234/100000)-(53/100)*v
  let γ : Fin n→L := covectorMatrix n ⟨0,(Nat.zero_le _).trans_lt root.isLt⟩
  refine ⟨γ,?_⟩
  by_contra! less
  have rpos : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  have han : IsAdmissible G Finset.univ (2*(r:ℤ)) := by
    change MinRankOn G Finset.univ (2*(r:ℤ)).toNat
    simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
  have hn : 4*r≤n := by
    have hR : InRange G r := ⟨by omega,fun A hA=>hm A (maximalIn_univ_iff.mpr hA)⟩
    simpa only [Fintype.card_fin] using IsTree_four_mul_le_card hG hR
  have hp : 0<P := c1P_pos hG.isAcyclic (by omega) han
  have v0 : 0≤v := by dsimp [v]; positivity
  have v1 : v≤1/62 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast (show 62≤r by omega))
  obtain ⟨_,al,au,qlo,dq,qu,_,ord⟩ := tree_large_counterexample_window hG (by omega : 22≤r) hm hReplay root hF hI bad
  change a≤templateR-(35/100)/(r:ℚ) at au
  have av : a≤38766/100000-(35/100)*v := by simpa only [templateR,v,mul_one_div] using au
  have aU : a≤38766/100000 := by linarith only [av,v0]
  have ha : 0<a := by linarith only [al]
  obtain ⟨η0,η1,bU⟩ := spectral_graph_G5_upper (by omega) hG hm hp (qu.le.trans (by norm_num)) ord
  have ⟨eP,eZ,eP₀⟩ := spectral_graph_moment_eqs G r (by omega)
  change P = phi (r-1) (2*r-1) H at eP
  change Z = phi (r-2) (2*r-2) H at eZ
  change P₀ = phi r (2*r) H at eP₀
  have p0 : 0<P₀ := by
    have hh := forest_first_moment hG.isAcyclic Finset.univ han
      (by simpa only [Finset.card_univ,Fintype.card_fin] using hn) (by omega)
    have U : (0:ℚ) ≤ 38766/100000-(25/1000)/(r:ℚ) := by
      simp only [div_eq_mul_inv]
      have E : (25/1000:ℚ)*(r:ℚ)⁻¹ ≤ (25/1000)*(1/62) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [v,one_div] using v1
      linarith only [E]
    by_contra! e
    exact (not_le_of_gt hp) (hh.trans (mul_nonpos_of_nonneg_of_nonpos U e))
  have hC : CoeffNN H := by
    dsimp [H]
    push_cast
    exact coeffNN_forestH hG.isAcyclic han
  have br := spectral_moment_b_ratio H r (by omega) hC (eP ▸ hp) (eP₀ ▸ p0)
  rw [← eP,← eZ,← eP₀] at br
  have bR : (1+v)/(a+v)≤b := br.2
  have bL := spectral_domain_lower_b ha aU v0 v1 bR
  obtain ⟨i,ilo,ihi⟩ := dualRow_select η0 η1
  let c := dualRow i
  obtain ⟨hy,hY,hw,_,_,_,_,_,_,_⟩ := dualRow_coefficients i
  obtain ⟨l₀,h₁,g₀,g₁⟩ := j4_graph_bounds j
  obtain ⟨Bpos,Cpos,Vl,Vu,Vpos,Vcap,Tpos,Jcap⟩ :=
    spectral_graph_scalar_inequalities i al.le aU bL bU v0 v1 l₀ hx hx' h₁ g₀ g₁
  let z : Fin 3 → ℚ := ![a,b,v]
  have hz : rootG11.Contains z := by
    intro k
    fin_cases k
    · exact ⟨al.le,aU⟩
    · exact ⟨bL,bU⟩
    · exact ⟨v0,v1⟩
  have feas : feasibleG11 z := ⟨v0,ha,av,bR⟩
  obtain ⟨testl,testu⟩ := test11 i j z hz feas
  obtain ⟨R,R0,Rsq,Rstrict⟩ := scalar_g11_reverse Bpos Cpos Vl Vu hx hx' Jcap Tpos Vcap testl testu
  obtain ⟨R0',Rsq',strict'⟩ := spectral_scale_G11 hp R0 Rsq Rstrict Vcap Tpos
  have hE₁ : P*B=P-Z := by
    dsimp [B,a,c1T,Z]
    change P*(1-momentL G Finset.univ r (X*X)/P)=_
    field_simp [hp.ne']
  have hE₂ : P*C₀=P₀-2*P+Z := by
    dsimp [C₀,b,a,c1T,Z]
    change P*(P₀/P-2+momentL G Finset.univ r (X*X)/P)=_
    field_simp [hp.ne']
  have hE₃ : P*V=X₀-g*a*P := by
    dsimp only [V,x]
    field_simp [hp.ne']
    <;> ring
  have hE₄ : P*T=(P-Z)+(P₀-2*P+Z)-P*dₙ+X₀ := by
    unfold T b dₙ templateQ0 x v
    field_simp [hp.ne',rpos.ne']
    <;> ring
  have BB : 0<P-Z := hE₁ ▸ mul_pos hp Bpos
  have CC : 0<P₀-2*P+Z := hE₂ ▸ mul_pos hp Cpos
  have VV : 0<X₀-g*a*P := hE₃ ▸ mul_pos hp Vpos
  have VC : X₀-g*a*P<P-Z := by
    rw [← hE₁,← hE₃]; exact mul_lt_mul_of_pos_left Vcap hp
  have DX : X₀<P*dₙ := by
    have H₁ : x<dₙ := by linarith only [hx',h₁,qlo]
    exact (div_lt_iff₀ hp).mp H₁ |>.trans_eq (mul_comm _ _)
  have DD : P*dₙ≤(F.card:ℚ) := by
    have D := (le_div_iff₀ hp).mp dq
    linarith only [D,bad]
  have LI : (Module.finrank L (S'.map (contraction γ)):ℚ)≤g*a*P := (div_le_iff₀ hp).mp less
  have G4 := spectral_graph_G4 hG hs (by omega : 2*(s+1)≤n) hm hF hI α exα (g*a*P) (P*dₙ) (P*T)
    (fun k hk hks i hi hik=>spectral_mode_bound hs hk hks hi hik) LI VV VC CC DX DD hE₄.ge (P*R)
    R0' (by rwa [← hE₁,← hE₂])
  obtain ⟨two,no,_⟩ := tree_large_counterexample_support_cases hG (by omega : 22≤r) hm hReplay root hF hI bad
  have no' : ∀ v∈supportVertices G,(leavesAt G Finset.univ v).card=2 →
      ∀ w∈supportVertices G, ¬G.Adj v w := by
    intro v hv h2 w hw hadj
    have e := Finset.card_eq_zero.mp (no v hv h2)
    have mem : w ∈ c1SupportNeighbors G v := Finset.mem_inter.mpr ⟨mem_fractionalNeighbors.mpr hadj,hw⟩
    simpa [e] using mem
  have G10 := spectral_graph_G10 hs hG hn root hm two no' α exα c ilo ihi hy hY hw (test10 i) hp BB
  rw [hE₁,hE₂,hE₃] at strict'
  exact (not_lt_of_ge G10.le) (strict'.trans_le G4)

#print axioms spectral_graph_G1
end HTTrees.Exterior
