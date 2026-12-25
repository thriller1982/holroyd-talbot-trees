module

public import HTTrees.TreeInitialPairCutRows
public import HTTrees.TreeDegreeCap
public import HTTrees.TreeInitialPairNumericClose
public import HTTrees.TreeInitialPairLeafMass
public import HTTrees.TreeInitialPairP3Bridge

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

private theorem pair_div_max (a b : ℚ) {P : ℚ} (p : 0<P) :
    max a b/P=max (a/P) (b/P) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right h p.le)]
  · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right h p.le)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
/-- Initial pair contraction cap, with the two supports oriented so b≥c. -/
theorem initial_pair_rank_cap_oriented {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {D : Finset (Fin n)} {x y p q : Fin n} (xy : x≠y)
    (edge : SupportEdge G D p q x y) (hp : p∈D) (hq : q∈D)
    (hl : ∀ w∈D, G.Adj x w → w=p) (hx : G.Adj x p) (hy : G.Adj y q)
    (hr : 62≤r) (hm : MinRankOn G D (2*r)) (hn : 4*r≤D.card)
    {F : Finset (Finset (Fin n))} (hF : F⊆degreeFaces G D r) (hI : Intersecting F)
    (sx : LeafStable F p x) (sy : LeafStable F q y)
    (hbad : (maxStar G r:ℚ)<F.card)
    (hdeg : ∀ v,((F.filter (v∈ ·)).card:ℚ)≤(41/100)*momentL G D r X)
    (order : momentL G (outsideClosed G ((D.erase x).erase y) p) (r-2) 1≤
      momentL G (outsideClosed G ((D.erase x).erase y) q) (r-2) 1)
    (hC : 18/100≤1-(maxStar G r:ℚ)/momentL G D r X)
    (ha0 : 362/1000≤momentL G D r (X^2)/momentL G D r X)
    (ha1 : momentL G D r (X^2)/momentL G D r X≤
      1/2-(61234/100000)*(1-(maxStar G r:ℚ)/momentL G D r X))
    {v : Fin n → ℚ} (hv : ∀ u, u≠x → u≠y → v u=0) :
    (familyContractionRank F v:ℚ)<(486/1000)*momentL G D r X := by
  let E := (D.erase x).erase y
  let U := (E.erase p).erase q
  let A := outsideClosed G E p
  let B := outsideClosed G E q
  let H := insert x U
  let P := momentL G D r X
  let a := momentL G D r (X^2)/P
  let a₃ := momentL G D r (X^3)/P
  let m (S : Finset (Fin n)) (f : ℚ⟦X⟧) := momentL G S (r-2) f
  let j := m U 1/P
  let l := m U X/P
  let l₂ := m U (X^2)/P
  let c := m A 1/P
  let b := m B 1/P
  let C := 1-(maxStar G r:ℚ)/P
  let Z : PairPoint := (b,C,j)
  let w := ((initialPairLifted F x y p q).card:ℚ)/P
  let h := ((initialPairBoth F x y).card:ℚ)/P
  let m₀ := ((initialPairNone F x y).card:ℚ)/P
  let X₀ := (((initialPairOneTrace F x y).card:ℚ)+(initialPairOneTrace F y x).card)/P
  let Y₀ := (((initialPairCentered F x y q).card:ℚ)+(initialPairCentered F y x p).card)/P
  have Adm : IsAdmissible G D (2*(r:ℤ)) := by
    change MinRankOn G D (2*(r:ℤ)).toNat
    simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
  have PP : 0<P := (show (0:ℚ)<((2*r-1).choose (r-1):ℚ) by
    exact_mod_cast Nat.choose_pos (show r-1≤2*r-1 by omega)).trans_le
      (forestNormalization_ge_choose hG (by omega) Adm)
  have Norm (S : Finset (Fin n)) (f : ℚ⟦X⟧) :
      m S f=phi (r-2) (2*r-2) (f*forestH G S (2*r-2:ℤ)) := by
    dsimp only [m]
    rw [initial_pair_moment_at (G:=G) _ (M:=2*r-2) (by omega),show ((2*r-2:ℕ):ℤ)=2*r-2 by omega]
  have Norm' (S : Finset (Fin n)) (f : ℚ⟦X⟧) :
      m S f=phi (r-2) (2*r-2) (forestH G S (2*r-2:ℤ)*f) := by rw [Norm,mul_comm f]
  have hc : C≤c := by
    have H := initial_pair_leaf_loss edge hp hq hx (r:=r) (by omega)
    change P-vertexMomentL G D x r 1=m A 1 at H
    have I := div_le_div_of_nonneg_right (vertexMomentL_one_le_star G D x (by omega : 0<r)) PP.le
    have E := congrArg (fun u : ℚ => u/P) H
    rw [sub_div,div_self PP.ne'] at E
    change 1-vertexMomentL G D x r 1/P=c at E
    change C≤m A 1/P
    linarith only [I,E]
  have hb : c≤b := div_le_div_of_nonneg_right order PP.le
  have hC' : 18/100≤pairC Z := hC
  have hB : pairC Z≤pairB Z := hc.trans hb
  have ord : phi (r-2) (2*r-2) (forestH G A (2*r-2:ℤ))≤
      phi (r-2) (2*r-2) (forestH G B (2*r-2:ℤ)) := by
    have aa := Norm A (1:ℚ⟦X⟧)
    have bb := Norm B (1:ℚ⟦X⟧)
    rw [one_mul] at aa bb
    rw [← aa,← bb]
    exact order
  obtain ⟨bj,tau1,tau2⟩ := initial_pair_tau_bound hG edge hp hq hx hy hr hm hn ord
  let t := |m B momentX-m A momentX|/P
  have P2 : b≤j ∧ t≤(253/1000)*(j+b-c)-(612/1000)*l ∧
      t≤(253/1000)*(j+b-c)-(l-l₂) := by
    have U0 := Norm U (1:ℚ⟦X⟧)
    have A0 := Norm A (1:ℚ⟦X⟧)
    have B0 := Norm B (1:ℚ⟦X⟧)
    rw [one_mul] at U0 A0 B0
    change phi (r-2) (2*r-2) (forestH G B (2*r-2:ℤ))≤
        phi (r-2) (2*r-2) (forestH G U (2*r-2:ℤ)) at bj
    rw [← B0,← U0] at bj
    change _ at tau1 tau2
    rw [← Norm' B momentX,← Norm' A momentX,← U0,← A0,← B0,← Norm U X] at tau1 tau2
    rw [← Norm U (X^2)] at tau2
    refine ⟨div_le_div_of_nonneg_right bj PP.le,?_,?_⟩
    · have R := div_le_div_of_nonneg_right tau1 PP.le
      simpa only [sub_div,add_div,mul_div_assoc] using R
    · have R := div_le_div_of_nonneg_right tau2 PP.le
      simpa only [sub_div,add_div,mul_div_assoc] using R
  let M := phi (r-1) (2*r-1) (forestH G H (2*r-1:ℤ))
  have Mval : M/P=1-b-c := by
    have R := initial_pair_moment_identity edge hp hq hx hy (r:=r) (by omega) (1:ℚ⟦X⟧)
    dsimp only at R
    rw [mul_one,one_mul,one_mul,one_mul] at R
    change P=M+phi (r-2) (2*r-2) (forestH G A (2*r-2:ℤ))+
      phi (r-2) (2*r-2) (forestH G B (2*r-2:ℤ)) at R
    have U := Norm A (1:ℚ⟦X⟧)
    have V := Norm B (1:ℚ⟦X⟧)
    rw [one_mul] at U V
    rw [← U,← V] at R
    have E := congrArg (fun t : ℚ => t/P) R
    rw [div_self PP.ne',add_div,add_div] at E
    change (1:ℚ)=M/P+c+b at E
    linarith only [E]
  have P1 : j≤(388/1000)*(1-b-c) ∧ l≤(388/1000)*j ∧ l₂≤(388/1000)*l ∧
      (76/100)*j-(147/1000)*(1-b-c)≤l ∧ (76/100)*l-(147/1000)*j≤l₂ := by
    obtain ⟨R1,R2,R3,R4,R5⟩ := initial_pair_slope_rows hG edge hp hq hx hy hr hm hn
    have U0 := Norm U (1:ℚ⟦X⟧)
    rw [one_mul] at U0
    rw [← U0] at R1 R2 R4 R5
    rw [← Norm U X] at R2 R3 R4 R5
    rw [← Norm U (X^2)] at R3 R5
    have E1 := div_le_div_of_nonneg_right R1 PP.le
    have E2 := div_le_div_of_nonneg_right R2 PP.le
    have E3 := div_le_div_of_nonneg_right R3 PP.le
    have E4 := div_le_div_of_nonneg_right R4 PP.le
    have E5 := div_le_div_of_nonneg_right R5 PP.le
    change _≤(388/1000)*M/P at E1
    change ((76/100)*m U 1-(147/1000)*M)/P≤_ at E4
    rw [mul_div_assoc,Mval] at E1
    rw [sub_div,mul_div_assoc,mul_div_assoc,Mval] at E4
    exact ⟨E1,by simpa only [mul_div_assoc] using E2,by simpa only [mul_div_assoc] using E3,E4,
      by simpa only [sub_div,mul_div_assoc] using E5⟩
  have hJ : pairB Z≤pairJ Z := P2.1
  have hU : pairJ Z≤(388/1000)*(1-pairB Z-pairC Z) := by
    change j≤(388/1000)*(1-b-C)
    linarith only [P1.1,hc]
  have l0 : pairL0 Z≤l := by
    change (76/100)*j-(147/1000)*(1-b-C)≤l
    linarith only [P1.2.2.2.1,hc]
  have tn : t≤pairDelta Z := by
    change t≤(253/1000)*(j+b-C)-(612/1000)*pairL0 Z
    linarith only [P2.2.1,hc,l0]
  have ts : t≤(253/1000)*(pairJ Z+pairB Z-pairC Z)-(l-l₂) := by
    change t≤(253/1000)*(j+b-C)-(l-l₂)
    linarith only [P2.2.2,hc]
  have XXYY := initial_pair_p3_raw hG edge hp hq hx hy xy hr (by have W := Finset.card_le_univ D; rw [Fintype.card_fin] at W; omega) hm hF hI sx sy hdeg
  change _ ∧ _ at XXYY
  obtain ⟨XX,YY⟩ := XXYY
  have XX' : X₀≤max (a+j-2*l+t) (41/100-h+l) := by
    have R := div_le_div_of_nonneg_right XX PP.le
    rw [pair_div_max _ _ PP] at R
    simp only [add_div,sub_div,mul_div_assoc] at R
    rw [← add_div] at R
    have E : P/P=1 := div_self PP.ne'
    change X₀≤max (a+j-2*l+t) ((41/100)*(P/P)-h+l) at R
    rw [E,mul_one] at R
    exact R
  have YY' : Y₀≤max (a-j+t) (h+l₂) := by
    have R := div_le_div_of_nonneg_right YY PP.le
    rw [pair_div_max _ _ PP] at R
    simp only [add_div,sub_div] at R
    rw [← add_div] at R
    exact R
  have XXf : X₀≤max (a+pairJ Z-2*l+(253/1000)*(pairJ Z+pairB Z-pairC Z)-(l-l₂)) (41/100-h+l) :=
    XX'.trans (max_le_max (by
      have R := add_le_add_right ts (a+j-2*l)
      change a+j-2*l+t≤a+j-2*l+(253/1000)*(pairJ Z+pairB Z-pairC Z)-(l-l₂)
      linarith only [R]) le_rfl)
  have YYf : Y₀≤max (a-pairJ Z+pairDelta Z) (h+l₂) :=
    YY'.trans (max_le_max (by exact add_le_add_right tn _) le_rfl)
  have bad : 1-pairC Z<m₀+h+X₀ := by
    have R := div_lt_div_of_pos_right hbad PP
    have E := initial_pair_four_card F x y
    have E' : ((initialPairNone F x y).card:ℚ)+(initialPairBoth F x y).card+
        (((initialPairOneTrace F x y).card:ℚ)+(initialPairOneTrace F y x).card)=F.card := by exact_mod_cast E
    rw [← E',add_div,add_div] at R
    change (maxStar G r:ℚ)/P<m₀+h+X₀ at R
    change 1-C<m₀+h+X₀
    dsimp only [C]
    linarith only [R]
  have a3 : (76/100)*a-(147/1000)≤a₃ := by
    have R := div_le_div_of_nonneg_right (initial_pair_third_lower hG hr Adm) PP.le
    rw [sub_div,mul_div_assoc,mul_div_assoc,div_self PP.ne',mul_one] at R
    exact R
  have cuts := initial_pair_cut_rows hG xy edge hp hq hl hx hy hr hm hn hF hI
  have W : w+Y₀<486/1000 := by
    apply initial_pair_numeric_close Z hC' hB hJ hU ha0 ha1 a3 l0 P1.2.1 P1.2.2.1 P1.2.2.2.2 XXf YYf bad
    rcases cuts with ⟨i,i0,i1,wH,hH,mH⟩|⟨i,i0,i1,hH,mH⟩
    · left
      refine ⟨i,i0,i1,?_,?_,?_⟩
      · have R := div_le_div_of_nonneg_right wH PP.le
        change w≤(m U 1+(m U 1-m U X)*pairGridU false i+pairEps*P)/P at R
        rw [add_div,add_div,mul_comm (m U 1-m U X),mul_div_assoc,sub_div,
          mul_div_assoc,div_self PP.ne',mul_one] at R
        change w≤j+pairGridU false i*(j-l)+pairEps at R
        rwa [mul_comm (pairGridU false i)] at R
      · have R := div_le_div_of_nonneg_right hH PP.le
        change h≤(m U X+(m U X-m U (X^2))*pairGridU false i)/P at R
        rw [add_div,mul_comm (m U X-m U (X^2)),mul_div_assoc,sub_div] at R
        rw [mul_comm (l-l₂)]
        exact R
      · intro ii
        let V := pairGridV false i
        have R := div_le_div_of_nonneg_right (mH ii) PP.le
        change m₀≤(P-momentL G D r (X^2)-m U 1+m U X-(P-2*momentL G D r (X^2)-m U 1+2*m U X+momentL G D r (X^3)-m U (X^2))*V+pairEps*P)/P at R
        rw [add_div,sub_div,add_div,sub_div,sub_div,mul_comm _ V,mul_div_assoc] at R
        simp only [add_div,sub_div,mul_div_assoc,mul_div_cancel_right₀ _ PP.ne',div_self PP.ne',mul_one] at R
        have D := R
        change m₀≤1-a-j+l-V*(1-2*a-j+2*l+a₃-l₂)+pairEps at D
        change m₀≤1-a-j+l-(1-2*a-j+2*l+a₃-l₂)*V+pairEps
        simpa only [mul_comm (1-2*a-j+2*l+a₃-l₂) V] using D
    · right
      refine ⟨i,i0,i1,?_,?_⟩
      · have R := div_le_div_of_nonneg_right hH PP.le
        change h≤(2*m U X-m U (X^2)+(m U 1-2*m U X+m U (X^2))*pairGridU true i)/P at R
        rw [add_div,sub_div,mul_div_assoc,mul_comm (m U 1-2*m U X+m U (X^2)),mul_div_assoc,
          add_div,sub_div,mul_div_assoc] at R
        change h≤2*l-l₂+pairGridU true i*(j-2*l+l₂) at R
        rwa [mul_comm (pairGridU true i)] at R
      · have R := div_le_div_of_nonneg_right mH PP.le
        rw [add_div,mul_comm _ (1-pairGridV true i),mul_div_assoc,add_div,sub_div,sub_div,
          mul_div_assoc,div_self PP.ne',mul_one] at R
        change m₀≤(1-pairGridV true i)*(a-a₃-l+l₂)+pairEps at R
        rwa [mul_comm (1-pairGridV true i)] at R
  have Rank := initial_pair_rank_le_lift_and_centered xy hx hy hF hv
  have R : (familyContractionRank F v:ℚ)≤((initialPairLifted F x y p q).card:ℚ)+
      (((initialPairCentered F x y q).card:ℚ)+(initialPairCentered F y x p).card) := by exact_mod_cast Rank
  have V := div_le_div_of_nonneg_right R PP.le
  rw [add_div] at V
  exact (div_lt_iff₀ PP).mp (V.trans_lt W)

#print axioms initial_pair_rank_cap_oriented

theorem tree_large_counterexample_initial_pair_cap {n r : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.IsTree) (r22 : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hcell : c1ScalarRowReplay (min r 160)=true) (root : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hBad : (maxStar G r:ℚ)<F.card)
    {x y p q : Fin n} (e : G.Adj p q) (hx : LeafAt G x p) (hy : LeafAt G y q)
    (sx : LeafStable F p x) (sy : LeafStable F q y)
    {v : Fin n → ℚ} (hv : ∀ u, u≠x → u≠y → v u=0) :
    (familyContractionRank F v : ℚ)<(486/1000)*c1P G r := by
  obtain ⟨hr,ht,_,_,hq0,hq1,_,_⟩ :=
    tree_large_counterexample_window hG r22 hm hcell root hF hI hBad
  have H : InRange G r := ⟨by omega,fun A hA=>hm A (maximalIn_univ_iff.mpr hA)⟩
  have hn := IsTree_four_mul_le_card hG H
  have n3 : 3≤Fintype.card (Fin n) := by omega
  obtain ⟨_,py,xq,xy⟩ := leaf_pairs_disjoint hG.connected n3 e.ne hx hy
  let D : Finset (Fin n) := Finset.univ
  have E : SupportEdge G D p q x y := ⟨e,⟨by simp [D,hx.1.ne],fun z hz h => (Finset.ne_of_mem_erase hz) (hx.2 z h)⟩,
    ⟨by simp [D,hy.1.ne],fun z hz h => (Finset.ne_of_mem_erase hz) (hy.2 z h)⟩,xq,py.symm⟩
  have E' : SupportEdge G D q p y x := ⟨e.symm,E.isolated₂,E.isolated₁,py.symm,xq⟩
  have hD : F⊆degreeFaces G D r := fun A h => mem_degreeFaces.mpr
    ⟨Finset.subset_univ _,(hF A h).2,(hF A h).1⟩
  have hC : 18/100≤1-c1Q G r := by linarith only [hq1]
  have ha0 : (362/1000:ℚ)≤momentL G D r (X^2)/momentL G D r X := by
    rw [pow_two]
    exact ht.le
  have ha1 : momentL G D r (X^2)/momentL G D r X≤
      1/2-(61234/100000)*(1-(maxStar G r:ℚ)/momentL G D r X) := by
    change templateQ0 (c1T G r)+(53/100)/(r:ℚ)≤c1Q G r at hq0
    rw [pow_two]
    change c1T G r≤1/2-(61234/100000)*(1-c1Q G r)
    have X : (0:ℚ)≤(53/100)/(r:ℚ) := by positivity
    unfold templateQ0 at hq0
    linarith only [hq0,X]
  have deg (u : Fin n) : ((F.filter (u∈ ·)).card:ℚ)≤(41/100)*momentL G D r X :=
    tree_large_counterexample_degree_cap hG r22 hm hcell root hF hI hBad u
  rcases le_total (momentL G (outsideClosed G ((D.erase x).erase y) p) (r-2) 1)
      (momentL G (outsideClosed G ((D.erase x).erase y) q) (r-2) 1) with O|O
  · exact initial_pair_rank_cap_oriented hG.isAcyclic xy E (Finset.mem_univ _) (Finset.mem_univ _)
      (fun z _ => hx.2 z) hx.1 hy.1 hr hm hn hD hI sx sy hBad deg O hC ha0 ha1 hv
  · have O' : momentL G (outsideClosed G ((D.erase y).erase x) q) (r-2) 1≤
      momentL G (outsideClosed G ((D.erase y).erase x) p) (r-2) 1 := by
        rwa [Finset.erase_right_comm (s:=D) (a:=y) (b:=x)]
    exact initial_pair_rank_cap_oriented hG.isAcyclic xy.symm E' (Finset.mem_univ _) (Finset.mem_univ _)
      (fun z _ => hy.2 z) hy.1 hx.1 hr hm hn hD hI sy sx hBad deg O' hC ha0 ha1 (fun z u w => hv z w u)

#print axioms tree_large_counterexample_initial_pair_cap

end HTTrees.Exterior
