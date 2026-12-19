module

public import HTTrees.TreeInitialPairFirstBounds
public import HTTrees.TreeInitialPairAffine
public import HTTrees.TreeInitialPairMomentIdentities

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

variable {V : Type*} [LinearOrder V]

theorem initial_pair_slope_rows {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {p q x y : V}
    (h : SupportEdge G D p q x y) (hp : p∈D) (hq : q∈D) (hx : G.Adj x p) (hy : G.Adj y q)
    {r : ℕ} (hr : 62≤r) (hm : MinRankOn G D (2*r)) (hn : 4*r≤D.card) :
    let E := (D.erase x).erase y
    let U := (E.erase p).erase q
    let RU := forestH G U (2*r-2:ℤ)
    let Rhat := forestH G (insert x U) (2*r-1:ℤ)
    let j := phi (r-2) (2*r-2) RU
    let l := phi (r-2) (2*r-2) (X*RU)
    let l₂ := phi (r-2) (2*r-2) (X^2*RU)
    let M := phi (r-1) (2*r-1) Rhat
    j≤(388/1000)*M ∧ l≤(388/1000)*j ∧ l₂≤(388/1000)*l ∧
      (76/100)*j-(147/1000)*M≤l ∧ (76/100)*l-(147/1000)*j≤l₂ := by
  let E := (D.erase x).erase y
  let U := (E.erase p).erase q
  let RU := forestH G U (2*r-2:ℤ)
  let Rhat := forestH G (insert x U) (2*r-1:ℤ)
  have ⟨_,_,_,rankU,rankH⟩ := initial_pair_domains h hp hq hx hy hm (by omega)
  have ⟨_,cardU,cardH⟩ := initial_pair_domain_card h hp hq hx hy
  have AdU : IsAdmissible G U (2*r-2:ℤ) := by
    change MinRankOn G U (2*r-2:ℤ).toNat
    simpa only [show (2*r-2:ℤ).toNat=2*r-2 by omega] using rankU
  have AdH : IsAdmissible G (insert x U) (2*r-1:ℤ) := by
    change MinRankOn G (insert x U) (2*r-1:ℤ).toNat
    simpa only [show (2*r-1:ℤ).toNat=2*r-1 by omega] using rankH
  let j := phi (r-2) (2*r-2) RU
  let l := phi (r-2) (2*r-2) (X*RU)
  let l₂ := phi (r-2) (2*r-2) (X^2*RU)
  let M := phi (r-1) (2*r-1) Rhat
  have I (f : ℚ⟦X⟧) : phi (r-1) (2*r-1) (X*f*Rhat)=phi (r-2) (2*r-2) (f*RU) :=
    initial_pair_isolate_moment h hp hq hx hy (r:=r) (by omega) f
  have I1 := I (1:ℚ⟦X⟧)
  rw [mul_one,one_mul] at I1
  have IX := I (X:ℚ⟦X⟧)
  rw [← pow_two X] at IX
  have I2 : phi (r-1) (2*r-1) (X*Rhat)=j := I1
  have I3 : phi (r-1) (2*r-1) (X^2*Rhat)=l := IX
  have K0 : 4*(r-1)≤(insert x U).card := by change (insert x U).card=D.card-3 at cardH; omega
  have K1 : 4*(r-2)≤U.card := by change U.card=D.card-4 at cardU; omega
  have K2 : 4*(r-3)+1≤U.card := by change U.card=D.card-4 at cardU; omega
  have T {k : ℕ} {S : Finset V} (hs : 4*k≤S.card) :
      2*(k:ℚ)≤(S.card:ℚ)-(2*(k:ℤ)) := by
    push_cast
    have Hs : (4:ℚ)*(k:ℚ)≤S.card := by exact_mod_cast hs
    linarith
  -- The shifted exponent for hat-U is one larger than a balanced slice;
  -- Rhat itself has the required differential parameter at this depth.
  have Hmid : phi (r-1) (2*r-1) (X*Rhat)≤(388/1000)*M := by
    -- Change to the actual balanced normalization of the enlarged domain.
    have Ad : IsAdmissible G (insert x U) (2*((r-1:ℕ):ℤ)) := by
      have Em : 2*((r-1:ℕ):ℤ)=(2*r-1:ℤ)-1 := by omega
      rw [Em]
      exact AdH.lower
    have L := initial_pair_first_at_depth (k:=r-1) hG (by omega) Ad (by push_cast; exact T K0)
    have E₀ : forestH G (insert x U) (2*r-1:ℤ)=(1-X)*forestH G (insert x U) (2*((r-1:ℕ):ℤ)) := by
      rw [forestH_above,show (2*r-1:ℤ)-1=2*((r-1:ℕ):ℤ) by omega]
    change phi (r-1) (2*r-1) (X*Rhat)≤(388/1000)*phi (r-1) (2*r-1) Rhat
    change Rhat=_ at E₀
    rw [E₀,mul_left_comm X (1-X),← show 2*(r-1)+1=2*r-1 by omega,
      phi_pascal (by omega),phi_pascal (by omega)]
    exact L
  have Umid : l≤(388/1000)*j := by
    have Ad : IsAdmissible G U (2*((r-2:ℕ):ℤ)) := by
      rw [show 2*((r-2:ℕ):ℤ)=(2*r-2:ℤ)-2 by omega]
      convert AdU.lower.lower using 1 <;> omega
    have L := initial_pair_first_at_depth (k:=r-2) hG (by omega) Ad (by push_cast; exact T K1)
    have E₀ : RU=(1-X)^2*forestH G U (2*((r-2:ℕ):ℤ)) := by
      dsimp only [RU]
      rw [forestH_above,forestH_above,← mul_assoc,← pow_two,show (2*r-2:ℤ)-1-1=2*((r-2:ℕ):ℤ) by omega]
    change phi (r-2) (2*r-2) (X*RU)≤(388/1000)*phi (r-2) (2*r-2) RU
    rw [E₀,mul_left_comm X ((1-X)^2),← show 2*(r-2)+2=2*r-2 by omega,
      phi_qpow_cancel (r-2) (2*(r-2)) 2 (by omega),phi_qpow_cancel (r-2) (2*(r-2)) 2 (by omega)]
    exact L
  have U₂mid : l₂≤(388/1000)*l := by
    let k := r-3
    have Ad : IsAdmissible G U (2*((k:ℕ):ℤ)+1) := by
      rw [show 2*((k:ℕ):ℤ)+1=(2*r-2:ℤ)-1-1-1 by dsimp [k]; omega]
      exact AdU.lower.lower.lower
    have Kt : (2*(k:ℚ))≤(U.card:ℚ)-(2*((k:ℕ):ℤ)+1:ℤ) := by
      have Z : (4:ℚ)*(k:ℚ)+1≤U.card := by exact_mod_cast K2
      push_cast
      linarith
    have L := initial_pair_first_at_depth (k:=k) hG (by dsimp [k]; omega) Ad Kt
    let H := forestH G U (2*((k:ℕ):ℤ)+1)
    have E₀ : RU=(1-X)^3*H := by
      dsimp only [RU,H]
      rw [forestH_above,forestH_above,forestH_above,← mul_assoc,← mul_assoc,← pow_two,← pow_succ,
        show (2*r-2:ℤ)-1-1-1=2*((k:ℕ):ℤ)+1 by dsimp [k]; omega]
    have Z (f : ℚ⟦X⟧) : phi (r-2) (2*r-2) (X*f*RU)=phi k (2*k) (f*H) := by
      rw [E₀,show X*f*((1-X)^3*H)=X*((1-X)^3*(f*H)) by ring]
      have T := phi_X_mul k (2*k+3) ((1-X)^3*(f*H))
      rw [show k+1=r-2 by dsimp [k]; omega,show 2*k+3+1=2*r-2 by dsimp [k]; omega,
        phi_qpow_cancel k (2*k) 3 (by omega)] at T
      exact T
    have Z1 := Z (1:ℚ⟦X⟧)
    have Z2 := Z (X:ℚ⟦X⟧)
    rw [mul_one,one_mul] at Z1
    rw [← pow_two X] at Z2
    change phi k (2*k) (X*H)≤(388/1000)*phi k (2*k) H at L
    rw [← Z1,← Z2] at L
    exact L
  have Jnn : CoeffNN RU := coeffNN_forestH hG AdU
  have Hnn : CoeffNN Rhat := coeffNN_forestH hG AdH
  have Vl := initial_pair_two_affine_mixture (K:=r-1) (B:=r) (by omega) Hnn
  rw [show r-1+r=2*r-1 by omega,I2,I3] at Vl
  have V₂ := initial_pair_two_affine_mixture (K:=r-2) (B:=r) (by omega) Jnn
  rw [show r-2+r=2*r-2 by omega] at V₂
  rw [I2] at Hmid
  exact ⟨Hmid,Umid,U₂mid,Vl,V₂⟩

#print axioms initial_pair_slope_rows

theorem initial_pair_tau_bound {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {p q x y : V}
    (h : SupportEdge G D p q x y) (hp : p∈D) (hq : q∈D) (hx : G.Adj x p) (hy : G.Adj y q)
    {r : ℕ} (hr : 62≤r) (hm : MinRankOn G D (2*r)) (hn : 4*r≤D.card) :
    let E := (D.erase x).erase y
    let U := (E.erase p).erase q
    let H := forestH G U (2*r-2:ℤ)
    let A := forestH G (outsideClosed G E p) (2*r-2:ℤ)
    let B := forestH G (outsideClosed G E q) (2*r-2:ℤ)
    let f := phi (r-2) (2*r-2)
    let j := f H
    let l := f (X*H)
    let b := f B
    let c := f A
    c≤b →
      b≤j ∧ |f (B*momentX)-f (A*momentX)|≤(253/1000)*(j+b-c)-(612/1000)*l ∧
       |f (B*momentX)-f (A*momentX)|≤(253/1000)*(j+b-c)-(l-f (X^2*H)) := by
  let E := (D.erase x).erase y
  let U := (E.erase p).erase q
  let H := forestH G U (2*r-2:ℤ)
  let A := forestH G (outsideClosed G E p) (2*r-2:ℤ)
  let B := forestH G (outsideClosed G E q) (2*r-2:ℤ)
  let f := phi (r-2) (2*r-2)
  change f A≤f B → f B≤f H ∧ _ ∧ _
  intro bc
  have ⟨_,ra,rb,ru,_⟩ := initial_pair_domains h hp hq hx hy hm (by omega)
  have Ad {S : Finset V} (hS : MinRankOn G S (2*r-2)) : IsAdmissible G S (2*r-2:ℤ) := by
    change MinRankOn G S (2*r-2:ℤ).toNat
    simpa only [show (2*r-2:ℤ).toNat=2*r-2 by omega] using hS
  have aU : outsideClosed G E p⊆U := by
    intro w hw
    obtain ⟨we,wp,wap⟩ := mem_outsideClosed.mp hw
    exact Finset.mem_erase.mpr ⟨fun he => wap (he ▸ h.adj),Finset.mem_erase.mpr ⟨wp,we⟩⟩
  have bU : outsideClosed G E q⊆U := by
    intro w hw
    obtain ⟨we,wq,waq⟩ := mem_outsideClosed.mp hw
    exact Finset.mem_erase.mpr ⟨wq,Finset.mem_erase.mpr ⟨fun he => waq (he ▸ h.adj.symm),we⟩⟩
  have ah : CoeffNN (H-A) := forestCoefficientComparison_of_acyclic hG _ _ _ aU (Ad ra) (Ad ru)
  have bh : CoeffNN (H-B) := forestCoefficientComparison_of_acyclic hG _ _ _ bU (Ad rb) (Ad ru)
  have bh' := phi_nonneg (r-2) (2*r-2) bh
  rw [phi_sub] at bh'
  refine ⟨sub_nonneg.mp bh',?_⟩
  have I := initial_pair_tau_diff (K:=r-2) (B:=r) (by omega) (by omega)
    (coeffNN_forestH hG (Ad ra)) (coeffNN_forestH hG (Ad rb)) ah bh
    (by change f A≤f B at bc; rwa [show r-2+r=2*r-2 by omega])
  rw [show r-2+r=2*r-2 by omega] at I
  have ⟨_,_,T,_,_⟩ := initial_pair_slope_rows hG h hp hq hx hy hr hm hn
  change f (X^2*H)≤(388/1000)*f (X*H) at T
  have Z : f (H*momentX)=f (X*H)-f (X^2*H) := by
    change phi (r-2) (2*r-2) (H*momentX)=_
    rw [show H*momentX=X*H-X^2*H by rw [momentX]; ring,phi_sub]
  change |f (B*momentX)-f (A*momentX)|≤(253/1000)*(f H+f B-f A)-f (H*momentX) at I
  rw [Z] at I
  exact ⟨I.trans (by change _≤(253/1000)*(f H+f B-f A)-(612/1000)*f (X*H); linarith only [T]),I⟩

#print axioms initial_pair_tau_bound

end HTTrees.Exterior
