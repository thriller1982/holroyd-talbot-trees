module

public import HTTrees.SpectralScalarData
public import HTTrees.SpectralRationalSqrt

@[expose] public section

namespace HTTrees.SpectralCert

theorem scalar_g11_reverse {r : DualRow} {a b v x l hi g : ℚ}
    (hB : 0<1-a) (hC : 0<b-2+a) (hvl : 0<l-a*g) (hvu : 0<hi-a*g)
    (hx : l ≤ x) (hx' : x ≤ hi) (hJ : rowJ r a b v ≤ (1+17/4)*(1-a))
    (hT : 0<b-2+x+(1/2-a)/(61234/100000)-(53/100)*v)
    (hV : x-a*g<1-a)
    (hL : 0<g11 r l g a b v) (hU : 0<g11 r hi g a b v) :
    let B := 1-a
    let C := b-2+a
    let V := x-a*g
    let T := b-2+x+(1/2-a)/(61234/100000)-(53/100)*v
    ∃ R : ℚ, 0 ≤ R ∧ R^2 ≤ (17/4)*B*C ∧
      rowJ r a b v < B*V/(B-V)*((B+(17/4)*C+2*R)/T-1-(17/4)) := by
  intro B C V T
  let v₀ := -a*g
  let t₀ := b-2+(1/2-a)/(61234/100000)-(53/100)*v
  let J := rowJ r a b v
  let L (y : ℚ) := spectralL B C J (17/4) (v₀+y) (t₀+y)
  let D (y : ℚ) := 2*B*(v₀+y)
  let K := (17/4:ℚ)*B*C
  have Kpos : 0<K := mul_pos (mul_pos (by norm_num) hB) hC
  have DL : 0<D l := mul_pos (mul_pos (by norm_num) hB) (by unfold v₀; linarith)
  have DU : 0<D hi := mul_pos (mul_pos (by norm_num) hB) (by unfold v₀; linarith)
  have E (y : ℚ) : g11 r y g a b v=D y^2*K-L y^2 := by
    unfold g11 D K L spectralL J v₀ t₀ B C
    ring
  obtain ⟨R,R0,R2,hl,hu⟩ := spectral_rational_sqrt_between (L₁ := L l) (L₂ := L hi) Kpos DL DU
    (by rw [E] at hL; linarith only [hL]) (by rw [E] at hU; linarith only [hU])
  refine ⟨R,R0,R2,?_⟩
  have et : t₀+x=T := by unfold t₀ T; ring
  have ev : v₀+x=V := by unfold v₀ V; ring
  have A := spectral_rational_endpoints_imply_reverse B C J (17/4) R v₀ t₀ l hi x
    hx hx' hJ hl hu (et.symm ▸ hT) (ev.symm ▸ hV)
  rwa [et,ev] at A

#print axioms scalar_g11_reverse
end HTTrees.SpectralCert
