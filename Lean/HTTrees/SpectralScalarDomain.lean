module

public import HTTrees.SpectralGraphScalarClosure
public import HTTrees.Section8Rows

@[expose] public section

namespace HTTrees.SpectralCert

open Section8

theorem dualRow_coefficients (i : Fin 4) :
    let d := dualRow i
    0≤d.y ∧ (∀ j∈Finset.range 6, 0≤d.yExtra[j]?.getD 0) ∧ 0≤d.w ∧
    d.I≤3/10 ∧ 0≤d.A ∧ d.A≤13/10 ∧ 0≤d.D ∧ d.D≤11/100 ∧ 0≤d.E ∧ d.E≤8/10 := by
  intro d
  refine ⟨?_,?_,?_⟩
  · fin_cases i <;> decide +kernel
  · intro j hj
    have H := Finset.mem_range.mp hj
    have Q : ∀ j' : Fin 6, 0 ≤ d.yExtra[j'.val]?.getD 0 := by
      intro j'
      fin_cases i <;> fin_cases j' <;> decide +kernel
    exact Q ⟨j,H⟩
  · fin_cases i <;> decide +kernel

theorem dualRow_select {η : ℚ} (hl : 0≤η) (hu : η≤45/100) :
    ∃ i : Fin 4, (dualRow i).etaLo≤η ∧ η≤(dualRow i).etaHi := by
  by_cases h0 : η≤2/100
  · exact ⟨0,hl,h0⟩
  by_cases h1 : η≤6/100
  · exact ⟨1,not_le.mp h0 |>.le,h1⟩
  by_cases h2 : η≤15/100
  · exact ⟨2,not_le.mp h1 |>.le,h2⟩
  exact ⟨3,not_le.mp h2 |>.le,hu⟩

theorem j4_graph_bounds (i : Fin 6) :
    let q := j4[i.val]?.getD (0,0,0,0)
    let l := (q.1:ℚ)/1000
    let hi := (q.2.1:ℚ)/1000
    let g := (q.2.2.1:ℚ)/1000
    43/100≤l ∧ hi≤489/1000 ∧ 0≤g ∧ g≤72/100 := by
  fin_cases i <;> decide +kernel

theorem spectral_domain_lower_b {a b v : ℚ} (ha : 0<a) (ha' : a≤38766/100000)
    (hv : 0≤v) (hv' : v≤1/62) (hb : (1+v)/(a+v)≤b) : (24/10:ℚ)≤b := by
  have P : 0<a+v := by linarith
  apply le_trans _ hb
  apply (le_div_iff₀ P).mpr
  linarith only [ha',hv,hv']

theorem spectral_graph_scalar_inequalities (i : Fin 4) {a b v lo hi g x : ℚ}
    (hal : 362/1000≤a) (hau : a≤38766/100000) (hbl : 24/10≤b) (hbu : b≤46/10)
    (hv : 0≤v) (hv' : v≤1/62)
    (hl : 43/100≤lo) (hx : lo≤x) (hx' : x≤hi) (hh : hi≤489/1000) (hg : 0≤g) (hg' : g≤72/100) :
    0<1-a ∧ 0<b-2+a ∧ 0<lo-a*g ∧ 0<hi-a*g ∧ 0<x-a*g ∧ x-a*g<1-a ∧
      0<b-2+x+(1/2-a)/(61234/100000)-(53/100)*v ∧
      rowJ (dualRow i) a b v ≤ (1+17/4)*(1-a) := by
  have A : 0≤a := by linarith
  have ag : 0≤a*g := mul_nonneg A hg
  have ag' : a*g≤(38766/100000)*(72/100) := mul_le_mul hau hg' hg (by norm_num)
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,
    by linarith only [hal,hau,hbl,hl,hx,hv'],?_⟩
  obtain ⟨_,_,_,II,A0,AA,D0,DD,E0,EE⟩ := dualRow_coefficients i
  have Aa : (dualRow i).A*(a-362/1000)≤(13/10)*(3/100) :=
    mul_le_mul AA (by linarith) (by linarith) (by norm_num)
  have Dd : (dualRow i).D*(1/(362/1000)-b)≤(11/100)*3 :=
    (mul_le_mul_of_nonneg_left (show 1/(362/1000)-b≤(3:ℚ) by linarith) D0).trans
      (mul_le_mul_of_nonneg_right DD (by norm_num))
  have Ee : (dualRow i).E*v≤(8/10)*(1/62) :=
    mul_le_mul EE hv' hv (by norm_num)
  unfold rowJ
  linarith only [II,Aa,Dd,Ee,hau]

#print axioms dualRow_coefficients
#print axioms spectral_graph_scalar_inequalities
end HTTrees.SpectralCert
