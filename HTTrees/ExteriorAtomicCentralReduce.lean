module

public import HTTrees.ExteriorAtomicInterpolationOrder
public import HTTrees.FiniteCutInterpolation
public import HTTrees.ExteriorAtomicTelescope

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

namespace CentralNumerators

variable (N : CentralNumerators) (k : ℕ)

noncomputable def BL (d : ℕ) := N.B k (alternatingCut d 0)
noncomputable def AR (d : ℕ) := N.A k (alternatingCut d 1)

def RightIndexWitness (s : ℚ) (i : CutInterpIndex k) : Prop :=
  (∃ c : ℚ, i.d < k ∧ 0 < c ∧ c ≤ 1 ∧ s=alternatingCut i.d ((3+c)/4) ∧
    i.frac=N.rightParameterB k i.d c) ∨ (i.d=k ∧ s ≤ alternatingCut k 1)

theorem rightIndex_reversed {s t : ℚ} {i j : CutInterpIndex k} (h : s ≤ t)
    (hi : N.RightIndexWitness k s i) (hj : N.RightIndexWitness k t j)
    (hB : CoeffNN (numeratorNormalize (2*k+2) N.link)) : j.precedes i := by
  rcases hi with ⟨c,hik,hc₀,hc₁,he,hef⟩|⟨hik,hi⟩ <;>
    rcases hj with ⟨b,hjk,hb₀,hb₁,hf,hff⟩|⟨hjk,hj⟩
  · rcases lt_trichotomy j.d i.d with hji|hji|hji
    · exact Or.inl hji
    · refine Or.inr ⟨hji,?_⟩
      rw [hef,hff,hji]
      rw [he,hf,hji] at h
      have E := (alternatingCut_strictMono i.d).le_iff_le.mp h
      exact N.rightParameterB_antitone k i.d hB (by linarith)
    · exfalso
      have HS : alternatingCut (i.d+1) 1<s := by
        rw [alternatingCut_succ_inner,he]
        exact alternatingCut_strictMono i.d (by linarith)
      have HT : t ≤ alternatingCut j.d 1 := by rw [hf]; exact (alternatingCut_strictMono j.d).monotone (by linarith)
      exact (not_le_of_gt HS) ((h.trans HT).trans (alternating_right_strictAnti.antitone (by omega)))
  · exfalso
    have HS : alternatingCut (i.d+1) 1<s := by
      rw [alternatingCut_succ_inner,he]
      exact alternatingCut_strictMono i.d (by linarith)
    exact (not_le_of_gt HS) ((h.trans hj).trans (alternating_right_strictAnti.antitone (by omega)))
  · exact Or.inl (by omega)
  · exact Or.inr ⟨hjk.trans hik.symm,by rw [j.terminal_frac hjk,i.terminal_frac hik]⟩

theorem upper_comparisons {s : ℚ} (hs₀ : (2/3:ℚ) ≤ s) (hs₁ : s ≤ 1)
    (hB : CoeffNN (numeratorNormalize (2*k+2) N.link))
    (hC : CoeffNN (numeratorNormalize (2*k+2) N.branches)) :
    (∃ i : CutInterpIndex k, N.RightIndexWitness k s i ∧
      N.A k s+N.D k (1-s) ≤ i.eval (N.U k) ∧ N.B k s+N.B k (1-s) ≤ i.eval (N.G k)) ∧
    (∃ i : CutInterpIndex k, N.A k s+N.D k (1-s) ≤ i.eval (N.U k) ∧ N.A k s ≤ i.eval (N.AR k)) := by
  rcases alternating_right_interval_cover k hs₀ hs₁ with ⟨d,hd,c,hc₀,hc₁,he⟩|⟨c,hc₀,hc₁,he⟩
  · obtain ⟨⟨h₀,h₁,hU,hG⟩,h₀',h₁',hU',hA'⟩ := N.T12_on_interval k hd ⟨hc₀.le,hc₁⟩ hB hC
    let i : CutInterpIndex k := ⟨d,N.rightParameterB k d c,hd.le,h₀,h₁,by omega⟩
    let j : CutInterpIndex k := ⟨d,N.rightParameterA k d c,hd.le,h₀',h₁',by omega⟩
    rw [he]
    exact ⟨⟨i,Or.inl ⟨c,hd,hc₀,hc₁,rfl,rfl⟩,hU,hG⟩,⟨j,hU',hA'.le⟩⟩
  · have H : alternatingCut k c ≤ alternatingCut k 1 := (alternatingCut_strictMono k).monotone hc₁
    rw [he]
    have HU := N.terminal_U_le k ⟨hc₀,hc₁⟩ (hB 0)
    have HG := N.terminal_G_le k ⟨by linarith,hc₁⟩ hB
    have HA : N.A k (alternatingCut k c) ≤ N.AR k k := by
      unfold AR A numeratorAtomicMass
      rw [show k+(k+2)=2*k+2 by omega]
      exact atomicQuotaMass_mono hB k (k+2) ((alternatingCut_strictMono k).monotone hc₁)
    refine ⟨⟨CutInterpIndex.last,Or.inr ⟨rfl,H⟩,?_,?_⟩,⟨CutInterpIndex.last,?_,?_⟩⟩
    · rw [CutInterpIndex.eval_last]; exact HU
    · rw [CutInterpIndex.eval_last]; exact HG
    · rw [CutInterpIndex.eval_last]; exact HU
    · rw [CutInterpIndex.eval_last]; exact HA

theorem lower_comparisons (hk : 0 < k) {s : ℚ} (hs₀ : 0 ≤ s) (hs₁ : s < 2/3)
    (hB : CoeffNN (numeratorNormalize (2*k+2) N.link))
    (hC : CoeffNN (numeratorNormalize (2*k+2) N.branches)) :
    ∃ i : CutInterpIndex k, N.C k s ≤ i.eval (N.V k) ∧ N.B k s+N.B k (1-s) ≤ i.eval (N.G k) ∧
      (i.d < k → N.B k s ≤ i.eval (N.BL k)) ∧
      (i.d=0 → ∃ c : ℚ, 0 ≤ c ∧ c < 1 ∧ s=c/2 ∧
        atomicQuotaMass (numeratorNormalize (2*k+2) N.link) k (k+1) c ≤
          i.frac*quotaWeight (numeratorNormalize (2*k+2) N.link) k (k+1)) := by
  rcases alternating_left_interval_cover k hs₀ hs₁ with ⟨d,hd,c,hc₀,hc₁,he⟩|⟨c,hc₀,hc₁,he⟩
  · obtain ⟨f,f₀,f₁,hV,hB',hG,hfrac⟩ := N.T11_on_interval k hd ⟨hc₀,hc₁.le⟩ hB hC
    let i : CutInterpIndex k := ⟨d,f,hd.le,f₀,f₁,by omega⟩
    rw [he]
    refine ⟨i,hV,hG,fun _ => hB',?_⟩
    intro hi
    have hd0 : d=0 := hi
    subst d
    exact ⟨c,hc₀,hc₁,rfl,by simpa using hfrac⟩
  · rw [he]
    refine ⟨CutInterpIndex.last,?_,?_,?_,?_⟩
    · rw [CutInterpIndex.eval_last, N.terminal_V_eq k hc₀ (by linarith)]
    · rw [CutInterpIndex.eval_last]
      exact N.terminal_G_le k ⟨hc₀,by linarith⟩ hB
    · intro H
      change k < k at H
      omega
    · intro H
      change k=0 at H
      omega

theorem central_interp_merge {s beta u M e : ℚ} {i j : CutInterpIndex k}
    (hB : CoeffNN (numeratorNormalize (2*k+2) N.link))
    (hC : CoeffNN (numeratorNormalize (2*k+2) N.branches))
    (hM : M ≤ N.A k beta+N.D k (1-beta)+N.C k s+
      min (N.B k s+N.B k (1-s)) (N.B k u+N.B k (1-u))+2*e)
    (hV : N.C k s ≤ i.eval (N.V k))
    (hGs : N.B k s+N.B k (1-s) ≤ i.eval (N.G k))
    (hGu : N.B k u+N.B k (1-u) ≤ j.eval (N.G k)) :
    ∃ m : CutInterpIndex k, i.precedes m ∧ j.precedes m ∧ (m=i ∨ m=j) ∧
      (N.A k beta+N.D k (1-beta) ≤ m.eval (N.U k) →
        M ≤ m.eval (fun d => N.U k d+N.V k d+N.G k d)+2*e) := by
  rcases i.precedes_total j with h|h
  · have H := hV.trans (CutInterpIndex.eval_mono (N.V k) (fun d hd => N.V_step_nonneg k (d:=d) hd hC) h)
    have H' := (min_le_right (N.B k s+N.B k (1-s)) _).trans hGu
    refine ⟨j,h,j.precedes_refl,Or.inr rfl,fun HU => ?_⟩
    rw [CutInterpIndex.eval_add,CutInterpIndex.eval_add]
    linarith only [hM,H,H',HU]
  · have H := (min_le_left _ (N.B k u+N.B k (1-u))).trans hGs
    refine ⟨i,i.precedes_refl,h,Or.inl rfl,fun HU => ?_⟩
    rw [CutInterpIndex.eval_add,CutInterpIndex.eval_add]
    linarith only [hM,hV,H,HU]

set_option maxHeartbeats 850000 in
theorem central_reduction (hk : 0 < k) {s beta u M e pmin : ℚ}
    (hs : 1/3 < s ∧ s < 2/3) (hu : 0 ≤ u ∧ u ≤ beta) (hb : 2/3 ≤ beta ∧ beta ≤ 1)
    (hB : CoeffNN (numeratorNormalize (2*k+2) N.link))
    (hC : CoeffNN (numeratorNormalize (2*k+2) N.branches))
    (hW : 0 < quotaWeight (numeratorNormalize (2*k+2) N.link) k (k+1))
    (hpmin : ∀ c : ℚ, 2/3 < c → c ≤ 1 →
      pmin*quotaWeight (numeratorNormalize (2*k+2) N.link) k (k+1) ≤
        atomicQuotaMass (numeratorNormalize (2*k+2) N.link) k (k+1) c)
    (hM : M ≤ N.A k beta+N.D k (1-beta)+N.C k s+
      min (N.B k s+N.B k (1-s)) (N.B k u+N.B k (1-u))+2*e)
    (hAB : u < 2/3 → N.A k (2/3)+N.B k (2/3) < N.A k beta+N.B k u) :
    ∃ m : CutInterpIndex k, (m.d=0 → pmin ≤ m.frac) ∧
      M ≤ m.eval (fun d => N.U k d+N.V k d+N.G k d)+2*e := by
  obtain ⟨i,hVi,hGi,_,hi0⟩ := N.lower_comparisons k hk (by linarith [hs.1]) hs.2 hB hC
  have P (m : CutInterpIndex k) (hm : i.precedes m) (hm0 : m.d=0) : pmin ≤ m.frac := by
    have H : i.d=0 := by
      rcases hm with H|⟨H,_⟩ <;> omega
    obtain ⟨c,hc₀,hc₁,he,Hc⟩ := hi0 H
    have E := hpmin c (by linarith [hs.1]) hc₁.le
    have Ei := le_of_mul_le_mul_right (E.trans Hc) hW
    exact Ei.trans (by
      rcases hm with H'|⟨_,H'⟩
      · omega
      · exact H')
  obtain ⟨⟨j,hj,hUj,hGj⟩,a,hUa,hAa⟩ := N.upper_comparisons k hb.1 hb.2 hB hC
  by_cases hu' : 2/3 ≤ u
  · obtain ⟨⟨t,ht,_,hGt⟩,_⟩ := N.upper_comparisons k hu' (hu.2.trans hb.2) hB hC
    have hjt := N.rightIndex_reversed k hu.2 ht hj hB
    have HG := hGt.trans (CutInterpIndex.eval_antitone (N.G k) (fun d hd => N.G_step_nonpos k (d:=d) hd hB) hjt)
    obtain ⟨m,hm₁,hm₂,_,hm⟩ := N.central_interp_merge k hB hC hM hVi hGi HG
    exact ⟨m,P m hm₁,hm (hUj.trans (CutInterpIndex.eval_mono (N.U k) (fun d hd => N.U_step_nonneg k (d:=d) hd hC) hm₂))⟩
  · have hu'' := lt_of_not_ge hu'
    obtain ⟨t,_,hGt,hBt,_⟩ := N.lower_comparisons k hk hu.1 hu'' hB hC
    obtain ⟨m,hm₁,hm₂,_,hm⟩ := N.central_interp_merge k hB hC hM hVi hGi hGt
    have HAM : a.precedes m := by
      by_contra H
      have HMA := (m.precedes_total a).resolve_right H
      have ht' : t.d < k := by
        rcases lt_or_eq_of_le t.depth_le with ht|ht
        · exact ht
        · apply False.elim
          have HA : a.precedes t := by
            rcases lt_or_eq_of_le a.depth_le with ha|ha
            · exact Or.inl (by omega)
            · exact Or.inr ⟨ha.trans ht.symm,by rw [a.terminal_frac ha,t.terminal_frac ht]⟩
          exact H (CutInterpIndex.precedes_trans HA hm₂)
      have hBL (d : ℕ) (hd : d<k) : N.BL k d ≤ N.BL k (d+1) := by
        unfold BL B numeratorAtomicMass
        rw [show k+1+(k+1)=2*k+2 by omega]
        exact atomicQuotaMass_mono hB (k+1) (k+1) (alternating_left_strictMono (Nat.lt_succ_self _)).le
      have HB := (hBt ht').trans (CutInterpIndex.eval_mono (N.BL k) hBL (CutInterpIndex.precedes_trans hm₂ HMA))
      have HH := CutInterpIndex.eval_mono (N.AB k) (fun d hd => N.AB_step_nonneg k (d:=d) hd hB) a.precedes_last
      have HA : a.eval (N.AB k)=a.eval (N.AR k)+a.eval (N.BL k) :=
        CutInterpIndex.eval_add a (N.AR k) (N.BL k)
      rw [CutInterpIndex.eval_last,HA] at HH
      change _ ≤ N.A k (alternatingCut k 1)+N.B k (alternatingCut k 0) at HH
      rw [N.terminal_AB k] at HH
      linarith only [HH,hAa,HB,hAB hu'']
    exact ⟨m,P m hm₁,hm (hUa.trans (CutInterpIndex.eval_mono (N.U k) (fun d hd => N.U_step_nonneg k (d:=d) hd hC) HAM))⟩

end CentralNumerators

#print axioms CentralNumerators.rightIndex_reversed
#print axioms CentralNumerators.upper_comparisons
#print axioms CentralNumerators.lower_comparisons
#print axioms CentralNumerators.central_reduction

end HTTrees.Exterior
