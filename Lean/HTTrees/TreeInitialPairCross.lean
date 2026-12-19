module

public import HTTrees.AtomicComplementaryQuota

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

/-- Two complementary partial blocks consume at most the larger of their
two full weights. Zero weights are allowed. -/
theorem initial_pair_partial_blocks {A B U V : ℚ}
    (A0 : 0≤A) (B0 : 0≤B) (U0 : 0≤U) (V0 : 0≤V)
    (hU : U≤A) (hV : V≤B) (h : U*B+A*V≤A*B) :
    U+V≤max A B := by
  rcases le_total A B with ab|ba
  · rw [max_eq_right ab]
    rcases eq_or_lt_of_le A0 with az|ap
    · linarith only [az,hU,hV]
    · apply (mul_le_mul_iff_right₀ ap).mp
      have W := mul_le_mul_of_nonneg_left ab U0
      nlinarith only [W,h]
  · rw [max_eq_left ba]
    rcases eq_or_lt_of_le B0 with bz|bp
    · linarith only [bz,hU,hV]
    · apply (mul_le_mul_iff_right₀ bp).mp
      have W := mul_le_mul_of_nonneg_left ba V0
      nlinarith only [W,h]

/-- Equal-quota two-bit alternative, with the modest correction from the
difference of the two complementary single-success block weights. -/
theorem initial_pair_equal_quota_cross {A B : ℚ⟦X⟧} (hA : CoeffNN A) (hB : CoeffNN B)
    (k : ℕ) {s : ℚ} (hs0 : 0≤s) (hs1 : s≤1) :
    atomicQuotaMass A (k+2) (k+2) s≤quotaWeight A k (k+2) ∨
    atomicQuotaMass B (k+2) (k+2) (1-s)≤quotaWeight B k (k+2) ∨
    atomicQuotaMass A (k+2) (k+2) s+atomicQuotaMass B (k+2) (k+2) (1-s)≤
      quotaWeight A (k+1) (k+2)+quotaWeight B (k+1) (k+2)+
        |quotaWeight A (k+1) (k+1)-quotaWeight B (k+1) (k+1)| := by
  have large {L M : ℚ⟦X⟧} (hL : CoeffNN L) (hM : CoeffNN M)
      {t : ℚ} (tl : 1/2≤t) (th : t≤1) :
      atomicQuotaMass M (k+2) (k+2) (1-t)≤quotaWeight M k (k+2) ∨
      atomicQuotaMass L (k+2) (k+2) t+atomicQuotaMass M (k+2) (k+2) (1-t)≤
        quotaWeight L (k+1) (k+2)+quotaWeight M (k+1) (k+2)+
          |quotaWeight L (k+1) (k+1)-quotaWeight M (k+1) (k+1)| := by
    by_cases tmax : 3/4≤t
    · left
      exact ((atomicQuotaMass_mono hM (k+2) (k+2)) (show 1-t≤1/4 by linarith)).trans_eq
        (atomicQuotaMass_quarter M k (k+1))
    · right
      let u := 4*t-2
      have u0 : 0≤u := by dsimp [u]; linarith
      have u1 : u≤1 := by dsimp [u]; linarith only [lt_of_not_ge tmax]
      have Lf : atomicQuotaMass L (k+2) (k+2) t=
          quotaWeight L (k+1) (k+2)+atomicQuotaMass L (k+1) (k+1) u := by
        rw [show t=(1+u/2)/2 by dsimp [u]; ring]
        rw [atomicQuotaMass_right_rescale L (k+1) (k+1) (by linarith),
          atomicQuotaMass_left_rescale L (k+1) k u1]
      have Mf : atomicQuotaMass M (k+2) (k+2) (1-t)=
          quotaWeight M k (k+2)+atomicQuotaMass M (k+1) (k+1) (1-u) := by
        rw [show 1-t=((1+(1-u))/2)/2 by dsimp [u]; ring]
        rw [atomicQuotaMass_left_rescale M (k+1) (k+1) (by linarith),
          atomicQuotaMass_right_rescale M k (k+1) (by linarith)]
      let a := quotaWeight L (k+1) (k+1)
      let b := quotaWeight M (k+1) (k+1)
      have Lb := atomicQuotaMass_bounds_prefix (p:=k+1) (q:=k+1) (fun i _ => hL i) u
      have Mb := atomicQuotaMass_bounds_prefix (p:=k+1) (q:=k+1) (fun i _ => hM i) (1-u)
      have C := atomicQuotaMass_complement (p:=k+1) (q:=k+1) (p':=k+1) (q':=k+1)
        (fun i _ => hL i) (fun i _ => hM i) ⟨u0,u1⟩ le_rfl le_rfl
      have S := initial_pair_partial_blocks (Lb.1.trans Lb.2) (Mb.1.trans Mb.2) Lb.1 Mb.1 Lb.2 Mb.2 C
      change _≤max a b at S
      have Z : max a b≤b+|a-b| := by
        apply max_le
        · linarith only [le_abs_self (a-b)]
        · linarith only [abs_nonneg (a-b)]
      have K := S.trans Z
      have P := quotaWeight_split M k (k+1)
      rw [Lf,Mf]
      change _≤quotaWeight L (k+1) (k+2)+quotaWeight M (k+1) (k+2)+|a-b|
      change quotaWeight M (k+1) (k+2) = quotaWeight M k (k+2)+b at P
      linarith only [P,K]
  by_cases hh : 1/2≤s
  · rcases large hA hB hh hs1 with H|H
    · exact Or.inr (Or.inl H)
    · exact Or.inr (Or.inr H)
  · rcases large hB hA (t:=1-s) (by linarith) (by linarith) with H|H
    · exact Or.inl (by simpa only [show 1-(1-s)=s by ring] using H)
    · right; right
      rw [show 1-(1-s)=s by ring,add_comm (atomicQuotaMass B _ _ _),
        add_comm (quotaWeight B (k+1) (k+2)),abs_sub_comm] at H
      exact H

#print axioms initial_pair_equal_quota_cross

end HTTrees.Exterior
