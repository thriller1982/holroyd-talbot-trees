module

public import HTTrees.TreeJ2Feasible
public import HTTrees.TreeJ2Quota

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation PowerSeries
open scoped PowerSeries

set_option maxHeartbeats 650000 in
/-- Enlarge the actual cuts to the enclosing dyadic box and retain all
inequalities. The near-cross cut uses the whole deletion capacity. -/
theorem j2_box_of_raw {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    (v : Fin n) {k : ℕ} (hk : 60≤k) (hm : IsAdmissible G Finset.univ (2*k+4:ℤ))
    (l : List (Fin n)) (hl : l.Nodup) (hD : ∀ u∈l,u∈Finset.univ.erase v)
    (hJ : Finset.univ.erase v \ l.toFinset=outsideClosed G Finset.univ v)
    (hB : ∀ E ∈ branchDeletingDomains G (Finset.univ.erase v) l, IsAdmissible G E (2*k+3:ℤ))
    {c₀ s h t : ℚ} (hc₀ : 0≤c₀ ∧ c₀≤1) (hs : 0≤s ∧ s≤1) (hh : 0≤h ∧ h≤1) (ht : 0≤t ∧ t≤1)
    (x : Fin 4→ℚ) {w U I M : ℚ}
    (hI : x 1+x 3=U+I) (hM : M≤x 0+x 1+x 2+x 3+w)
    (hLower : (489/1000:ℚ)≤x 0+x 2+U)
    (hP : 0<momentL G Finset.univ (k+2) X)
    (H : momentL G Finset.univ (k+2) 1≤5*momentL G Finset.univ (k+2) X) :
    let P := momentL G Finset.univ (k+2) X
    let ε : ℚ := 2/1000000
    let c := max c₀ (max h t)
    x 0≤j2QuotaA G v k c₀/P →
    w≤j2QuotaD G v k (1-c₀)/P →
    x 1≤j2QuotaB G v k s/P →
    x 2≤j2QuotaC G v k l s/P →
    x 3≤j2QuotaB G v k (1-s)/P →
    U≤j2QuotaB G v k h/P+ε →
    I≤j2QuotaB G v k (1-h)/P →
    w≤j2QuotaD G v k (1-h)/P+ε →
    x 2+U≤j2QuotaS G v k t/P+ε →
    w≤j2QuotaD G v k (1-t)/P+ε →
    ∀ B : GridBox (Fin 3), (B.asBox 4096).Contains (j2CutVector c s h) →
      J2BoxBounds B (j2BracketMass G Finset.univ v (k+2)) x M := by
  dsimp only
  intro AY DW BU CW BZ BH IH DH ST DT B HB
  let c := max c₀ (max h t)
  let P := momentL G Finset.univ (k+2) X
  let b := j2BracketMass G Finset.univ v (k+2)
  have hc : 0≤c ∧ c≤1 := ⟨hc₀.1.trans (le_max_left _ _),max_le hc₀.2 (max_le hh.2 ht.2)⟩
  have hcH : h≤c := (le_max_left h t).trans (le_max_right _ _)
  have hcT : t≤c := (le_max_right h t).trans (le_max_right _ _)
  have hc0 : c₀≤c := le_max_left _ _
  have Bc : ((B 0).1:ℚ)/4096≤c ∧ c≤((B 0).2:ℚ)/4096 := by
    simpa [GridBox.asBox,j2CutVector,c] using HB 0
  have Bs : ((B 1).1:ℚ)/4096≤s ∧ s≤((B 1).2:ℚ)/4096 := by
    simpa [GridBox.asBox,j2CutVector] using HB 1
  have Bh : ((B 2).1:ℚ)/4096≤h ∧ h≤((B 2).2:ℚ)/4096 := by
    simpa [GridBox.asBox,j2CutVector] using HB 2
  have Bmin : h≤((min (B 0).2 (B 2).2:ℕ):ℚ)/4096 := by
    rcases le_total (B 0).2 (B 2).2 with Q|Q
    · rw [min_eq_left Q]; exact hcH.trans Bc.2
    · rw [min_eq_right Q]; exact Bh.2
  have ⟨mA,mB,mC,mD,mS⟩ := j2_quotas_mono hG v hm l hB
  have cap (i : ℕ) {z : ℚ} (H0 : z≤1) (H1 : z≤(i:ℚ)/4096) :
      z≤((min i 4096:ℕ):ℚ)/4096 := by
    by_cases I : i≤4096
    · simpa only [min_eq_left I] using H1
    · rw [min_eq_right (by omega)]
      simpa using H0
  have compl (i : ℕ) {z : ℚ} (H0 : z≤1) (H1 : (i:ℚ)/4096≤z) :
      1-z≤((4096-i:ℕ):ℚ)/4096 := by
    have I : i≤4096 := by exact_mod_cast (show (i:ℚ)≤4096 by linarith only [H0,H1])
    rw [Nat.cast_sub I]
    linarith only [H1]
  have clamp (i : ℕ) :
      b j2f₀ (min i 4096)=b j2f₀ i ∧ b j2f₁ (min i 4096)=b j2f₁ i ∧
        b j2f₂ (min i 4096)=b j2f₂ i := by
    have H := initialGridPoly_clamp 12 i
    change initialGridPoly 12 (min i 4096)=initialGridPoly 12 i at H
    simp only [b,j2BracketMass_f₀,j2BracketMass_f₁,j2BracketMass_f₂,H,and_true]
  have Q (i : ℕ) (I : i≤4096) := j2_quota_bracket_values G v hk I l hl hD hJ hP.le H
  have Aup {z : ℚ} (i : ℕ) (z1 : z≤1) (zi : z≤(i:ℚ)/4096) :
      j2QuotaA G v k z/P≤b j2f₀ i := by
    have T := div_le_div_of_nonneg_right (mA (cap i z1 zi)) hP.le
    rw [(Q _ (min_le_right i 4096)).1] at T
    change _ ≤ b j2f₀ (min i 4096) at T
    exact T.trans_eq (clamp i).1
  have Bup {z : ℚ} (i : ℕ) (z1 : z≤1) (zi : z≤(i:ℚ)/4096) :
      j2QuotaB G v k z/P≤b j2f₁ i := by
    have T := div_le_div_of_nonneg_right (mB (cap i z1 zi)) hP.le
    rw [(Q _ (min_le_right i 4096)).2.1] at T
    change _ ≤ b j2f₁ (min i 4096) at T
    exact T.trans_eq (clamp i).2.1
  have Cup {z : ℚ} (i : ℕ) (z1 : z≤1) (zi : z≤(i:ℚ)/4096) :
      j2QuotaC G v k l z/P≤b j2f₂ i := by
    have T := div_le_div_of_nonneg_right (mC (cap i z1 zi)) hP.le
    rw [(Q _ (min_le_right i 4096)).2.2.1] at T
    change _ ≤ b j2f₂ (min i 4096) at T
    exact T.trans_eq (clamp i).2.2
  have Su {z : ℚ} (i : ℕ) (z1 : z≤1) (zi : z≤(i:ℚ)/4096) :
      j2QuotaS G v k z/P≤b j2f₁ i+b j2f₂ i := by
    have T := div_le_div_of_nonneg_right (mS (cap i z1 zi)) hP.le
    rw [(Q _ (min_le_right i 4096)).2.2.2.2] at T
    change _≤b j2f₁ (min i 4096)+b j2f₂ (min i 4096) at T
    exact T.trans_eq (congrArg₂ (·+·) (clamp i).2.1 (clamp i).2.2)
  have Wc : w≤j2QuotaD G v k (1-c)/P+2/1000000 := by
    rcases le_total h t with J|J
    · have C : c=max c₀ t := by simp [c,max_eq_right J]
      rcases le_total c₀ t with T|T
      · rw [C,max_eq_right T]; exact DT
      · rw [C,max_eq_left T]; exact DW.trans (le_add_of_nonneg_right (by norm_num))
    · have C : c=max c₀ h := by simp [c,max_eq_left J]
      rcases le_total c₀ h with T|T
      · rw [C,max_eq_right T]; exact DH
      · rw [C,max_eq_left T]; exact DW.trans (le_add_of_nonneg_right (by norm_num))
  have WD := (div_le_div_of_nonneg_right (mD (compl _ hc.2 Bc.1)) hP.le).trans (Q _ (by omega)).2.2.2.1
  have Bhs := Bup (min (B 0).2 (B 2).2) hh.2 Bmin
  have Bhl := Bup (4096-(B 2).1) (by linarith only [hh.1]) (compl _ hh.2 Bh.1)
  have St := Su (B 0).2 ht.2 (hcT.trans Bc.2)
  change j2QuotaD G v k (1-c)/P≤b j2f₃ (4096-(B 0).1) at WD
  refine ⟨by linarith only [hLower,ST,St],AY.trans (Aup _ hc₀.2 (hc0.trans Bc.2)),
    BU.trans (Bup _ hs.2 Bs.2),CW.trans (Cup _ hs.2 Bs.2),
    BZ.trans (Bup _ (by linarith only [hs.1]) (compl _ hs.2 Bs.1)),
    by linarith only [hI,BH,IH,Bhs,Bhl],by linarith only [hLower,BH,Bhs],
    by linarith only [hM,Wc,WD]⟩

#print axioms j2_box_of_raw

end HTTrees.Exterior
