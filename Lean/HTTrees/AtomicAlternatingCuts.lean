module

public import HTTrees.QuotaAtomicContinuation
public import HTTrees.ForestMomentSubstitution

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

def alternatingCut : ℕ → ℚ → ℚ
  | 0, s => s
  | d+1, s => (2+alternatingCut d s)/4

theorem alternatingCut_succ_inner (d : ℕ) (s : ℚ) :
    alternatingCut (d+1) s = alternatingCut d ((2+s)/4) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (2+alternatingCut (d+1) s)/4=(2+alternatingCut d ((2+s)/4))/4
    rw [ih]

theorem alternatingCut_bounds (d : ℕ) {s : ℚ} (hs₀ : 0≤s) (hs₁ : s≤1) :
    0≤alternatingCut d s ∧ alternatingCut d s≤1 := by
  induction d with
  | zero => exact ⟨hs₀,hs₁⟩
  | succ d ih =>
    rw [alternatingCut]
    exact ⟨by linarith [ih.1],by linarith [ih.2]⟩

theorem atomicQuotaMass_left_rescale (H : ℚ⟦X⟧) (k b : ℕ) {s : ℚ} (hs : s≤1) :
    atomicQuotaMass H (k+1) (b+1) (s/2) = atomicQuotaMass H k (b+1) s := by
  rw [atomicQuotaMass_rec,ite_eq_left (by linarith : s/2≤1/2),show 2*(s/2)=s by ring]

theorem atomicQuotaMass_right_rescale (H : ℚ⟦X⟧) (k b : ℕ) {s : ℚ} (hs : 0≤s) :
    atomicQuotaMass H (k+1) (b+1) ((1+s)/2) =
      quotaWeight H k (b+1)+atomicQuotaMass H (k+1) b s := by
  rcases eq_or_lt_of_le hs with rfl|hs
  · rw [show (1+(0:ℚ))/2=1/2 by norm_num,atomicQuotaMass_left_rescale H k b le_rfl,
      atomicQuotaMass_one,atomicQuotaMass_zero,add_zero]
  · rw [atomicQuotaMass_rec,ite_eq_right (by linarith : ¬(1+s)/2≤1/2),
      show 2*((1+s)/2)-1=s by ring]

theorem atomicQuotaMass_pair_right_left (H : ℚ⟦X⟧) (k b : ℕ) {s : ℚ} (h0 : 0≤s) (h1 : s≤1) :
    atomicQuotaMass H (k+1) (b+2) ((2+s)/4) =
      quotaWeight H k (b+2)+atomicQuotaMass H k (b+1) s := by
  rw [show (2+s)/4=(1+s/2)/2 by ring,atomicQuotaMass_right_rescale H k (b+1) (by linarith),
    atomicQuotaMass_left_rescale _ _ _ h1]

theorem atomicQuotaMass_pair_left_right (H : ℚ⟦X⟧) (k b : ℕ) {s : ℚ} (h0 : 0≤s) (h1 : s≤1) :
    atomicQuotaMass H (k+2) (b+1) (1-(2+s)/4) =
      quotaWeight H k (b+1)+atomicQuotaMass H (k+1) b (1-s) := by
  rw [show 1-(2+s)/4=((1+(1-s))/2)/2 by ring,
    atomicQuotaMass_left_rescale H (k+1) b (by linarith),
    atomicQuotaMass_right_rescale H k b (by linarith)]

theorem atomicQuotaMass_alternating_sub (H : ℚ⟦X⟧) (p q d : ℕ) {s t : ℚ}
    (hs : 0≤s ∧ s≤1) (ht : 0≤t ∧ t≤1) (hp : d≤p) (hq : d<q) :
    atomicQuotaMass H p q (alternatingCut d s)-atomicQuotaMass H p q (alternatingCut d t) =
      atomicQuotaMass H (p-d) (q-d) s-atomicQuotaMass H (p-d) (q-d) t := by
  induction d generalizing p q with
  | zero => simp [alternatingCut]
  | succ d ih =>
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p≠0 by omega)
    have hq' : q=(q-2)+2 := by omega
    rw [alternatingCut,alternatingCut]
    conv_lhs =>
      rw [hq',atomicQuotaMass_pair_right_left H p (q-2) (alternatingCut_bounds d hs.1 hs.2).1
        (alternatingCut_bounds d hs.1 hs.2).2,
        atomicQuotaMass_pair_right_left H p (q-2) (alternatingCut_bounds d ht.1 ht.2).1
        (alternatingCut_bounds d ht.1 ht.2).2,add_sub_add_left_eq_sub]
    rw [ih p (q-2+1) (by omega) (by omega)]
    congr 2 <;> omega

theorem atomicQuotaMass_alternating_compl_sub (H : ℚ⟦X⟧) (p q d : ℕ) {s t : ℚ}
    (hs : 0≤s ∧ s≤1) (ht : 0≤t ∧ t≤1) (hp : d<p) (hq : d≤q) :
    atomicQuotaMass H p q (1-alternatingCut d s)-atomicQuotaMass H p q (1-alternatingCut d t) =
      atomicQuotaMass H (p-d) (q-d) (1-s)-atomicQuotaMass H (p-d) (q-d) (1-t) := by
  induction d generalizing p q with
  | zero => simp [alternatingCut]
  | succ d ih =>
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q≠0 by omega)
    have hp' : p=(p-2)+2 := by omega
    rw [alternatingCut,alternatingCut]
    conv_lhs =>
      rw [hp',atomicQuotaMass_pair_left_right H (p-2) q (alternatingCut_bounds d hs.1 hs.2).1
        (alternatingCut_bounds d hs.1 hs.2).2,
        atomicQuotaMass_pair_left_right H (p-2) q (alternatingCut_bounds d ht.1 ht.2).1
        (alternatingCut_bounds d ht.1 ht.2).2,add_sub_add_left_eq_sub]
    rw [ih (p-2+1) q (by omega) (by omega)]
    congr 2 <;> omega

theorem atomicQuotaMass_half (H : ℚ⟦X⟧) (p q : ℕ) :
    atomicQuotaMass H (p+1) (q+1) (1/2)=quotaWeight H p (q+1) := by
  rw [atomicQuotaMass_left_rescale H p q le_rfl,atomicQuotaMass_one]

theorem atomicQuotaMass_quarter (H : ℚ⟦X⟧) (p q : ℕ) :
    atomicQuotaMass H (p+2) (q+1) (1/4)=quotaWeight H p (q+1) := by
  rw [show (1/4:ℚ)=(1/2)/2 by norm_num,atomicQuotaMass_left_rescale H (p+1) q (by norm_num),
    atomicQuotaMass_half]

theorem atomicQuotaMass_threeQuarters_loss (H : ℚ⟦X⟧) (p q : ℕ) :
    atomicQuotaMass H (p+1) (q+2) 1-atomicQuotaMass H (p+1) (q+2) (3/4) =
      quotaWeight H (p+1) q := by
  rw [show (3/4:ℚ)=(1+(1/2))/2 by norm_num,atomicQuotaMass_right_rescale H p (q+1) (by norm_num),
    atomicQuotaMass_half,atomicQuotaMass_one]
  have E := quotaWeight_split H p (q+1)
  have E' := quotaWeight_split H p q
  change quotaWeight H (p+1) (q+2) = quotaWeight H p (q+2)+quotaWeight H (p+1) (q+1) at E
  rw [E,E']
  ring

#print axioms atomicQuotaMass_alternating_sub
#print axioms atomicQuotaMass_alternating_compl_sub
#print axioms atomicQuotaMass_threeQuarters_loss

end HTTrees.ForestAnalytic
