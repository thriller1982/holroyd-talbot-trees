module

public import HTTrees.ContinuedHeadCuts
public import HTTrees.RefinedNearCutBalance

@[expose] public section

namespace HTTrees

open Finset ForestAnalytic

def continuedGrid (n t : ℕ) : ℚ := (t : ℚ)/2^(n+1)

theorem continuedGrid_mono (n : ℕ) : Monotone (continuedGrid n) :=
  fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

@[simp] theorem continuedGrid_zero (n : ℕ) : continuedGrid n 0=0 := by
  simp [continuedGrid]

@[simp] theorem continuedGrid_end (n : ℕ) : continuedGrid n (2^(n+1))=1 := by
  simp [continuedGrid]

theorem continuedGrid_reflect {n t : ℕ} (ht : t≤2^(n+1)) :
    1-continuedGrid n t=continuedGrid n (2^(n+1)-t) := by
  unfold continuedGrid
  rw [Nat.cast_sub ht]
  push_cast
  field_simp

theorem continuedHead_eq_grid {n : ℕ} {A : Finset (Fin n)} (hA : A.card<n) :
    ∃ j : ℕ,continuedHead A=continuedGrid n (2*j) := by
  obtain ⟨l,hl,hf,ht⟩ := exists_last_failure_of_card_lt hA
  rw [continuedHead_on_grid hl hf ht]
  refine ⟨(faceCode (toNatFace A) l+1)*2^(n-l),?_⟩
  simp only [continuedGrid,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Nat.cast_pow,pow_succ]
  ring

theorem continuedGrid_entering_endpoint {n k t : ℕ} (h : k<n) {A : Finset (Fin n)}
    (hA : A∈continuedHeadLayer k (continuedGrid n (t+1)) \ continuedHeadLayer k (continuedGrid n t)) :
    continuedHead A=continuedGrid n (t+1) ∧ ∃ q : ℕ, t+1=2*q := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hA
  obtain ⟨hr,hs⟩ := mem_continuedHeadLayer.mp ha
  have hp : continuedGrid n t<continuedHead A := by
    exact lt_of_not_ge (fun H => hb (mem_continuedHeadLayer.mpr ⟨hr,H⟩))
  obtain ⟨j,hj⟩ := continuedHead_eq_grid (hr.symm ▸ h)
  rw [hj] at hs hp
  unfold continuedGrid at hs hp
  have ht : (t : ℚ)<((2*j : ℕ) : ℚ) := (div_lt_div_iff_of_pos_right (by positivity)).mp hp
  have ht' : ((2*j : ℕ) : ℚ)<=(t+1 : ℕ) := (div_le_div_iff_of_pos_right (by positivity)).mp hs
  have H : t<2*j := by exact_mod_cast ht
  have H' : 2*j≤t+1 := by exact_mod_cast ht'
  have E : t+1=2*j := by omega
  exact ⟨by rw [hj,E],j,E⟩

theorem continuedGrid_entering_card_le_one {n k t : ℕ} (h : k<n) :
    #((continuedHeadLayer (n:=n) k (continuedGrid n (t+1))) \
      continuedHeadLayer k (continuedGrid n t))≤1 := by
  apply Finset.card_le_one.mpr
  intro A hA B hB
  have E := (continuedGrid_entering_endpoint h hA).1.trans (continuedGrid_entering_endpoint h hB).1.symm
  have ka := (mem_continuedHeadLayer.mp (mem_sdiff.mp hA).1).1
  have kb := (mem_continuedHeadLayer.mp (mem_sdiff.mp hB).1).1
  rcases lexEarlier_trichotomy (A:=A) (B:=B) with H|H|H
  · exact False.elim ((continuedHead_strictMono_on_rank (ka.symm ▸ h) (ka.trans kb.symm) H).ne E)
  · exact H
  · exact False.elim ((continuedHead_strictMono_on_rank (kb.symm ▸ h) (kb.trans ka.symm) H).ne E.symm)

/-- In an adjacent pair of half-grid positions there is at most one
change of either of the two opposed continued layers. -/
theorem continuedGrid_opposed_card_change {n k j t : ℕ} (hk : k<n) (hj : j<n)
    (ht : t<2^(n+1)) :
    let LX (u : ℕ) := continuedHeadLayer (n:=n) k (continuedGrid n u)
    let LW (u : ℕ) := continuedHeadLayer (n:=n) j (1-continuedGrid n u)
    ((LX (t+1)).card : ℤ)-(LW (t+1)).card ≤ ((LX t).card : ℤ)-(LW t).card+1 := by
  let LX (u : ℕ) := continuedHeadLayer (n:=n) k (continuedGrid n u)
  let LW (u : ℕ) := continuedHeadLayer (n:=n) j (1-continuedGrid n u)
  let X := LX (t+1) \ LX t
  let W := LW t \ LW (t+1)
  have CX : X.card≤1 := continuedGrid_entering_card_le_one hk
  let u := 2^(n+1)-(t+1)
  have EU : u+1=2^(n+1)-t := by dsimp [u]; omega
  have EW : W=continuedHeadLayer j (continuedGrid n (u+1)) \ continuedHeadLayer j (continuedGrid n u) := by
    dsimp only [W,LW]
    rw [continuedGrid_reflect ht.le,continuedGrid_reflect (Nat.succ_le_of_lt ht),← EU]
  have CW : W.card≤1 := by rw [EW]; exact continuedGrid_entering_card_le_one hj
  have D : X.card+W.card≤1 := by
    by_cases hX : X.Nonempty
    · obtain ⟨A,hA⟩ := hX
      obtain ⟨q,hq⟩ := (continuedGrid_entering_endpoint hk hA).2
      have hW : W=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro B hB
        rw [EW] at hB
        obtain ⟨r,hr⟩ := (continuedGrid_entering_endpoint hj hB).2
        rw [EU,pow_succ] at hr
        omega
      simpa only [hW,card_empty,Nat.add_zero] using CX
    · have h' := Finset.not_nonempty_iff_eq_empty.mp hX
      simpa only [h',card_empty,Nat.zero_add] using CW
  have Mx : LX t⊆LX (t+1) := continuedHeadLayer_mono (continuedGrid_mono n (Nat.le_succ _))
  have Mw : LW (t+1)⊆LW t := continuedHeadLayer_mono
    (sub_le_sub_left (continuedGrid_mono n (Nat.le_succ _)) 1)
  change #(LX (t+1) \ LX t)+#(LW t \ LW (t+1))≤1 at D
  rw [card_sdiff_of_subset Mx,card_sdiff_of_subset Mw] at D
  have cx := card_le_card Mx
  have cw := card_le_card Mw
  change (↑(LX (t+1)).card : ℤ)-↑(LW (t+1)).card≤↑(LX t).card-↑(LW t).card+1
  omega

#print axioms continuedGrid_opposed_card_change

end HTTrees
