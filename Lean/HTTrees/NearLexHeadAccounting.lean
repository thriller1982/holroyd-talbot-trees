module

public import HTTrees.NearLexAccounting

@[expose] public section

namespace HTTrees

open Finset PowerSeries ForestAnalytic

def nearLexHead (X : Finset (Finset ℕ)) (k b : ℕ) : Finset (Finset ℕ) :=
  ((range (k+b-1)).powersetCard (k-1)).filter (fun A => insert (k+b-1) A∈X)

theorem mem_nearLexHead {X : Finset (Finset ℕ)} {A : Finset ℕ} {k b : ℕ} :
    A∈nearLexHead X k b ↔ A⊆range (k+b-1) ∧ A.card=k-1 ∧ insert (k+b-1) A∈X := by
  rw [nearLexHead,mem_filter,mem_powersetCard,and_assoc]

theorem nearLexHead_shifted {X : Finset (Finset ℕ)} (hX : ShiftedFaces X) (k b : ℕ) :
    ShiftedFaces (nearLexHead X k b) := by
  intro A hA x y hxy hy hx
  obtain ⟨AD,Ac,AI⟩ := mem_nearLexHead.mp hA
  have yN := mem_range.mp (AD hy)
  have xN := hxy.trans yN
  have xNe : x≠k+b-1 := Nat.ne_of_lt xN
  have yNe : y≠k+b-1 := Nat.ne_of_lt yN
  apply mem_nearLexHead.mpr
  refine ⟨insert_subset_iff.mpr ⟨mem_range.mpr xN,(erase_subset _ _).trans AD⟩,?_,?_⟩
  · rw [card_insert_of_notMem (fun e => hx (mem_of_mem_erase e)),card_erase_add_one hy,Ac]
  · have H := hX _ AI hxy (mem_insert_of_mem hy) (by simp [xNe,hx])
    rwa [erase_insert_of_ne yNe.symm,insert_comm] at H

theorem nearLex_zero_add_opposite_head_le {X Y : Finset (Finset ℕ)} {k b : ℕ} (hb : 0<b)
    (hCross : ∀ S∈X,∀ T∈Y,¬Disjoint S T) :
    (nearLexSlice X k b 0).card+(nearLexHead Y b k).card≤(k+b-1).choose k := by
  classical
  let D := range (k+b-1)
  let A := nearLexSlice X k b 0
  let H := nearLexHead Y b k
  let B := H.image (fun z => D\z)
  have HA : A⊆D.powersetCard k := by
    intro x hx
    obtain ⟨R,C,_⟩ := mem_nearLexSlice.mp hx
    exact mem_powersetCard.mpr ⟨by simpa only [Nat.sub_zero] using R,by simpa only [Nat.sub_zero] using C⟩
  have HB : B⊆D.powersetCard k := by
    intro z hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
    obtain ⟨sd,sc,_⟩ := mem_nearLexHead.mp hs
    rw [Nat.add_comm b k] at sd
    refine mem_powersetCard.mpr ⟨sdiff_subset,?_⟩
    rw [card_sdiff_of_subset sd,sc,card_range]
    omega
  have BC : B.card=H.card := by
    apply card_image_of_injOn
    intro x hx y hy e
    have X := (mem_nearLexHead.mp hx).1
    have Y := (mem_nearLexHead.mp hy).1
    rw [Nat.add_comm b k] at X Y
    have he := congrArg (fun z : Finset ℕ => D\z) e
    exact (Finset.sdiff_sdiff_eq_self (show x⊆D from X)).symm.trans (he.trans (Finset.sdiff_sdiff_eq_self (show y⊆D from Y)))
  have HD : Disjoint A B := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz'
    have hX := (mem_nearLexSlice.mp hz).2.2
    have hY := (mem_nearLexHead.mp hs).2.2
    rw [Nat.add_comm b k] at hY
    have zero : highBlock (k+b) 0=∅ := by simp [highBlock]
    rw [zero,union_empty] at hX
    apply hCross _ hX _ hY
    apply disjoint_left.mpr
    intro u hu hu'
    have E := mem_sdiff.mp hu
    rcases mem_insert.mp hu' with e|e
    · have C := mem_range.mp E.1
      omega
    · exact E.2 e
  have W := card_le_card (union_subset HA HB)
  rwa [card_union_of_disjoint HD,BC,card_powersetCard,card_range] at W

private theorem highBlock_succ_insert {n i : ℕ} (hi : i≤n) :
    highBlock (n+1) (i+1)=insert n (highBlock n i) := by
  ext x
  simp only [highBlock,mem_sdiff,mem_range,mem_insert]
  omega

private theorem highBlock_small_disjoint {n i : ℕ} {S : Finset ℕ}
    (hS : S⊆range (n-i-1)) : Disjoint S (highBlock n i) := by
  exact disjoint_left.mpr fun x hx hx' => by
    have H := mem_range.mp (hS hx)
    have E := (mem_sdiff.mp hx').2
    exact E (mem_range.mpr (by omega))

theorem nearLexHead_run_card (X : Finset (Finset ℕ)) {k b i : ℕ}
    (hk : 0<k) (hb : 0<b) (hi : i<k) :
    ((nearLexHead X k b).filter (fun C => nearRun C (k+b-1)=i)).card=
      (nearLexSlice X k b (i+1)).card := by
  classical
  let n := k+b-1
  let l := n-i-1
  have nE : k-1+b=n := by dsimp [n]; omega
  have nE' : n+1=k+b := by dsimp [n]; omega
  have hidx : k+b-(i+1)-1=l := by dsimp [n,l]; omega
  have m : highBlock (k+b) (i+1)=insert n (highBlock n i) := by
    rw [← nE']; exact highBlock_succ_insert (by dsimp [n]; omega)
  let A := (nearLexHead X k b).filter (fun C => nearRun C n=i)
  let B := nearLexSlice X k b (i+1)
  have he : B.image (fun S => S∪highBlock n i)=A := by
    ext C
    rw [mem_image,mem_filter,mem_nearLexHead]
    constructor
    · rintro ⟨S,hS,rfl⟩
      obtain ⟨SB,Sc,SX⟩ := mem_nearLexSlice.mp hS
      rw [hidx] at SB
      have hd : Disjoint S (highBlock n i) := highBlock_small_disjoint SB
      refine ⟨⟨?_,?_,?_⟩,?_⟩
      · exact union_subset (SB.trans (range_subset_range.mpr (by dsimp [l]; omega))) sdiff_subset
      · have cardB : (highBlock n i).card=i := by
          unfold highBlock
          rw [card_sdiff_of_subset (range_subset_range.mpr (Nat.sub_le ..)),card_range,card_range]
          dsimp [n]
          omega
        rw [card_union_of_disjoint hd,Sc,cardB]
        omega
      · rw [m,Finset.union_insert] at SX
        exact SX
      · have E : l+1+i=n := by dsimp [l,n]; omega
        have no : l∉S∪highBlock n i := by
          intro h
          rcases mem_union.mp h with H|H
          · exact (Nat.lt_irrefl _) (mem_range.mp (SB H))
          · exact (mem_sdiff.mp H).2 (mem_range.mpr (by dsimp [l,n]; omega))
        change terminalSuccesses (faceWord (S∪highBlock n i) n)=i
        have Q (x : ℕ) (hx : l<x) (hx' : x<l+1+i) : x∈S∪highBlock n i := by
          refine mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨mem_range.mpr (by omega),?_⟩))
          intro hh
          have jx := mem_range.mp hh
          dsimp [l,n] at hx jx
          omega
        have W := faceWord_terminal_last_failure (d:=i) no Q
        rwa [E] at W
    · rintro ⟨⟨CB,Cc,CX⟩,CR⟩
      have E := nearRun_projection_decode (k:=k-1) (b:=b) Cc (by rwa [nE]) hb
      dsimp only at E
      rw [nE,CR] at E
      obtain ⟨_,cs,ce,_⟩ := E
      change (C∩range l).card=k-1-i at cs
      change C=(C∩range l)∪highBlock n i at ce
      refine ⟨C∩range l,mem_nearLexSlice.mpr ⟨by rw [hidx]; exact inter_subset_right,by omega,?_⟩,ce.symm⟩
      rw [m,Finset.union_insert,← ce]
      exact CX
  have inj : Set.InjOn (fun S => S∪highBlock n i) ↑B := by
    intro S hS T hT H
    have SS := (mem_nearLexSlice.mp hS).1
    have TS := (mem_nearLexSlice.mp hT).1
    rw [hidx] at SS TS
    have E := congrArg (fun x : Finset ℕ => x\highBlock n i) H
    rw [union_sdiff_cancel_right (highBlock_small_disjoint SS),
      union_sdiff_cancel_right (highBlock_small_disjoint TS)] at E
    exact E
  change A.card=B.card
  rw [← he,card_image_of_injOn inj]

theorem nearLex_card_bound_by_head {P X Y : Finset (Finset ℕ)} {k b : ℕ}
    (hk : 0<k) (hb : 0<b)
    (hdown : DownwardFaces P) (hsP : ShiftedFaces P) (he : FacesExtendTo P (k+b-1))
    (hX : X⊆P) (hsX : ShiftedFaces X) (hr : ∀ A∈X,A.card=k)
    (hCross : ∀ S∈X,∀ T∈Y,¬Disjoint S T) :
    let H := shiftedNormalized P (k+b-1)
    (X.card : ℚ) + coeff 0 H*(nearLexHead Y b k).card ≤
      coeff 0 H*((k+b-1).choose k : ℚ)+
        ∑ C∈nearLexHead X k b, coeff (1+nearRun C (k+b-1)) H := by
  let H := shiftedNormalized P (k+b-1)
  have H0 : 0≤coeff 0 H := shiftedNormalized_coeffNN hdown hsP he 0
  have E := nearLex_card_bound hdown hsP he hX hsX hr hb
  dsimp only at E
  rw [Finset.sum_range_succ'] at E
  let HX := nearLexHead X k b
  let run (C : Finset ℕ) := nearRun C (k+b-1)
  have HR (C : Finset ℕ) (hC : C∈HX) : run C∈range k := by
    obtain ⟨hbC,hc,_⟩ := mem_nearLexHead.mp hC
    have H := (nearRun_projection_decode (k:=k-1) (b:=b) hc
      (by rwa [show k-1+b=k+b-1 by omega]) hb).1
    rw [show k-1+b=k+b-1 by omega] at H
    exact mem_range.mpr (by dsimp only [run]; omega)
  have W := sum_fiberwise_of_maps_to HR (fun C => coeff (1+run C) H)
  have W' :
      (∑ i∈range k,coeff (i+1) H*((nearLexSlice X k b (i+1)).card : ℚ)) =
      ∑ C∈HX,coeff (1+run C) H := by
    rw [← W]
    apply sum_congr rfl
    intro i hi
    have eq := nearLexHead_run_card X hk hb (mem_range.mp hi)
    have F (A : Finset ℕ) (hA : A∈HX.filter (fun C => run C=i)) :
        coeff (1+run A) H=coeff (i+1) H := by rw [(mem_filter.mp hA).2,Nat.add_comm]
    rw [sum_congr rfl F,sum_const,nsmul_eq_mul]
    change _ = (((HX.filter (fun C => run C=i)).card : ℕ) : ℚ)*_
    rw [eq,mul_comm]
  change ((X.card : ℕ) : ℚ) ≤
    (∑ i∈range k,coeff (i+1) H*((nearLexSlice X k b (i+1)).card : ℚ))+
      coeff 0 H*(nearLexSlice X k b 0).card at E
  rw [W'] at E
  have T : ((nearLexSlice X k b 0).card : ℚ)+(nearLexHead Y b k).card≤((k+b-1).choose k : ℚ) := by
    exact_mod_cast nearLex_zero_add_opposite_head_le hb hCross
  have R := mul_le_mul_of_nonneg_left T H0
  linarith only [E,R]

#print axioms nearLex_card_bound_by_head

#print axioms nearLex_zero_add_opposite_head_le

end HTTrees
