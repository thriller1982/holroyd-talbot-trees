module

public import HTTrees.ContinuedHeadMass
public import HTTrees.AtomicNearLexBound

@[expose] public section

namespace HTTrees

open Finset ForestAnalytic PowerSeries
open scoped PowerSeries

def nearLexHeadOn (n : ℕ) (X : Finset (Finset ℕ)) (k b : ℕ) :=
  (nearLexHead X k b).image (ofNatFace n)

theorem nearLexHeadOn_image {n k b : ℕ} (h : k+b-1=n) (X : Finset (Finset ℕ)) :
    (nearLexHeadOn n X k b).image toNatFace=nearLexHead X k b := by
  rw [nearLexHeadOn,image_image]
  exact image_congr (fun A hA => toNatFace_ofNatFace (h ▸ (mem_nearLexHead.mp hA).1)) |>.trans
    (by simp)

theorem nearLexHeadOn_card {n k b : ℕ} (h : k+b-1=n) (X : Finset (Finset ℕ)) :
    (nearLexHeadOn n X k b).card=(nearLexHead X k b).card := by
  rw [← nearLexHeadOn_image h X,card_image_of_injective _ toNatFace_inj]

theorem nearLexHeadOn_rank {n k b : ℕ} (h : k+b-1=n) (X : Finset (Finset ℕ)) :
    (nearLexHeadOn n X k b : Set (Finset (Fin n))).Sized (k-1) := by
  intro A hA
  have E : toNatFace A∈nearLexHead X k b := by
    rw [← nearLexHeadOn_image h X]
    exact mem_image_of_mem _ hA
  exact (toNatFace_card A).symm.trans (mem_nearLexHead.mp E).2.1

theorem nearLexHeadOn_weight {n k b : ℕ} (hk : 0<k) (hb : 0<b) (h : k+b-1=n)
    (X : Finset (Finset ℕ)) (H : ℚ⟦X⟧) :
    (∑ A∈nearLexHeadOn n X k b,coeff (terminalRun A+1) H) =
      ∑ A∈nearLexHead X k b,coeff (1+nearRun A n) H := by
  conv_rhs => rw [← nearLexHeadOn_image h X,sum_image (fun _ _ _ _ he => toNatFace_inj he)]
  apply sum_congr rfl
  intro A hA
  rw [terminalRun_eq_nearRun A (show A.card<n by have E := nearLexHeadOn_rank h X hA; omega),Nat.add_comm]

theorem nearLexHead_weight_le_continued {r b : ℕ} (hb : 0<b) (X : Finset (Finset ℕ))
    (H : ℚ⟦X⟧) (hH : CoeffNN H) (s : ℚ)
    (hs : ∀ i, 0 < i → i ≤ r+1 →
      ((nearLexSlice X (r+1) b i).card : ℚ)≤atomicQuotaMass (PowerSeries.X^i) (r+1) (b-1) s) :
    (∑ A∈nearLexHeadOn (r+b) X (r+1) b,coeff (terminalRun A+1) H)
      ≤ continuedWeight (n:=r+b) r (fun i => coeff (i+1) H) s := by
  let h : r+1+b-1=r+b := by omega
  rw [nearLexHeadOn_weight (by omega) hb h,continuedWeight_coeff_eq_sum hb]
  let F := nearLexHead X (r+1) b
  let o (A : Finset ℕ) := nearRun A (r+b)
  have ho (A : Finset ℕ) (hA : A∈F) : o A∈range (r+1) := by
    obtain ⟨hbC,hc,_⟩ := mem_nearLexHead.mp hA
    have H := (nearRun_projection_decode (k:=r) (b:=b) (by omega : A.card=r)
      (by rwa [h] at hbC) hb).1
    exact mem_range.mpr (by dsimp only [o]; omega)
  rw [← sum_fiberwise_of_maps_to ho (fun C => coeff (1+o C) H)]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have E (A : Finset ℕ) (hA : A∈F.filter (fun C => o C=i)) :
      coeff (1+o A) H=coeff (i+1) H := by rw [(mem_filter.mp hA).2,Nat.add_comm]
  rw [sum_congr rfl E,sum_const,nsmul_eq_mul,mul_comm]
  have C := nearLexHead_run_card X (show 0<r+1 by omega) hb hi'
  rw [h] at C
  rw [C]
  have K := hs (i+1) (by omega) (by omega)
  rw [atomicQuotaMass_X_pow_single (by omega : i+1≤r+1),show r+1-(i+1)=r-i by omega] at K
  exact mul_le_mul_of_nonneg_left K (hH _)

theorem nearLex_cross_excess {P X Y : Finset (Finset ℕ)} {r b : ℕ}
    (hb : 0<b)
    (hdP : DownwardFaces P) (hsP : ShiftedFaces P) (he : FacesExtendTo P (r+b))
    (hempty : (∅ : Finset ℕ)∈P)
    (hX : X⊆P) (hsX : ShiftedFaces X) (hr : ∀ A∈X,A.card=r+1)
    (hCross : ∀ S∈X,∀ T∈Y,¬Disjoint S T) (s : ℚ) :
    let H := shiftedNormalized P (r+b)
    let L := continuedHeadLayer (n:=r+b) (b-1) (1-s)
    let Z := continuedHeadGap (n:=r+b) (b-1) (1-s)
    let U := nearLexHeadOn (r+b) X (r+1) b
    let V := nearLexHeadOn (r+b) Y b (r+1)
    (X.card : ℚ)-atomicQuotaMass H (r+1) (b-1) s ≤
      (L.card : ℚ)-V.card+Z.card-
      (continuedWeight (n:=r+b) r (fun i => coeff (i+1) H) s-
        ∑ A∈U,coeff (terminalRun A+1) H) := by
  let H := shiftedNormalized P (r+b)
  have h : r+1+b-1=r+b := by omega
  have h' : b+(r+1)-1=r+b := by omega
  have c : coeff 0 H=1 := shiftedNormalized_coeff_zero _ hempty
  have E := nearLex_card_bound_by_head (show 0<r+1 by omega) hb hdP hsP
    (by rwa [h]) hX hsX hr hCross
  dsimp only at E
  rw [h] at E
  change (X.card : ℚ)+coeff 0 H*(nearLexHead Y b (r+1)).card≤
    coeff 0 H*((r+b).choose (r+1) : ℚ)+_ at E
  rw [c,one_mul,one_mul,← nearLexHeadOn_card h' Y,
      ← nearLexHeadOn_weight (show 0<r+1 by omega) hb h X H] at E
  have Q := atomicQuotaLayer_add_opposite_continuedHead (a:=r+1) (b:=b-1) (by omega) s
  have e : r+1+(b-1)=r+b := by omega
  rw [e] at Q
  dsimp only
  change (X.card : ℚ)-atomicQuotaMass H (r+1) (b-1) s≤_
  rw [atomicQuotaMass_eq_zero_add_continued hb H s,c,one_mul]
  linarith only [E,Q]

/-- The refined simultaneous near-cross error for both ambient quota
series, using the cumulative convention that includes endpoints. -/
theorem shifted_refined_nearCross {P Q X Y : Finset (Finset ℕ)} {k b I J : ℕ}
    (hI : I≤k+1) (hJ : J≤b+1)
    (hdP : DownwardFaces P) (hsP : ShiftedFaces P) (heP : FacesExtendTo P (k+b+1))
    (hdQ : DownwardFaces Q) (hsQ : ShiftedFaces Q) (heQ : FacesExtendTo Q (k+b+1))
    (hP0 : (∅ : Finset ℕ)∈P) (hQ0 : (∅ : Finset ℕ)∈Q)
    (hX : X⊆P) (hY : Y⊆Q) (hsX : ShiftedFaces X) (hsY : ShiftedFaces Y)
    (hrX : ∀ A∈X,A.card=k+1) (hrY : ∀ A∈Y,A.card=b+1)
    (hCross : ∀ S∈X,∀ T∈Y,¬Disjoint S T)
    (hX0 : 0<I → 1≤coeff 1 (shiftedNormalized P (k+b+1)))
    (hY0 : 0<J → 1≤coeff 1 (shiftedNormalized Q (k+b+1)))
    (hXm : ∀ i, i+1<I → coeff (i+1) (shiftedNormalized P (k+b+1))≤
      coeff (i+1+1) (shiftedNormalized P (k+b+1)))
    (hYm : ∀ i, i+1<J → coeff (i+1) (shiftedNormalized Q (k+b+1))≤
      coeff (i+1+1) (shiftedNormalized Q (k+b+1))) :
    let n := k+b+1
    let H := shiftedNormalized P n
    let G := shiftedNormalized Q n
    ∃ s : ℚ, 0≤s ∧ s≤1 ∧
      RefinedNearError (continuedBadCount (n:=n) k I s) (continuedBadCount (n:=n) b J (1-s))
        ((X.card : ℚ)-atomicQuotaMass H (k+1) b s)
        ((Y.card : ℚ)-atomicQuotaMass G (b+1) k (1-s)) := by
  let n := k+b+1
  let H := shiftedNormalized P n
  let G := shiftedNormalized Q n
  let U := nearLexHeadOn n X (k+1) (b+1)
  let V := nearLexHeadOn n Y (b+1) (k+1)
  have ex : k+1+(b+1)-1=n := by dsimp [n]; omega
  have ey : b+1+(k+1)-1=n := by dsimp [n]; omega
  have eN : b+(k+1)=n := by dsimp [n]; omega
  have hU : (U : Set (Finset (Fin n))).Sized k := by simpa only [Nat.add_sub_cancel] using nearLexHeadOn_rank ex X
  have hV : (V : Set (Finset (Fin n))).Sized b := by simpa only [Nat.add_sub_cancel] using nearLexHeadOn_rank ey Y
  have hsU : ShiftedFaces (U.image toNatFace) := by
    change ShiftedFaces ((nearLexHeadOn n X (k+1) (b+1)).image toNatFace)
    rw [nearLexHeadOn_image ex]
    exact nearLexHead_shifted hsX _ _
  have hsV : ShiftedFaces (V.image toNatFace) := by
    change ShiftedFaces ((nearLexHeadOn n Y (b+1) (k+1)).image toNatFace)
    rw [nearLexHeadOn_image ey]
    exact nearLexHead_shifted hsY _ _
  have hHC : CoeffNN H := shiftedNormalized_coeffNN hdP hsP heP
  have hGC : CoeffNN G := shiftedNormalized_coeffNN hdQ hsQ heQ
  let x (s : ℚ) := (X.card : ℚ)-atomicQuotaMass H (k+1) b s
  let y (s : ℚ) := (Y.card : ℚ)-atomicQuotaMass G (b+1) k (1-s)
  have hx (s : ℚ) : x s≤
      ((continuedHeadLayer (n:=n) b (1-s)).card : ℚ)-V.card+
      (continuedHeadGap (n:=n) b (1-s)).card-
      (continuedWeight (n:=n) k (fun i => coeff (i+1) H) s-
        ∑ A∈U,coeff (terminalRun A+1) H) :=
    nearLex_cross_excess (show 0<b+1 by omega) hdP hsP heP hP0 hX hsX hrX hCross s
  have hy (s : ℚ) : y s≤
      ((continuedHeadLayer (n:=n) k s).card : ℚ)-U.card+
      (continuedHeadGap (n:=n) k s).card-
      (continuedWeight (n:=n) b (fun i => coeff (i+1) G) (1-s)-
        ∑ A∈V,coeff (terminalRun A+1) G) := by
    have E := nearLex_cross_excess (show 0<k+1 by omega) hdQ hsQ (by rwa [eN])
      hQ0 hY hsY hrY (fun T hT S hS H => hCross S hS T hT H.symm) (1-s)
    dsimp only at E
    rw [eN,show 1-(1-s)=s by ring] at E
    exact E
  obtain ⟨s,hs,hS,hT⟩ := shifted_atomicNearLex_positive_slices
    (show 0<k+1 by omega) (show 0<b+1 by omega) hsX hsY hCross
  have hs' : QuotaAdmissibleCut k b s := hs
  obtain ⟨t,ht,hte⟩ := hs'.dyadic
  let u := 4*t
  have hu : u≤2^(n+1) := by
    change 4*t≤2^(k+b+1+1)
    rw [pow_succ,pow_succ]
    omega
  have hcut : s=continuedGrid n u := by
    rw [hte]
    unfold continuedGrid
    dsimp only [n,u]
    push_cast
    rw [pow_succ,pow_succ]
    ring
  have cx := nearLexHead_weight_le_continued (r:=k) (b:=b+1) (by omega) X H hHC s hS
  have cw := nearLexHead_weight_le_continued (r:=b) (b:=k+1) (by omega) Y G hGC (1-s) hT
  rw [eN] at cw
  rw [hcut] at cx cw
  exact refined_continued_balance (by dsimp [n]; omega) (by dsimp [n]; omega) hI hJ hU hV hsU hsV
    (fun i => coeff (i+1) H) (fun i => coeff (i+1) G) hX0 hXm (fun i _ => hHC _)
    hY0 hYm (fun i _ => hGC _) x y hx hy ⟨u,hu,cx,cw⟩

#print axioms nearLex_cross_excess
#print axioms shifted_refined_nearCross
#print axioms nearLexHead_weight_le_continued

end HTTrees
