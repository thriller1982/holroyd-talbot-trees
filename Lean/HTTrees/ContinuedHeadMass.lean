module

public import HTTrees.ContinuedHeadCuts
public import HTTrees.QuotaProjectionMass
public import HTTrees.RefinedContinuedCut

@[expose] public section

namespace HTTrees

open Finset ForestAnalytic PowerSeries
open scoped PowerSeries

theorem quotaHi_faceWord_congr {A B : Finset ℕ} {m : ℕ} (h : ∀ j < m,j∈A ↔ j∈B) :
    quotaHi (faceWord A m)=quotaHi (faceWord B m) := by
  rw [quotaHi_eq_index,quotaHi_eq_index,faceWord_length,faceWord_length]
  change ((faceCode A m : ℚ)+1)/2^m=((faceCode B m : ℚ)+1)/2^m
  rw [faceCode_congr h]

theorem nearRun_of_prefix_union_highBlock {S : Finset ℕ} {n i : ℕ} (hi : i<n)
    (hS : S⊆range (n-i-1)) :
    nearRun (S∪highBlock n i) n=i := by
  let l := n-i-1
  have E : l+1+i=n := by dsimp [l]; omega
  have hno : l∉S∪highBlock n i := by
    intro h
    rcases mem_union.mp h with h | h
    · exact lt_irrefl _ (mem_range.mp (hS h))
    · exact (mem_sdiff.mp h).2 (mem_range.mpr (by dsimp [l]; omega))
  change terminalSuccesses (faceWord (S∪highBlock n i) n)=i
  have H := faceWord_terminal_last_failure (d:=i) hno (by
    intro j hj hj'
    apply mem_union_right
    exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),fun hr => by
      have H := mem_range.mp hr
      dsimp [l] at hj
      omega⟩)
  rwa [E] at H

theorem prefix_union_highBlock_base {S : Finset ℕ} {n i : ℕ}
    (hS : S⊆range (n-i-1)) :
    (S∪highBlock n i)∩range (n-i-1)=S := by
  ext j
  simp only [mem_inter,mem_union,highBlock,mem_sdiff,mem_range]
  have H (hj : j∈S) := mem_range.mp (hS hj)
  grind

/-- Prefix counts at a continued endpoint equal the atomic quota law.
There is exactly one last-failure extension for each valid prefix. -/
theorem continuedHeadLayer_run_card {r b i : ℕ} (hb : 0<b) (hi : i≤r) (s : ℚ) :
    (#((continuedHeadLayer (n:=r+b) r s).filter
        (fun A => nearRun (toNatFace A) (r+b)=i)) : ℚ) =
      atomicQuotaLayer (r-i) (b-1) s := by
  classical
  let n := r+b
  let l := n-i-1
  let m := r-i+(b-1)
  have he : m=l := by dsimp [l,m,n]; omega
  let P := (continuedHeadLayer (n:=n) r s).filter (fun A => nearRun (toNatFace A) n=i)
  let Q := (univ.powersetCard (r-i) : Finset (Finset (Fin m))).filter
    (fun B => quotaHi (faceWord (toNatFace B) m)≤s)
  rw [atomicQuotaLayer_eq_faceCount]
  change ((P.card : ℕ) : ℚ)=Q.card
  congr 1
  let f (A : Finset (Fin n)) := ofNatFace m (toNatFace A∩range l)
  have fval (A : Finset (Fin n)) : toNatFace (f A)=toNatFace A∩range l := by
    exact toNatFace_ofNatFace (by rw [he]; exact inter_subset_right)
  have fm (A : Finset (Fin n)) (h : nearRun (toNatFace A) n=i) :
      continuedHead A=quotaHi (faceWord (toNatFace (f A)) m) := by
    unfold continuedHead
    change quotaHi (faceWord (toNatFace A) (n-(nearRun (toNatFace A) n+1)))=_
    rw [h,show n-(i+1)=l by dsimp [l]; omega,fval]
    -- Change only the length, not the type of the prefix face.
    have EQ : faceWord (toNatFace A∩range l) m=faceWord (toNatFace A∩range l) l :=
      congrArg (faceWord (toNatFace A∩range l)) he
    rw [EQ]
    exact quotaHi_faceWord_congr (fun j hj => by simp [hj])
  have decode (A : Finset (Fin n)) (hA : A∈P) :
      (toNatFace A∩range l).card=r-i ∧ toNatFace A=(toNatFace A∩range l)∪highBlock n i := by
    obtain ⟨hC,hI⟩ := mem_filter.mp hA
    have c := (mem_continuedHeadLayer.mp hC).1
    have D := nearRun_projection_decode (k:=r) (b:=b) ((toNatFace_card A).trans c) (toNatFace_subset A) hb
    dsimp only at D
    change nearRun (toNatFace A) n=i at hI
    rw [hI] at D
    exact ⟨D.2.1,D.2.2.1⟩
  apply Finset.card_bij (fun A _ => f A)
  · intro A hA
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
    · rw [← toNatFace_card,fval]
      exact (decode A hA).1
    · rw [← fm A (mem_filter.mp hA).2]
      exact (mem_continuedHeadLayer.mp (mem_filter.mp hA).1).2
  · intro A hA B hB E
    apply toNatFace_inj
    have F := congrArg (toNatFace (n:=m)) E
    rw [fval,fval] at F
    exact (decode A hA).2.trans (by rw [F,← (decode B hB).2])
  · intro B hB
    let S := toNatFace B
    have hs : S⊆range l := by rw [← he]; exact toNatFace_subset B
    let C := S∪highBlock n i
    have hc : C⊆range n := union_subset
      (hs.trans (range_subset_range.mpr (by dsimp [l]; omega))) sdiff_subset
    let A := ofNatFace n C
    have E : toNatFace A=C := toNatFace_ofNatFace hc
    have FI : f A=B := by
      apply toNatFace_inj
      rw [fval,E,prefix_union_highBlock_base hs]
    have R : nearRun (toNatFace A) n=i := by
      rw [E]
      exact nearRun_of_prefix_union_highBlock (by dsimp [n]; omega) hs
    refine ⟨A,mem_filter.mpr ⟨mem_continuedHeadLayer.mpr ⟨?_,?_⟩,R⟩,FI⟩
    · have hdis : Disjoint S (highBlock n i) := disjoint_left.mpr (fun x hx hx' =>
        (mem_sdiff.mp hx').2 (mem_range.mpr (by have H := mem_range.mp (hs hx); dsimp [l] at H; omega)))
      have cs : S.card=r-i := (toNatFace_card B).trans (mem_powersetCard.mp (mem_filter.mp hB).1).2
      have ci : (highBlock n i).card=i := by
        unfold highBlock
        rw [card_sdiff_of_subset (range_subset_range.mpr (Nat.sub_le ..)),card_range,card_range]
        dsimp [n]
        omega
      rw [← toNatFace_card,E,show C=S∪highBlock n i from rfl,card_union_of_disjoint hdis,cs,ci]
      omega
    · rw [fm A R,FI]
      exact (mem_filter.mp hB).2

theorem atomicQuotaMass_X_pow_single {k b i : ℕ} (hi : i≤k) (s : ℚ) :
    atomicQuotaMass (PowerSeries.X^i) k b s=atomicQuotaLayer (k-i) b s := by
  unfold atomicQuotaMass
  rw [Finset.sum_eq_single i]
  · simp [coeff_X_pow_self]
  · intro j hj ne
    simp [coeff_X_pow,ne]
  · intro hn
    exact False.elim (hn (mem_range.mpr (by omega)))

theorem continuedWeight_coeff_eq_sum {r b : ℕ} (hb : 0<b) (H : ℚ⟦X⟧) (s : ℚ) :
    continuedWeight (n:=r+b) r (fun i => coeff (i+1) H) s =
      ∑ i∈range (r+1),coeff (i+1) H * atomicQuotaLayer (r-i) (b-1) s := by
  have E := runCount_weighted_sum (continuedHeadLayer_lexInitial (n:=r+b) (k:=r) (by omega) s).1
    (fun i => coeff (i+1) H)
  unfold continuedWeight
  rw [← E]
  apply Finset.sum_congr rfl
  intro i hi
  unfold runCount
  congr 1
  rw [← continuedHeadLayer_run_card hb (show i≤r by have := mem_range.mp hi; omega)]
  congr 2
  ext A
  refine ⟨?_,?_⟩ <;> intro ha <;> obtain ⟨hA,h⟩ := mem_filter.mp ha <;> apply mem_filter.mpr <;>
    exact ⟨hA,by rw [← terminalRun_eq_nearRun A (show A.card<r+b by
      have K := (mem_continuedHeadLayer.mp hA).1; omega)] at *; exact h⟩

theorem atomicQuotaMass_eq_zero_add_continued {r b : ℕ} (hb : 0<b) (H : ℚ⟦X⟧) (s : ℚ) :
    atomicQuotaMass H (r+1) (b-1) s =
      coeff 0 H * atomicQuotaLayer (r+1) (b-1) s+
      continuedWeight (n:=r+b) r (fun i => coeff (i+1) H) s := by
  rw [continuedWeight_coeff_eq_sum hb]
  unfold atomicQuotaMass
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [show r+1-(i+1)=r-i by omega]

theorem continuedWeight_explicit_grid {n k : ℕ} {s : ℚ}
    (h : QuotaAdmissibleCut k (n-k) s) (hk : k≤n) :
    ∃ t≤2^(n+1),s=continuedGrid n t := by
  obtain ⟨u,hu,hs⟩ := h.dyadic
  rw [Nat.add_sub_of_le hk] at hs hu
  refine ⟨2*u,?_,?_⟩
  · rw [pow_succ]; omega
  · rw [hs]
    simp only [continuedGrid,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
    ring

#print axioms continuedHeadLayer_run_card
#print axioms atomicQuotaMass_eq_zero_add_continued

end HTTrees
