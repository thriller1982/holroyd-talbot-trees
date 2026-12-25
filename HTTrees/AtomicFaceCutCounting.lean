module

public import HTTrees.AtomicQuotaWordCounting
public import HTTrees.QuotaWordIndex

@[expose] public section

namespace HTTrees

open ForestAnalytic Finset

theorem quotaWordIndex_inj_of_length {x y : List Bool}
    (hlen : x.length=y.length) (h : quotaWordIndex x=quotaWordIndex y) : x=y := by
  induction x generalizing y with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons a xs ih =>
    cases y with
    | nil => simp at hlen
    | cons b ys =>
      have E : xs.length=ys.length := by simpa only [List.length_cons,Nat.succ_inj] using hlen
      have X := quotaWordIndex_lt xs
      have Y := quotaWordIndex_lt ys
      rw [E] at X
      cases a <;> cases b <;> simp only [quotaWordIndex,E] at h <;> try omega
      · exact congrArg (List.cons false) (ih E h)
      · exact congrArg (List.cons true) (ih E (by omega))

theorem faceWord_on_fin_surjective_length {n : ℕ} {w : List Bool} (h : w.length=n) :
    ∃ A : Finset (Fin n),faceWord (toNatFace A) n=w := by
  let i : Fin (2^n) := ⟨quotaWordIndex w,by simpa only [h] using quotaWordIndex_lt w⟩
  let A := (faceIndexEquiv n).symm i
  have E : faceIndex A=i := (faceIndexEquiv n).apply_symm_apply i
  exact ⟨A,quotaWordIndex_inj_of_length (by rw [faceWord_length,h]) (congrArg Fin.val E)⟩

theorem atomicQuotaLayer_eq_faceCount (k b : ℕ) (s : ℚ) :
    atomicQuotaLayer k b s =
      (#((univ.powersetCard k : Finset (Finset (Fin (k+b)))).filter
        (fun A => quotaHi (faceWord (toNatFace A) (k+b))≤s)) : ℚ) := by
  classical
  rw [atomicQuotaLayer_eq_atomicWordFamily_count]
  congr 1
  have known (w : List Bool) (hw : w∈atomicWordFamily k b) : quotaWordIndex w<2^(k+b) := by
    obtain ⟨A,B⟩ := mem_atomicWordFamily.mp hw
    have H := quota_counts_add w
    rw [A,B] at H
    simpa only [← H] using quotaWordIndex_lt w
  apply Finset.card_bij (fun w hw => (faceIndexEquiv (k+b)).symm
    ⟨quotaWordIndex w,known w (mem_filter.mp hw).1⟩)
  · intro w hw
    obtain ⟨W,Wc⟩ := mem_filter.mp hw
    have E := mem_atomicWordFamily.mp W
    have F := quota_counts_add w
    rw [E.1,E.2] at F
    let i : Fin (2^(k+b)) := ⟨quotaWordIndex w,by simpa only [← F] using quotaWordIndex_lt w⟩
    let A := (faceIndexEquiv (k+b)).symm i
    have H : faceWord (toNatFace A) (k+b)=w :=
      quotaWordIndex_inj_of_length (by rw [faceWord_length,F]) (congrArg Fin.val ((faceIndexEquiv _).apply_symm_apply i))
    have Card : A.card=k := by
      have L := successCount_faceWord (toNatFace A) (k+b)
      rw [H,E.1,prefixCount_full (toNatFace_subset A),toNatFace_card] at L
      exact L.symm
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,Card⟩,by change quotaHi (faceWord (toNatFace A) (k+b)) ≤ s; rwa [H]⟩
  · intro x hx y hy E
    apply quotaWordIndex_inj_of_length
    · have X := quota_counts_add x
      have Y := quota_counts_add y
      obtain ⟨a,b'⟩ := mem_atomicWordFamily.mp (mem_filter.mp hx).1
      obtain ⟨c,d⟩ := mem_atomicWordFamily.mp (mem_filter.mp hy).1
      omega
    · exact congrArg Fin.val ((faceIndexEquiv (k+b)).symm.injective E)
  · intro A hA
    obtain ⟨hC,hcut⟩ := mem_filter.mp hA
    have aC := (mem_powersetCard.mp hC).2
    let w := faceWord (toNatFace A) (k+b)
    have hw : w∈atomicWordFamily k b := by
      apply mem_atomicWordFamily.mpr
      have E : successCount w=k := by
        dsimp only [w]
        rw [successCount_faceWord,prefixCount_full (toNatFace_subset A),toNatFace_card,aC]
      refine ⟨E,?_⟩
      have C := quota_counts_add w
      rw [E,show w.length=k+b from faceWord_length _ _] at C
      omega
    refine ⟨w,mem_filter.mpr ⟨hw,hcut⟩,?_⟩
    exact (faceIndexEquiv (k+b)).symm_apply_apply A

#print axioms atomicQuotaLayer_eq_faceCount

end HTTrees
