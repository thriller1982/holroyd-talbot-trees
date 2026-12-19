module

public import HTTrees.AtomicFaceCutCounting
public import HTTrees.NearLexHeadAccounting

@[expose] public section

namespace HTTrees

open Finset ForestAnalytic

theorem faceCode_extension_bounds (A : Finset ℕ) (l d : ℕ) :
    faceCode A l*2^d ≤ faceCode A (l+d) ∧
      faceCode A (l+d) < (faceCode A l+1)*2^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show l+(d+1)=(l+d)+1 by omega,faceCode_succ,pow_succ,← Nat.mul_assoc,← Nat.mul_assoc]
    obtain ⟨hl,hu⟩ := ih
    split <;> omega

theorem faceCode_last_failure {A : Finset ℕ} {l d : ℕ} (hl : l∉A)
    (ht : ∀ i, l < i → i < l+1+d → i∈A) :
    faceCode A (l+1+d)=(2*faceCode A l+1)*2^d := by
  induction d with
  | zero => simp [faceCode_succ,hl]
  | succ d ih =>
    rw [show l+1+(d+1)=(l+1+d)+1 by omega,faceCode_succ,
      ite_eq_left (ht _ (by omega) (by omega)),Nat.add_zero,
      ih (fun i a b => ht i a (by omega)),pow_succ]
    ring

theorem first_difference_before_last_failure {A B : Finset ℕ} {n l x : ℕ}
    (hBc : B⊆range n) (hcard : A.card=B.card)
    (hx : x∈A) (hn : x∉B) (he : ∀ i < x,i∈A ↔ i∈B)
    (hl : l∉A) (ht : ∀ i, l < i → i < n → i∈A) : x<l := by
  by_contra! h
  have H : l<x := lt_of_le_of_ne h (fun Eq => hl (Eq ▸ hx))
  have sub : B⊆A := by
    intro i hi
    by_cases q : i≤l
    · exact (he _ (q.trans_lt H)).mpr hi
    · exact ht _ (by omega) (mem_range.mp (hBc hi))
  exact hn ((Finset.eq_of_subset_of_card_le sub hcard.le).symm ▸ hx)

theorem faceCode_gap_endpoint_le_later {A B : Finset ℕ} {n l x : ℕ}
    (hBc : B⊆range n) (hcard : A.card=B.card)
    (hx : x∈A) (hn : x∉B) (he : ∀ i < x,i∈A ↔ i∈B)
    (hl : l∉A) (ht : ∀ i, l < i → i < n → i∈A) (hln : l<n) :
    (faceCode A l+1)*2^(n-l) ≤ faceCode B n := by
  have hxl := first_difference_before_last_failure hBc hcard hx hn he hl ht
  have hlt : faceCode A l+1≤faceCode B l := faceCode_lt_of_first_difference hxl hx hn he
  refine (Nat.mul_le_mul_right _ hlt).trans ?_
  simpa only [Nat.add_sub_of_le hln.le] using (faceCode_extension_bounds B l (n-l)).1

/-- Continuation by failures reaches the upper endpoint of the prefix
ending just before the last failure of the original face. -/
noncomputable def continuedHead {n : ℕ} (A : Finset (Fin n)) : ℚ :=
  quotaHi (faceWord (toNatFace A) (n-(terminalSuccesses (faceWord (toNatFace A) n)+1)))

def faceLower {n : ℕ} (A : Finset (Fin n)) : ℚ :=
  ((faceIndex A).val : ℚ)/2^n

theorem continuedHead_eq_last_failure {n l : ℕ} {A : Finset (Fin n)}
    (hl : l<n) (hf : l∉toNatFace A)
    (ht : ∀ i, l < i → i < n → i∈toNatFace A) :
    continuedHead A=((faceCode (toNatFace A) l+1 : ℕ) : ℚ)/2^l := by
  have E : l+1+(n-(l+1))=n := by omega
  have T := faceWord_terminal_last_failure (d:=n-(l+1)) hf (by simpa only [E] using ht)
  rw [E] at T
  unfold continuedHead
  rw [T,show n-(n-(l+1)+1)=l by omega,quotaHi_eq_index,faceWord_length]
  push_cast
  rfl

theorem continuedHead_on_grid {n l : ℕ} {A : Finset (Fin n)}
    (hl : l<n) (hf : l∉toNatFace A)
    (ht : ∀ i, l < i → i < n → i∈toNatFace A) :
    continuedHead A=(((faceCode (toNatFace A) l+1)*2^(n-l) : ℕ) : ℚ)/2^n := by
  rw [continuedHead_eq_last_failure hl hf ht]
  push_cast
  have E : (2:ℚ)^n=2^l*2^(n-l) := by
    rw [← pow_add,Nat.add_sub_of_le hl.le]
  rw [E]
  field_simp

theorem exists_last_failure_of_card_lt {n : ℕ} {A : Finset (Fin n)} (hA : A.card<n) :
    ∃ l<n,l∉toNatFace A ∧ ∀ i, l < i → i < n → i∈toNatFace A := by
  have E : A.card+(n-A.card)=n := by omega
  have hC : (toNatFace A).card=A.card := toNatFace_card A
  obtain ⟨l,hl,hf,ht,_⟩ := exists_faceWord_last_failure hC
    (by simpa only [E] using toNatFace_subset A) (show 0<n-A.card by omega)
  exact ⟨l,E ▸ hl,hf,by simpa only [E] using ht⟩

theorem faceLower_lt_continuedHead {n : ℕ} {A : Finset (Fin n)} (hA : A.card<n) :
    faceLower A<continuedHead A := by
  obtain ⟨l,hl,hf,ht⟩ := exists_last_failure_of_card_lt hA
  rw [continuedHead_on_grid hl hf ht,faceLower]
  apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
  change (faceCode (toNatFace A) n : ℚ) < (((faceCode (toNatFace A) l+1)*2^(n-l) : ℕ) : ℚ)
  have H := (faceCode_extension_bounds (toNatFace A) l (n-l)).2
  rw [Nat.add_sub_of_le hl.le] at H
  exact_mod_cast H

theorem continuedHead_le_faceLower_of_lexEarlier {n : ℕ} {A B : Finset (Fin n)}
    (hA : A.card<n) (hcard : A.card=B.card) (hab : lexEarlier A B) :
    continuedHead A≤faceLower B := by
  obtain ⟨l,hl,hf,ht⟩ := exists_last_failure_of_card_lt hA
  obtain ⟨x,hx,hn,H⟩ := eq_on_early_of_lexEarlier hab
  rw [continuedHead_on_grid hl hf ht,faceLower]
  apply (div_le_div_iff_of_pos_right (by positivity)).mpr
  change (((faceCode (toNatFace A) l+1)*2^(n-l) : ℕ) : ℚ)≤(faceCode (toNatFace B) n : ℚ)
  exact_mod_cast faceCode_gap_endpoint_le_later (A:=toNatFace A) (B:=toNatFace B) (toNatFace_subset B)
    (by simpa only [toNatFace_card] using hcard)
    (x:=x.val)
    (Finset.mem_map.mpr ⟨x,hx,rfl⟩)
    (by
      intro hm
      obtain ⟨j,hj,hEq⟩ := Finset.mem_map.mp hm
      exact hn (Fin.val_injective hEq ▸ hj))
    (by
      intro i hi
      let j : Fin n := ⟨i,hi.trans x.isLt⟩
      have hJ (C : Finset (Fin n)) : i∈toNatFace C ↔ j∈C := by
        constructor
        · intro h
          obtain ⟨u,hu,he⟩ := Finset.mem_map.mp h
          exact Fin.val_injective (show u.val=j.val from he) ▸ hu
        · exact fun h => Finset.mem_map.mpr ⟨j,h,rfl⟩
      rw [hJ,hJ]
      exact (H j hi).symm)
    hf ht hl

theorem continuedHead_strictMono_on_rank {n : ℕ} {A B : Finset (Fin n)}
    (hA : A.card<n) (hc : A.card=B.card) (h : lexEarlier A B) :
    continuedHead A<continuedHead B :=
  (continuedHead_le_faceLower_of_lexEarlier hA hc h).trans_lt
    (faceLower_lt_continuedHead (hc ▸ hA))

theorem faceLower_nonneg {n : ℕ} (A : Finset (Fin n)) : 0≤faceLower A := by
  unfold faceLower
  positivity

theorem continuedHead_pos {n : ℕ} (A : Finset (Fin n)) : 0<continuedHead A :=
  quotaHi_pos _

theorem continuedHead_le_one {n : ℕ} (A : Finset (Fin n)) : continuedHead A≤1 :=
  quotaHi_le_one _

noncomputable def continuedHeadLayer {n : ℕ} (k : ℕ) (s : ℚ) : Finset (Finset (Fin n)) :=
  (univ.powersetCard k).filter (fun A => continuedHead A≤s)

@[simp] theorem mem_continuedHeadLayer {n k : ℕ} {s : ℚ} {A : Finset (Fin n)} :
    A∈continuedHeadLayer k s ↔ A.card=k ∧ continuedHead A≤s := by
  simp [continuedHeadLayer,mem_powersetCard]

theorem continuedHeadLayer_lexInitial {n k : ℕ} (h : k<n) (s : ℚ) :
    LexInitial (continuedHeadLayer (n:=n) k s) k := by
  refine ⟨fun A ha => (mem_continuedHeadLayer.mp ha).1,?_⟩
  intro A ha B hb hba
  obtain ⟨hA,hG⟩ := mem_continuedHeadLayer.mp ha
  exact mem_continuedHeadLayer.mpr ⟨hb,
    (continuedHead_strictMono_on_rank (hb.symm ▸ h) (hb.trans hA.symm) hba).le.trans hG⟩

noncomputable def continuedHeadGap {n : ℕ} (k : ℕ) (s : ℚ) : Finset (Finset (Fin n)) :=
  (univ.powersetCard k).filter (fun A => faceLower A<s ∧ s<continuedHead A)

@[simp] theorem mem_continuedHeadGap {n k : ℕ} {s : ℚ} {A : Finset (Fin n)} :
    A∈continuedHeadGap k s ↔ A.card=k ∧ faceLower A<s ∧ s<continuedHead A := by
  simp [continuedHeadGap,mem_powersetCard]

theorem continuedHeadGap_card_le_one {n k : ℕ} (h : k<n) (s : ℚ) :
    #(continuedHeadGap (n:=n) k s) ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro A hA B hB
  obtain ⟨a,la,ua⟩ := mem_continuedHeadGap.mp hA
  obtain ⟨b,lb,ub⟩ := mem_continuedHeadGap.mp hB
  rcases lexEarlier_trichotomy (A:=A) (B:=B) with E | E | E
  · have H := continuedHead_le_faceLower_of_lexEarlier (a.symm ▸ h) (a.trans b.symm) E
    exact False.elim ((not_lt_of_ge (ua.le.trans H)) lb)
  · exact E
  · have H := continuedHead_le_faceLower_of_lexEarlier (b.symm ▸ h) (b.trans a.symm) E
    exact False.elim ((not_lt_of_ge (ub.le.trans H)) la)

theorem continuedHeadLayer_at_entry_gap_empty {n k : ℕ} (h : k<n)
    {A : Finset (Fin n)} (hA : A.card=k) :
    continuedHeadGap (n:=n) k (continuedHead A)=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro B hB
  obtain ⟨b,lb,ub⟩ := mem_continuedHeadGap.mp hB
  rcases lexEarlier_trichotomy (A:=A) (B:=B) with E | rfl | E
  · exact (not_lt_of_ge (continuedHead_le_faceLower_of_lexEarlier (hA.symm ▸ h) (hA.trans b.symm) E)) lb
  · exact (lt_irrefl _) ub
  · exact (not_lt_of_ge (continuedHead_strictMono_on_rank (b.symm ▸ h) (b.trans hA.symm) E).le) ub

theorem faceLower_complement_endpoint {n : ℕ} (A : Finset (Fin n)) :
    quotaHi (faceWord (toNatFace Aᶜ) n) = 1-faceLower A := by
  rw [quotaHi_eq_index,faceWord_length,faceLower]
  change ((faceIndex Aᶜ).val+1 : ℚ)/2^n = 1-((faceIndex A).val : ℚ)/2^n
  have E := faceIndex_complement A
  have E' : ((faceIndex Aᶜ).val : ℚ)+((faceIndex A).val : ℚ)+1=2^n := by exact_mod_cast E
  field_simp
  linarith

theorem continuedHeadLayer_mono {n k : ℕ} : Monotone (continuedHeadLayer (n:=n) k) :=
  fun _ _ h _ hA => mem_continuedHeadLayer.mpr
    ⟨(mem_continuedHeadLayer.mp hA).1,(mem_continuedHeadLayer.mp hA).2.trans h⟩

theorem continuedHeadLayer_zero {n k : ℕ} : continuedHeadLayer (n:=n) k 0=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro A h
  exact (not_le_of_gt (continuedHead_pos A)) (mem_continuedHeadLayer.mp h).2

theorem continuedHeadLayer_one {n k : ℕ} :
    continuedHeadLayer (n:=n) k 1=univ.powersetCard k := by
  ext A
  simp [mem_powersetCard,continuedHead_le_one]

theorem atomicQuotaLayer_add_opposite_continuedHead {a b : ℕ} (ha : 0<a) (s : ℚ) :
    atomicQuotaLayer a b s +
      #(continuedHeadLayer (n:=a+b) b (1-s)) +
      #(continuedHeadGap (n:=a+b) b (1-s)) = ((a+b).choose a : ℚ) := by
  classical
  let R : Finset (Finset (Fin (a+b))) := univ.powersetCard b
  let L := continuedHeadLayer (n:=a+b) b (1-s)
  let Z := continuedHeadGap (n:=a+b) b (1-s)
  let B := R.filter (fun A => 1-s≤faceLower A)
  have EB : atomicQuotaLayer a b s=(B.card : ℚ) := by
    rw [atomicQuotaLayer_eq_faceCount]
    congr 1
    symm
    apply Finset.card_bij (fun A _ => Aᶜ)
    · intro A hA
      obtain ⟨hc,hs⟩ := mem_filter.mp hA
      have hCard := (mem_powersetCard.mp hc).2
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
      · rw [card_compl,Fintype.card_fin,hCard,Nat.add_sub_cancel]
      · rw [faceLower_complement_endpoint]
        linarith
    · intro A _ B _ h
      simpa only [compl_compl] using congrArg (Compl.compl : Finset (Fin (a+b)) → _) h
    · intro A hA
      obtain ⟨hc,hs⟩ := mem_filter.mp hA
      have hCard := (mem_powersetCard.mp hc).2
      refine ⟨Aᶜ,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩,compl_compl A⟩
      · rw [card_compl,Fintype.card_fin,hCard,Nat.add_sub_cancel_left]
      · have E := faceLower_complement_endpoint Aᶜ
        rw [compl_compl] at E
        linarith
  have E : B∪L∪Z=R := by
    ext A
    simp only [mem_union,B,mem_filter,R,mem_powersetCard,subset_univ,true_and,
      mem_continuedHeadLayer,mem_continuedHeadGap,L,Z]
    constructor
    · rintro ((h|h)|h) <;> exact h.1
    · intro h
      by_cases hF : 1-s≤faceLower A
      · exact Or.inl (Or.inl ⟨h,hF⟩)
      · by_cases hG : continuedHead A≤1-s
        · exact Or.inl (Or.inr ⟨h,hG⟩)
        · exact Or.inr ⟨h,lt_of_not_ge hF,lt_of_not_ge hG⟩
  have D₁ : Disjoint B L := disjoint_left.mpr (fun A hA hL => by
    obtain ⟨hc,hs⟩ := mem_continuedHeadLayer.mp hL
    have H := faceLower_lt_continuedHead (show A.card<a+b by omega)
    exact (not_le_of_gt H) (hs.trans (mem_filter.mp hA).2))
  have D₂ : Disjoint (B∪L) Z := disjoint_left.mpr (fun A hA hZ => by
    obtain ⟨_,hl,hu⟩ := mem_continuedHeadGap.mp hZ
    rcases mem_union.mp hA with hA|hA
    · exact (not_le_of_gt hl) (mem_filter.mp hA).2
    · exact (not_le_of_gt hu) (mem_continuedHeadLayer.mp hA).2)
  have CR := congrArg Finset.card E
  dsimp only [R] at CR
  rw [card_union_of_disjoint D₂,card_union_of_disjoint D₁,card_powersetCard,card_univ,Fintype.card_fin,
    ← Nat.choose_symm (by omega : b≤a+b),Nat.add_sub_cancel] at CR
  rw [EB]
  exact_mod_cast CR

#print axioms faceLower_lt_continuedHead
#print axioms continuedHead_le_faceLower_of_lexEarlier
#print axioms continuedHeadLayer_lexInitial
#print axioms continuedHeadGap_card_le_one
#print axioms continuedHeadLayer_at_entry_gap_empty
#print axioms faceLower_complement_endpoint
#print axioms atomicQuotaLayer_add_opposite_continuedHead

end HTTrees
