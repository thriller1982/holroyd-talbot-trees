module

public import HTTrees.EligibleKruskalKatona
public import HTTrees.LexUpperShadow

@[expose] public section

namespace HTTrees

open Finset Finset.Colex

variable {n : ℕ}

def reversedBlock (B : Finset (Fin n)) : Finset (Fin n) :=
  B.map (Fin.revPerm (n:=n)).toEmbedding

def lexEligible (B : Finset (Fin n)) (k : ℕ) : Finset (Finset (Fin n)) :=
  (univ.powersetCard k).filter (fun x => ¬ B⊆x)

def RestrictedLexInitial (B : Finset (Fin n)) (P : Finset (Finset (Fin n))) (k : ℕ) : Prop :=
  P⊆lexEligible B k ∧ ∀ x∈P,∀ y∈lexEligible B k,lexEarlier y x → y∈P

theorem mem_lexEligible {B : Finset (Fin n)} {k : ℕ} {S : Finset (Fin n)} :
    S∈lexEligible B k ↔ S.card=k ∧ ¬ B⊆S := by
  simp [lexEligible]

theorem reversedBlock_mem {B : Finset (Fin n)} {a : Fin n} :
    a∈reversedBlock B ↔ a.rev∈B := by
  rw [reversedBlock,mem_map]
  exact ⟨fun ⟨x,hx,e⟩ => by
    change x.rev=a at e
    simpa [← e] using hx,
    fun h => ⟨a.rev,h,Fin.rev_rev _⟩⟩

theorem reversedBlock_initial {B : Finset (Fin n)}
    (hB : ∀ a∈B,∀ b,a<b → b∈B) : BlockInitial univ (reversedBlock B) := by
  refine ⟨subset_univ _,?_⟩
  intro a ha b hb hba
  exact reversedBlock_mem.mpr (hB a.rev (reversedBlock_mem.mp ha) b.rev (Fin.rev_lt_rev.mpr hba))

theorem reverseCompl_mem_eligible_of_mem_lexEligible {B : Finset (Fin n)} {k : ℕ}
    {S : Finset (Fin n)} (hS : S∈lexEligible B k) :
    reverseCompl S∈eligibleSets univ (reversedBlock B) (n-k) := by
  obtain ⟨hc,hn⟩ := mem_lexEligible.mp hS
  have H : ∃ a∈B,a∉S := by
    change ¬∀ a,a∈B → a∈S at hn
    push Not at hn
    exact hn
  obtain ⟨a,ha,ha'⟩ := H
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_reverseCompl,hc]⟩,
    ⟨a.rev,mem_inter.mpr ⟨by simpa using ha',by simpa only [reversedBlock_mem,Fin.rev_rev] using ha⟩⟩⟩

theorem reverseCompl_mem_lexEligible_of_mem_eligible {B : Finset (Fin n)} {k : ℕ}
    (hk : k≤n) {S : Finset (Fin n)} (hS : S∈eligibleSets univ (reversedBlock B) (n-k)) :
    reverseCompl S∈lexEligible B k := by
  obtain ⟨H,⟨a,ha⟩⟩ := mem_filter.mp hS
  have E := (mem_powersetCard.mp H).2
  obtain ⟨haS,haB⟩ := mem_inter.mp ha
  refine mem_lexEligible.mpr ⟨by rw [card_reverseCompl,E]; omega,?_⟩
  intro h
  have L := h (reversedBlock_mem.mp haB)
  exact (mem_reverseCompl.mp L) (by simpa using haS)

theorem reverseCompl_restrictedLexInitial {B : Finset (Fin n)} {P : Finset (Finset (Fin n))}
    {k : ℕ} (hk : k≤n) (hP : RestrictedLexInitial B P k) :
    ColexRelativeInitial (eligibleSets univ (reversedBlock B) (n-k)) (P.image reverseCompl) := by
  refine ⟨?_ ,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact reverseCompl_mem_eligible_of_mem_lexEligible (hP.1 hy)
  · intro x hx y hy hyx
    rcases hyx.eq_or_lt with h|h
    · exact (toColex_inj.mp h).symm ▸ hx
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      have E : lexEarlier (reverseCompl y) s := lexEarlier_iff_reverseCompl_colex.mpr (by simpa using h)
      have V := hP.2 _ hs _ (reverseCompl_mem_lexEligible_of_mem_eligible hk hy) E
      exact mem_image.mpr ⟨reverseCompl y,V,reverseCompl_reverseCompl _⟩

theorem restrictedLexInitial_upperShadow_le {B : Finset (Fin n)}
    {P F : Finset (Finset (Fin n))} {k d : ℕ} (hk : k≤n)
    (hB : ∀ a∈B,∀ b,a<b → b∈B)
    (hF : F⊆lexEligible B k) (hP : RestrictedLexInitial B P k) (hCard : P.card≤F.card) :
    ((upShadow^[d]) P).card≤((upShadow^[d]) F).card := by
  have H : F.image reverseCompl⊆eligibleSets univ (reversedBlock B) (n-k) := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    exact reverseCompl_mem_eligible_of_mem_lexEligible (hF hs)
  have hc : (P.image reverseCompl).card≤(F.image reverseCompl).card := by simpa [card_image_of_injective _ (reverseCompl_injective n)] using hCard
  have C := eligibleShadowMinimum_fin n (reversedBlock B) (n-k) (reversedBlock_initial hB)
    _ H _ (reverseCompl_restrictedLexInitial hk hP) hc
  have S (Q : Finset (Finset (Fin n))) : ((upShadow^[d]) Q).card=((shadow^[d]) (Q.image reverseCompl)).card := by
    rw [← reverseCompl_upperShadow_iterate,card_image_of_injective _ (reverseCompl_injective n)]
  rw [S,S]
  cases d with
  | zero => exact hc
  | succ d =>
    have I : IsInitSeg (shadow (P.image reverseCompl)) (n-k-1) := by
      have X : EligibleColexInitial (reversedBlock B) (P.image reverseCompl) (n-k) := reverseCompl_restrictedLexInitial hk hP
      by_cases h : (reversedBlock B).Nonempty
      · have hb : n≠0 := by
          intro e
          obtain ⟨a,_⟩ := h
          have hN := a.isLt
          omega
        letI : NeZero n := ⟨hb⟩
        let z : Fin n := ⟨0,by omega⟩
        have zB : z∈reversedBlock B := by
          obtain ⟨b,hb⟩ := h
          have H' := reversedBlock_initial hB
          rcases (Fin.zero_le b : z≤b).eq_or_lt with e|e
          · have ez : z=b := e
            rwa [ez]
          · exact H'.2 b hb z (mem_univ _) e
        exact eligible_colex_initial_shadow_initial X zB (fun a => Fin.zero_le a)
      · have E : P.image reverseCompl=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro a ha
          have F := (mem_filter.mp (X.1 ha)).2
          rw [Finset.not_nonempty_iff_eq_empty.mp h,inter_empty] at F
          exact Finset.not_nonempty_empty F
        rw [E,shadow_empty]
        exact ⟨by simp,by simp⟩
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    apply Finset.iterated_kk _ C I
    intro x hx
    obtain ⟨y,hy,hyx,hc⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hx
    have Hc := (mem_powersetCard.mp (mem_filter.mp (H hy)).1).2
    omega

theorem lexEligible_image_reverseCompl {B : Finset (Fin n)} {k : ℕ} (hk : k≤n) :
    (lexEligible B k).image reverseCompl=eligibleSets univ (reversedBlock B) (n-k) := by
  ext s
  rw [mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact reverseCompl_mem_eligible_of_mem_lexEligible hx
  · intro hs
    exact ⟨reverseCompl s,reverseCompl_mem_lexEligible_of_mem_eligible hk hs,reverseCompl_reverseCompl _⟩

theorem exists_restrictedLexInitial_card (B : Finset (Fin n)) {k m : ℕ} (hk : k≤n)
    (hm : m≤(lexEligible B k).card) :
    ∃ P, RestrictedLexInitial B P k ∧ P.card=m := by
  have E := lexEligible_image_reverseCompl (B:=B) hk
  have Hm : m≤(eligibleSets univ (reversedBlock B) (n-k)).card := by
    rwa [← E,card_image_of_injective _ (reverseCompl_injective n)]
  obtain ⟨Q,hQ,hc⟩ := colexRelativeInitial_exists _ Hm
  let P := Q.image reverseCompl
  refine ⟨P,⟨?_,?_⟩,by rwa [card_image_of_injective _ (reverseCompl_injective n)]⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact reverseCompl_mem_lexEligible_of_mem_eligible hk (hQ.1 hy)
  · intro x hx y hy hyx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have H := lexEarlier_iff_reverseCompl_colex.mp hyx
    rw [reverseCompl_reverseCompl] at H
    exact mem_image.mpr ⟨reverseCompl y,hQ.2 z hz _ (reverseCompl_mem_eligible_of_mem_lexEligible hy) H.le,
      reverseCompl_reverseCompl _⟩

theorem restrictedLexInitial_subset_of_card_le {B : Finset (Fin n)}
    {P Q : Finset (Finset (Fin n))} {k : ℕ} (hk : k≤n)
    (hP : RestrictedLexInitial B P k) (hQ : RestrictedLexInitial B Q k)
    (hc : P.card≤Q.card) : P⊆Q := by
  have he : (P.image reverseCompl).card≤(Q.image reverseCompl).card := by
    simpa only [card_image_of_injective _ (reverseCompl_injective n)] using hc
  have E := colexRelativeInitial_subset_of_card_le (reverseCompl_restrictedLexInitial hk hP)
    (reverseCompl_restrictedLexInitial hk hQ) he
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_image.mp (E (mem_image_of_mem reverseCompl hx))
  exact (reverseCompl_injective n hxy) ▸ hy

#print axioms restrictedLexInitial_upperShadow_le

end HTTrees
