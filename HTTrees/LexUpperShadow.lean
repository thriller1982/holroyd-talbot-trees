module

public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.Data.Fin.Rev

@[expose] public section

namespace HTTrees

open Finset
open Finset.Colex

variable {n : ℕ}

def lexEarlier (A B : Finset (Fin n)) : Prop :=
  ∃ x ∈ A, x ∉ B ∧ ∀ y ∈ B, y ∉ A → x < y

def LexInitial (P : Finset (Finset (Fin n))) (r : ℕ) : Prop :=
  (P : Set (Finset (Fin n))).Sized r ∧
    ∀ A ∈ P, ∀ B, B.card = r → lexEarlier B A → B ∈ P

def reverseCompl (A : Finset (Fin n)) : Finset (Fin n) :=
  (A.map (Fin.revPerm (n:=n)).toEmbedding)ᶜ

@[simp] theorem mem_reverseCompl {A : Finset (Fin n)} {x : Fin n} :
    x ∈ reverseCompl A ↔ Fin.rev x ∉ A := by
  classical
  rw [reverseCompl,Finset.mem_compl,Finset.mem_map]
  constructor
  · intro hn h
    exact hn ⟨x.rev,h,Fin.rev_rev _⟩
  · rintro hn ⟨y,hy,H⟩
    change y.rev = x at H
    exact hn (by rw [← H,Fin.rev_rev]; exact hy)

@[simp] theorem reverseCompl_reverseCompl (A : Finset (Fin n)) :
    reverseCompl (reverseCompl A) = A := by
  classical
  ext x
  simp

theorem reverseCompl_injective (n : ℕ) :
    Function.Injective (reverseCompl (n:=n)) := Function.Involutive.injective reverseCompl_reverseCompl

@[simp] theorem card_reverseCompl (A : Finset (Fin n)) :
    (reverseCompl A).card = n-A.card := by
  simp [reverseCompl,Finset.card_compl]

theorem reverseCompl_superset_iff {A B : Finset (Fin n)} :
    reverseCompl B ⊆ reverseCompl A ↔ A ⊆ B := by
  constructor
  · intro h x hA
    by_contra hn
    have H : x.rev ∈ reverseCompl A := h (by simpa using hn)
    exact (by simpa using H : x ∉ A) hA
  · intro h x hx
    rw [mem_reverseCompl] at hx ⊢
    exact fun hA => hx (h hA)

theorem lexEarlier_iff_reverseCompl_colex {A B : Finset (Fin n)} :
    lexEarlier A B ↔ toColex (reverseCompl A) < toColex (reverseCompl B) := by
  classical
  rw [Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt]
  constructor
  · rintro ⟨x,hx,hn,H⟩
    refine ⟨x.rev,by simpa using hn,by simpa using hx,?_⟩
    intro z hz hzn
    have hzA : z.rev ∉ A := mem_reverseCompl.mp hz
    have hzB : z.rev ∈ B := by simpa using hzn
    have H' := H z.rev hzB hzA
    exact Fin.rev_lt_rev.mp (by simpa using H')
  · rintro ⟨x,hx,hn,H⟩
    refine ⟨x.rev,by simpa using hn,by simpa using hx,?_⟩
    intro z hz hzn
    have H' := H z.rev (by simpa using hzn) (by simpa using hz)
    exact Fin.rev_lt_rev.mp (show z.rev < x.rev.rev by simpa using H')

/-- Reversal and complementation take the containing q-sets to
the lower shadow at the complementary rank. -/
theorem reverseCompl_upperShadow_iterate (P : Finset (Finset (Fin n))) (d : ℕ) :
    ((Finset.upShadow^[d]) P).image reverseCompl =
      (Finset.shadow^[d]) (P.image reverseCompl) := by
  classical
  ext S
  rw [Finset.mem_image,Finset.mem_shadow_iterate_iff_exists_mem_card_add]
  constructor
  · rintro ⟨T,hT,rfl⟩
    obtain ⟨A,hA,hAT,hEq⟩ := Finset.mem_upShadow_iff_exists_mem_card_add.mp hT
    refine ⟨reverseCompl A,Finset.mem_image.mpr ⟨A,hA,rfl⟩,reverseCompl_superset_iff.mpr hAT,?_⟩
    simp only [card_reverseCompl]
    have H := Finset.card_le_univ T
    simp only [Fintype.card_fin] at H
    omega
  · rintro ⟨S',hS',hle,hEq⟩
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hS'
    let T := reverseCompl S
    have hT : A ⊆ T := reverseCompl_superset_iff.mp
      (show reverseCompl T ⊆ reverseCompl A by simpa [T] using hle)
    have hAn := Finset.card_le_univ A
    have hSn := Finset.card_le_univ S
    simp only [Fintype.card_fin] at hAn hSn
    refine ⟨T,Finset.mem_upShadow_iff_exists_mem_card_add.mpr ⟨A,hA,hT,?_⟩,by simp [T]⟩
    rw [card_reverseCompl] at hEq
    change A.card+d=(reverseCompl S).card
    rw [card_reverseCompl]
    omega

/-- Upper-shadow comparison for initial lex segments, via the
Kruskal--Katona theorem on the complementary colex families. -/
theorem lex_initial_upperShadow_le {P Q : Finset (Finset (Fin n))} {r : ℕ}
    (hP : (P : Set (Finset (Fin n))).Sized r) (hQ : LexInitial Q r)
    (hcard : Q.card ≤ P.card) (d : ℕ) :
    ((Finset.upShadow^[d]) Q).card ≤ ((Finset.upShadow^[d]) P).card := by
  classical
  have H (F : Finset (Finset (Fin n))) (hF : (F : Set (Finset (Fin n))).Sized r) :
      (F.image reverseCompl : Set (Finset (Fin n))).Sized (n-r) := by
    intro A hA
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
    rw [card_reverseCompl,hF hB]
  have hC : IsInitSeg (Q.image reverseCompl) (n-r) := by
    refine ⟨H Q hQ.1,?_⟩
    intro S T hS ht
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hS
    let B := reverseCompl T
    have hB : B.card=r := by
      have hA' := Finset.card_le_univ A
      rw [hQ.1 hA,Fintype.card_fin] at hA'
      dsimp [B]
      rw [card_reverseCompl,ht.2]
      omega
    have he : lexEarlier B A := lexEarlier_iff_reverseCompl_colex.mpr (by simpa [B] using ht.1)
    exact Finset.mem_image.mpr ⟨B,hQ.2 A hA B hB he,by simp [B]⟩
  have Hcard : (Q.image reverseCompl).card ≤ (P.image reverseCompl).card := by
    simpa only [Finset.card_image_of_injective _ (reverseCompl_injective n)] using hcard
  have hKK := Finset.iterated_kk (k:=d) (H P hP) Hcard hC
  rw [← reverseCompl_upperShadow_iterate,← reverseCompl_upperShadow_iterate,
    Finset.card_image_of_injective _ (reverseCompl_injective n),
    Finset.card_image_of_injective _ (reverseCompl_injective n)] at hKK
  exact hKK

#print axioms lexEarlier_iff_reverseCompl_colex
#print axioms lex_initial_upperShadow_le

end HTTrees
