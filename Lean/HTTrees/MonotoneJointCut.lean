module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace HTTrees

variable {I J : Type*}

/-- On a finite grid, pairwise compatibility of upper intervals with
lower intervals implies compatibility of every interval at one cut. -/
theorem exists_monotone_joint_cut (A : Finset I) (B : Finset J) (N : ℕ)
    (L : I → ℕ → Prop) (R : J → ℕ → Prop)
    (hL : ∀ i∈A,∀ {u v},u≤v → v≤N → L i u → L i v)
    (hLend : ∀ i∈A,L i N)
    (hR : ∀ j∈B,∀ {u v},u≤v → v≤N → R j v → R j u)
    (hRend : ∀ j∈B,R j 0)
    (hPair : ∀ i∈A,∀ j∈B,∃ t≤N,L i t ∧ R j t) :
    ∃ t≤N,(∀ i∈A,L i t) ∧ (∀ j∈B,R j t) := by
  classical
  by_cases hA : A.Nonempty
  · have hs (i : A) : ∃ t, t≤N ∧ L i.val t := ⟨N,le_rfl,hLend i.val i.property⟩
    let l (i : A) := Nat.find (hs i)
    have hspec (i : A) : l i≤N ∧ L i.val (l i) := Nat.find_spec (hs i)
    have hle (i : A) {u : ℕ} (h : u≤N ∧ L i.val u) : l i≤u := Nat.find_min' (hs i) h
    obtain ⟨i,hi,hMax⟩ := Finset.exists_max_image (Finset.univ : Finset A) l
      (by obtain ⟨i,h⟩ := hA; exact ⟨⟨i,h⟩,Finset.mem_univ _⟩)
    refine ⟨l i,(hspec i).1,?_,?_⟩
    · intro a ha
      let i' : A := ⟨a,ha⟩
      exact hL a ha (hMax i' (Finset.mem_univ _)) (hspec i).1 (hspec i').2
    · intro j hj
      obtain ⟨v,hv,hl,hr⟩ := hPair i.val i.property j hj
      exact hR j hj (hle i ⟨hv,hl⟩) hv hr
  · have he := Finset.not_nonempty_iff_eq_empty.mp hA
    exact ⟨0,Nat.zero_le _,by simp [he],hRend⟩

/-- On a finite grid, pairwise compatibility of upper intervals with
lower intervals implies compatibility of every interval at one cut. -/
theorem exists_monotone_joint_cut_on (A : Finset I) (B : Finset J) (N : ℕ)
    (L : I → ℕ → Prop) (R : J → ℕ → Prop) (Good : ℕ → Prop)
    (h0 : Good 0) (hN : Good N)
    (hL : ∀ i∈A,∀ {u v},u≤v → v≤N → L i u → L i v)
    (hLend : ∀ i∈A,L i N)
    (hR : ∀ j∈B,∀ {u v},u≤v → v≤N → R j v → R j u)
    (hRend : ∀ j∈B,R j 0)
    (hPair : ∀ i∈A,∀ j∈B,∃ t≤N,Good t ∧ L i t ∧ R j t) :
    ∃ t≤N,Good t ∧ (∀ i∈A,L i t) ∧ (∀ j∈B,R j t) := by
  classical
  by_cases hA : A.Nonempty
  · have hs (i : A) : ∃ t, t≤N ∧ Good t ∧ L i.val t := ⟨N,le_rfl,hN,hLend i.val i.property⟩
    let l (i : A) := Nat.find (hs i)
    have hspec (i : A) : l i≤N ∧ Good (l i) ∧ L i.val (l i) := Nat.find_spec (hs i)
    have hle (i : A) {u : ℕ} (h : u≤N ∧ Good u ∧ L i.val u) : l i≤u := Nat.find_min' (hs i) h
    obtain ⟨i,hi,hMax⟩ := Finset.exists_max_image (Finset.univ : Finset A) l
      (by obtain ⟨i,h⟩ := hA; exact ⟨⟨i,h⟩,Finset.mem_univ _⟩)
    refine ⟨l i,(hspec i).1,(hspec i).2.1,?_,?_⟩
    · intro a ha
      let i' : A := ⟨a,ha⟩
      exact hL a ha (hMax i' (Finset.mem_univ _)) (hspec i).1 (hspec i').2.2
    · intro j hj
      obtain ⟨v,hv,hgood,hl,hr⟩ := hPair i.val i.property j hj
      exact hR j hj (hle i ⟨hv,hgood,hl⟩) hv hr
  · have he := Finset.not_nonempty_iff_eq_empty.mp hA
    exact ⟨0,Nat.zero_le _,h0,by simp [he],hRend⟩

#print axioms exists_monotone_joint_cut

end HTTrees
