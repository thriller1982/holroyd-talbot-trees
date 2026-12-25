module

public import HTTrees.C1SupportRestrictions
public import HTTrees.C1RootAdapters

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

noncomputable def c1SupportNeighbors (G : SimpleGraph V) (v : V) : Finset V :=
  fractionalNeighbors G v ∩ supportVertices G

theorem c1_support_not_leaf {G : SimpleGraph V} (hG : G.IsTree)
    (hn : 3≤Fintype.card V) {v w : V} (hv : v∈supportVertices G) :
    ¬LeafAt G v w := by
  intro h
  obtain ⟨y,hy⟩ := mem_supportVertices.mp hv
  have E := h.2 y hy.1.symm
  subst y
  exact leafAt_not_reciprocal hG.connected hn h hy

def c1LocalSupportTest (r k b : ℕ) (H E Δ t : ℚ) : ℚ :=
  (1+1/H)*Δ+c1LeafFactorSum r (k-1)*max Δ (t-E*Δ)+
    c1LeafFactor r (k-1)*(3*(1-(2/3 : ℚ)^b)*Δ)

/-- This is the graph-side interface for the C9/C10 arithmetic
checks: once the scalar tests exclude the indicated cases, the
three support restrictions follow by descending leaf count. -/
theorem c1_support_structure_of_tests {G : SimpleGraph V} (hG : G.IsTree)
    (hn : 3≤Fintype.card V) {r : ℕ} (hr : 4≤r)
    (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) {Δ H₀ E₀ : ℚ}
    (H E : ℕ → ℕ → ℚ)
    (hΔ : ∀ v∈supportVertices G, Δ≤c1D G r v)
    (h₀ : 0<H₀) (h₀M : 0≤1+1/H₀-c1LeafFactorSum r 3*E₀)
    (hRat₀ : ∀ v∈supportVertices G,
      c1D G r v≤H₀*c1Sigma G r v ∧ c1E G r v≤E₀*c1D G r v)
    (hNum₉ : 1<(1+1/H₀)*Δ+c1LeafFactorSum r 3*(c1T G r-E₀*Δ))
    (hRat : ∀ k v, 1≤k → k≤3 → v∈supportVertices G →
      (leavesAt G Finset.univ v).card=k →
      (∀ w∈c1SupportNeighbors G v,(leavesAt G Finset.univ w).card≤k) →
      let b := min 14 (c1SupportNeighbors G v).card
      0<H k b ∧ 0≤1+1/H k b-c1LeafFactorSum r (k-1)*E k b ∧
        c1D G r v≤H k b*c1Sigma G r v ∧ c1E G r v≤E k b*c1D G r v)
    (hNum₁₀ : ∀ k b, b≤14 → (k=3 ∨ (k=2 ∧ 1≤b) ∨ (k=1 ∧ 3≤b)) →
      1<c1LocalSupportTest r k b (H k b) (E k b) Δ (c1T G r)) :
    (∀ v∈supportVertices G,(leavesAt G Finset.univ v).card≤2) ∧
    (∀ v∈supportVertices G,(leavesAt G Finset.univ v).card=2 → (c1SupportNeighbors G v).card=0) ∧
    (∀ v∈supportVertices G,(leavesAt G Finset.univ v).card=1 → (c1SupportNeighbors G v).card≤2) := by
  classical
  have cap3 (v : V) (hv : v∈supportVertices G) : (leavesAt G Finset.univ v).card≤3 := by
    by_contra! h
    obtain ⟨y,hy⟩ := mem_supportVertices.mp hv
    have hy' : y∈leavesAt G Finset.univ v := mem_leavesAt.mpr ⟨Finset.mem_univ _,hy.1,fun u _ => hy.2 u⟩
    obtain ⟨L,hL,hcard⟩ := Finset.exists_subset_card_eq (s:=(leavesAt G Finset.univ v).erase y)
      (n:=3) (by rw [Finset.card_erase_of_mem hy']; omega)
    have hData (w : V) (hw : w∈L) : LeafAt G w v := by
      obtain ⟨_,ha,hU⟩ := mem_leavesAt.mp (Finset.mem_erase.mp (hL hw)).2
      exact ⟨ha,fun z hz => hU z (Finset.mem_univ _) hz⟩
    have K := c1_support_local_C9 hG hy (by omega) hm L (fun h => (Finset.mem_erase.mp (hL h)).1 rfl)
      hcard.le hData h₀ (hRat₀ v hv).1 (hRat₀ v hv).2 (hΔ v hv) (show 0≤1+1/H₀-c1LeafFactorSum r L.card*E₀ by rw [hcard]; exact h₀M)
    rw [hcard] at K
    exact (not_lt_of_ge K) hNum₉
  have bad (k : ℕ) (v : V) (hv : v∈supportVertices G) (hk₁ : 1≤k) (hk₃ : k≤3)
      (hk : (leavesAt G Finset.univ v).card=k)
      (hCaps : ∀ w∈c1SupportNeighbors G v,(leavesAt G Finset.univ w).card≤k)
      (hBad : k=3 ∨ (k=2 ∧ 1≤(c1SupportNeighbors G v).card) ∨
        (k=1 ∧ 3≤(c1SupportNeighbors G v).card)) : False := by
    let b := min 14 (c1SupportNeighbors G v).card
    obtain ⟨B,hB,hBcard⟩ := Finset.exists_subset_card_eq (s:=c1SupportNeighbors G v)
      (n:=b) (min_le_right _ _)
    obtain ⟨y,hy⟩ := mem_supportVertices.mp hv
    have hy' : y∈leavesAt G Finset.univ v := mem_leavesAt.mpr ⟨Finset.mem_univ _,hy.1,fun u _ => hy.2 u⟩
    let L := (leavesAt G Finset.univ v).erase y
    have hLC : L.card=k-1 := by rw [Finset.card_erase_of_mem hy',hk]
    have hL (w : V) (hw : w∈L) : LeafAt G w v := by
      obtain ⟨_,ha,hU⟩ := mem_leavesAt.mp (Finset.mem_erase.mp hw).2
      exact ⟨ha,fun z hz => hU z (Finset.mem_univ _) hz⟩
    have yes (u : V) (hu : u∈B) := Finset.mem_inter.mp (hB hu)
    have hData (u : V) (hu : u∈B) :
        G.Adj v u ∧ (∃ z : V, LeafAt G z u ∧ z ≠ v) ∧ Δ≤c1D G r u := by
      obtain ⟨z,hz⟩ := mem_supportVertices.mp (yes u hu).2
      exact ⟨mem_fractionalNeighbors.mp (yes u hu).1,
        ⟨z,hz,fun h => c1_support_not_leaf hG hn hv (h ▸ hz)⟩,hΔ u (yes u hu).2⟩
    have D : Disjoint L B := Finset.disjoint_left.mpr
      fun u hu huv => c1_support_not_leaf hG hn (yes u huv).2 (hL u hu)
    have Rat := hRat k v hk₁ hk₃ hv hk hCaps
    have Num := hNum₁₀ k b (min_le_left _ _) (by
      rcases hBad with h|⟨h,hc⟩|⟨h,hc⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h,le_min (by decide) hc⟩)
      · exact Or.inr (Or.inr ⟨h,le_min (by decide) hc⟩))
    have R : 0≤1+1/H k b-c1LeafFactorSum r L.card*E k b := by rw [hLC]; exact Rat.2.1
    have K := c1_support_local_C10 hG hy (by omega) hm L B (by simp [L])
      (fun h => c1_support_not_leaf hG hn (yes y h).2 hy) D (by omega)
      hL hData Rat.1 Rat.2.2.1 Rat.2.2.2 (hΔ v hv) R
    rw [hLC,hBcard] at K
    exact (not_lt_of_ge K) Num
  have two (v : V) (hv : v∈supportVertices G) : (leavesAt G Finset.univ v).card≤2 := by
    by_contra! h
    have E : (leavesAt G Finset.univ v).card=3 := by have := cap3 v hv; omega
    exact bad 3 v hv (by omega) (by omega) E (fun w hw => cap3 w (Finset.mem_inter.mp hw).2) (Or.inl rfl)
  have noB (v : V) (hv : v∈supportVertices G) (hk : (leavesAt G Finset.univ v).card=2) :
      (c1SupportNeighbors G v).card=0 := by
    by_contra! h
    exact bad 2 v hv (by omega) (by omega) hk (fun w hw => two w (Finset.mem_inter.mp hw).2)
      (Or.inr (Or.inl ⟨rfl,by omega⟩))
  refine ⟨two,noB,?_⟩
  intro v hv hk
  by_contra! h
  have one (u : V) (hu : u∈c1SupportNeighbors G v) : (leavesAt G Finset.univ u).card≤1 := by
    obtain ⟨hua,hus⟩ := Finset.mem_inter.mp hu
    by_contra! H
    have E : (leavesAt G Finset.univ u).card=2 := by have := two u hus; omega
    have M : v∈c1SupportNeighbors G u := Finset.mem_inter.mpr
      ⟨mem_fractionalNeighbors.mpr (mem_fractionalNeighbors.mp hua).symm,hv⟩
    rw [Finset.card_eq_zero.mp (noB u hus E)] at M
    exact Finset.notMem_empty v M
  exact bad 1 v hv (by omega) (by omega) hk one (Or.inr (Or.inr ⟨rfl,by omega⟩))

#print axioms c1_support_structure_of_tests

end HTTrees.Exterior
