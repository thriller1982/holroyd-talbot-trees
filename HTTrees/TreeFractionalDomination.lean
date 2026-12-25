module

public import HTTrees.RootedPaletteGluing
public import HTTrees.RootedTreeLevels
public import HTTrees.GraphFacts
public import HTTrees.ForestReduction
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

namespace HTTrees

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def fractionalNeighbors (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (G.Adj v)

@[simp] theorem mem_fractionalNeighbors {G : SimpleGraph V} {v w : V} :
    w∈fractionalNeighbors G v ↔ G.Adj v w := by classical simp [fractionalNeighbors]

theorem tree_integer_domination_bound {G : SimpleGraph V} (hG : G.IsTree)
    (root : V) {K N : ℕ} (hm : MinRankOn G Finset.univ K) (a : V → ℕ)
    (ha : ∀ v, a v≤N) (he : ∀ v w, G.Adj v w → a v+a w≤N)
    (hd : ∀ v, N≤a v+∑ w∈fractionalNeighbors G v,a w) :
    K*N≤∑ v,a v := by
  classical
  let lv := G.dist root
  have E (v : V) (hv : 0<lv v) : ∃! u, G.Adj u v ∧ lv u+1=lv v :=
    existsUnique_lowerNeighbor hG (fun H => by subst v; simpa [lv] using hv)
  let par (v : V) : V := if hv : 0<lv v then (E v hv).exists.choose else root
  have P (v : V) (hv : 0<lv v) : G.Adj (par v) v ∧ lv (par v)+1=lv v := by
    dsimp only [par]
    rw [dif_pos hv]
    exact (E v hv).exists.choose_spec
  have uniqueP {v w : V} (hadj : G.Adj w v) (hl : lv w+1=lv v) : w=par v := by
    have hp : 0<lv v := by omega
    exact (E v hp).unique ⟨hadj,hl⟩ (P v hp)
  have hc {v w : V} : w∈paletteChildren lv par v ↔ G.Adj v w ∧ lv w=lv v+1 := by
    constructor
    · intro hw
      obtain ⟨h0,hp⟩ := (Finset.mem_filter.mp hw).2
      have hh := P w h0
      rw [hp] at hh
      exact ⟨hh.1,hh.2.symm⟩
    · rintro ⟨hadj,hl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,(uniqueP hadj hl.symm).symm⟩
  let PS (v : V) : Finset V := if lv v=0 then ∅ else {par v}
  have hdis (v : V) : Disjoint (PS v) (paletteChildren lv par v) := by
    apply Finset.disjoint_left.mpr
    intro w hw hcw
    have hl := (hc.mp hcw).2
    by_cases h : lv v=0
    · simp [PS,h] at hw
    · have hp : w=par v := by simpa [PS,h] using hw
      have H := (P v (by omega)).2
      rw [hp] at hl
      omega
  have HN (v : V) : fractionalNeighbors G v=PS v∪paletteChildren lv par v := by
    ext w
    rw [mem_fractionalNeighbors,Finset.mem_union,hc]
    constructor
    · intro hw
      rcases hG.dist_eq_dist_add_one_of_adj root hw with H|H
      · have hv0 : lv v≠0 := by change lv v=lv w+1 at H; omega
        left
        simp [PS,hv0,uniqueP hw.symm (by simpa [lv,eq_comm] using H)]
      · exact Or.inr ⟨hw,H⟩
    · rintro (hw|⟨hw,_⟩)
      · by_cases h : lv v=0
        · simp [PS,h] at hw
        · have hp : w=par v := by simpa [PS,h] using hw
          rw [hp]
          exact (P v (by omega)).1.symm
      · exact hw
  obtain ⟨C,hC,hEdge,hDom⟩ := rooted_palette_gluing lv par (fun v hv => (P v hv).2)
    (Finset.univ : Finset (Fin N)) a (by simpa) (by
      intro v hv
      simpa using he v (par v) (P v hv).1.symm)
    (by
      intro v
      have H := hd v
      rw [HN,Finset.sum_union (hdis v)] at H
      simp only [Finset.card_univ,Fintype.card_fin]
      by_cases h : lv v=0 <;> simpa [PS,h,add_assoc] using H)
  let A (x : Fin N) : Finset V := Finset.univ.filter fun v => x∈C v
  have hA (x : Fin N) : MaximalIn G Finset.univ (A x) := by
    refine ⟨Finset.subset_univ _,?_,?_⟩
    · intro v hv w hw _ he
      have hv' := (Finset.mem_filter.mp hv).2
      have hw' := (Finset.mem_filter.mp hw).2
      rcases hG.dist_eq_dist_add_one_of_adj root he with H|H
      · have hv0 : 0<lv v := by dsimp only [lv]; omega
        have E := uniqueP he.symm (by simpa [lv,eq_comm] using H)
        exact Finset.disjoint_left.mp (hEdge v hv0) hv' (E ▸ hw')
      · have hw0 : 0<lv w := by dsimp only [lv]; omega
        have E := uniqueP he (by simpa [lv,eq_comm] using H)
        exact Finset.disjoint_left.mp (hEdge w hw0) hw' (E ▸ hv')
    · intro v _ hv
      rcases hDom v x (Finset.mem_univ _) with hv'|⟨hp,hx⟩|⟨w,hw,hx⟩
      · exact (hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv'⟩)).elim
      · exact ⟨par v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,(P v hp).1.symm⟩
      · exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,(hc.mp hw).1⟩
  have Csum : ∑ x : Fin N,(A x).card = ∑ v,a v := by
    calc
      _ = ∑ x : Fin N,∑ v : V, if x∈C v then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp only [A]
        rw [Finset.card_filter]
      _ = ∑ v : V,∑ x : Fin N, if x∈C v then 1 else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        rw [← Finset.card_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,(hC v).2]
  have L := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin N))) (f:=fun _ => K)
    (g:=fun x => (A x).card) (fun x _ => hm _ (hA x))
  rw [Csum] at L
  simpa [mul_comm] using L

/-- The nonnegative rational star constraints have the true minimum
maximal-independent-set bound on every finite tree. -/
theorem tree_fractional_domination_bound {G : SimpleGraph V} (hG : G.IsTree)
    (root : V) {K : ℕ} (hm : MinRankOn G Finset.univ K) (p : V → ℚ)
    (hp0 : ∀ v, 0≤p v) (hp1 : ∀ v, p v≤1)
    (he : ∀ v w, G.Adj v w → p v+p w≤1)
    (hd : ∀ v, 1≤p v+∑ w∈fractionalNeighbors G v,p w) :
    (K : ℚ)≤∑ v,p v := by
  let N := ∏ v : V,(p v).den
  have hN : 0<N := Finset.prod_pos (fun v _ => (p v).pos)
  have hNq : (0 : ℚ)<N := by exact_mod_cast hN
  let a (v : V) := (p v).num.toNat*(N/(p v).den)
  have castA (v : V) : (a v : ℚ)=(N : ℚ)*p v := by
    have hdiv : (p v).den∣N := Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
    have h := Nat.div_mul_cancel hdiv
    have h' : ((N/(p v).den : ℕ) : ℚ)*((p v).den : ℚ)=N := by exact_mod_cast h
    have hden : ((p v).den : ℚ)≠0 := by exact_mod_cast (p v).den_nz
    have hnum : 0≤(p v).num := Rat.num_nonneg.mpr (hp0 v)
    have hnt : (((p v).num.toNat : ℕ) : ℚ)=((p v).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum
    change (((p v).num.toNat*(N/(p v).den) : ℕ) : ℚ)=(N : ℚ)*p v
    rw [Nat.cast_mul,hnt]
    conv_rhs => rw [← (p v).num_div_den]
    rw [← h']
    rw [mul_assoc,mul_comm ((p v).den : ℚ),div_mul_cancel₀ _ hden,mul_comm]
  have hSum (D : Finset V) : ((∑ v∈D,a v : ℕ) : ℚ)=(N : ℚ)*(∑ v∈D,p v) := by
    rw [Nat.cast_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => castA v)
  have hInt := tree_integer_domination_bound hG root hm a
    (by
      intro v
      have H := mul_le_mul_of_nonneg_left (hp1 v) hNq.le
      rw [← castA v,mul_one] at H
      exact_mod_cast H)
    (by
      intro v w hvw
      have H := mul_le_mul_of_nonneg_left (he v w hvw) hNq.le
      rw [mul_add,mul_one,← castA v,← castA w] at H
      exact_mod_cast H)
    (by
      intro v
      have H := mul_le_mul_of_nonneg_left (hd v) hNq.le
      rw [mul_add,mul_one,← castA v,← hSum] at H
      exact_mod_cast H)
  have H : ((K*N : ℕ) : ℚ)≤((∑ v,a v : ℕ) : ℚ) := by exact_mod_cast hInt
  rw [Nat.cast_mul,hSum,mul_comm (K : ℚ)] at H
  exact (mul_le_mul_iff_right₀ hNq).mp H

#print axioms tree_integer_domination_bound
#print axioms tree_fractional_domination_bound

end HTTrees
