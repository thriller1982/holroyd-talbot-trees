module

public import HTTrees.C1SupportStructure
public import HTTrees.C1NormalizedMoments

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

private theorem c1_adjusted_E_bound {d e R : ℚ} (hR : 0<R) :
    e≤R*max d (e/R) := by
  have K := (div_le_iff₀ hR).mp (le_max_right d (e/R))
  rwa [mul_comm] at K

theorem c1_deficiency_C16 {G : SimpleGraph V} (hG : G.IsTree)
    {r : ℕ} (hr : 0<r) (hm : MinRankOn G Finset.univ (2*r))
    (hP : 0<c1P G r) {R m : ℚ} (hR : 0<R) (hm0 : 0<m)
    {v j : V} (hj : G.Adj v j) :
    let A (u : V) := max (c1D G r u) (c1E G r u/R)
    let b (u : V) := min (A u) m
    m≤A j →
    (∑ u∈clipClosed G v,b u)<2*m →
    b v<m ∧ c1T G r<b v+c1E G r j+R*(m-b v) := by
  let A (u : V) := max (c1D G r u) (c1E G r u/R)
  let b (u : V) := min (A u) m
  let N := fractionalNeighbors G v
  let Z := N.erase j
  change m≤A j → (∑ u∈clipClosed G v,b u)<2*m → _
  intro hAj hsum
  have hbj : b j=m := min_eq_right hAj
  have hm' : IsAdmissible G Finset.univ (2*(r : ℤ)) := by
    intro S h
    exact (show (2*(r : ℤ)).toNat=2*r by omega).symm ▸ hm S h
  have hNN (u : V) : 0≤b u := le_min
    ((div_nonneg (vertexMomentL_coeffNN hG.isAcyclic (Finset.mem_univ u) hr hm' coeffNN_X)
      hP.le).trans (le_max_left _ _)) hm0.le
  have hJ : j∈N := mem_fractionalNeighbors.mpr hj
  have hV : v∉N := fun h => (mem_fractionalNeighbors.mp h).ne rfl
  have sB : ∑ u∈N,b u=∑ u∈Z,b u+b j := (Finset.sum_erase_add N b hJ).symm
  have E : b v+∑ u∈Z,b u<m := by
    rw [clipClosed,Finset.sum_insert hV] at hsum
    change b v+∑ u∈N,b u<2*m at hsum
    rw [sB,hbj] at hsum
    linarith
  have hZ : 0≤∑ u∈Z,b u := Finset.sum_nonneg fun u _ => hNN u
  have bv : b v<m := by linarith only [E,hZ]
  have clipPlain (u : V) (hu : b u<m) : b u=A u := min_eq_left (le_of_not_ge (fun h => (ne_of_lt hu) (min_eq_right h)))
  have dV : c1D G r v≤b v := by rw [clipPlain v bv]; exact le_max_left _ _
  have P (u : V) (hu : u∈Z) : c1E G r u≤R*b u := by
    have H := Finset.single_le_sum (f:=b) (s:=Z) (fun u _ => hNN u) hu
    have L : b u<m := by linarith only [E,H,hNN v]
    rw [clipPlain u L]
    exact c1_adjusted_E_bound hR
  have H := Finset.sum_le_sum (s:=Z) (fun u hu => P u hu)
  rw [← Finset.mul_sum] at H
  have K := (c1_normalized_C5 hG hr hm hP v).2
  rw [← Finset.sum_erase_add N (c1E G r) hJ] at K
  have U := mul_lt_mul_of_pos_left (show ∑ u∈Z,b u<m-b v by linarith only [E]) hR
  have L : c1T G r<b v+c1E G r j+R*(m-b v) := by linarith only [dV,H,K,U]
  exact ⟨bv,L⟩

theorem c1_normalized_support_hit {G : SimpleGraph V} (hG : G.IsTree)
    {v : V} {r : ℕ} (hr : 3≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (hP : 0<c1P G r) (S : Finset V) {Δ : ℚ}
    (hS : ∀ w∈S, G.Adj v w ∧ (∃ y : V, LeafAt G y w ∧ y≠v) ∧ Δ≤c1D G r w) :
    c1Sigma G r v≤1-3*(1-(2/3 : ℚ)^S.card)*Δ := by
  have E := tree_neighbor_support_moment_lower hG hr hm S (Δ*c1P G r)
    (fun w hw => ⟨(hS w hw).1,(hS w hw).2.1,(le_div_iff₀ hP).mp (hS w hw).2.2⟩)
  have e : c1Sigma G r v*c1P G r=vertexMomentL G Finset.univ v r 1 := div_mul_cancel₀ _ (ne_of_gt hP)
  have K : (3*(1-(2/3 : ℚ)^S.card)*Δ)*c1P G r≤(1-c1Sigma G r v)*c1P G r := by
    rw [mul_assoc,sub_mul,one_mul,e]
    exact E
  have L := (mul_le_mul_iff_left₀ hP).mp K
  linarith only [L]

theorem c1_normalized_support_plus_hit {G : SimpleGraph V} (hG : G.IsTree)
    {v x : V} {r : ℕ} (hr : 3≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (hP : 0<c1P G r) (S : Finset V) (hx : G.Adj v x) (hxS : x∉S) {Δ : ℚ}
    (hS : ∀ w∈S, G.Adj v w ∧ (∃ y : V, LeafAt G y w ∧ y≠v) ∧ Δ≤c1D G r w) :
    c1Sigma G r v≤1-(3*(1-(2/3 : ℚ)^S.card)*Δ+(2/3 : ℚ)^S.card*c1D G r x) := by
  have E := tree_neighbor_support_plus_moment_lower hG hr hm S (Δ*c1P G r) hx hxS
    (fun w hw => ⟨(hS w hw).1,(hS w hw).2.1,(le_div_iff₀ hP).mp (hS w hw).2.2⟩)
  have e₁ : c1Sigma G r v*c1P G r=vertexMomentL G Finset.univ v r 1 := div_mul_cancel₀ _ (ne_of_gt hP)
  have e₂ : c1D G r x*c1P G r=vertexMomentL G Finset.univ x r X := div_mul_cancel₀ _ (ne_of_gt hP)
  have K : (3*(1-(2/3 : ℚ)^S.card)*Δ+(2/3 : ℚ)^S.card*c1D G r x)*c1P G r≤(1-c1Sigma G r v)*c1P G r := by
    rw [add_mul,mul_assoc (3*(1-(2/3 : ℚ)^S.card)),mul_assoc ((2/3 : ℚ)^S.card),sub_mul,one_mul,e₁,e₂]
    exact E
  have L := (mul_le_mul_iff_left₀ hP).mp K
  linarith only [L]

#print axioms c1_deficiency_C16
#print axioms c1_normalized_support_hit
#print axioms c1_normalized_support_plus_hit

end HTTrees.Exterior
