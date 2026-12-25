module

public import HTTrees.ConsecutiveSubsetDegrees
public import HTTrees.UniformNestedShadow

@[expose] public section

namespace HTTrees

variable {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- A nonnegative coupling with uniform marginals, and no mass
outside the specified incidence relation. -/
def IsUniformCoupling (U : Finset α) (V : Finset β)
    (R : α→β→Prop) (K : α→β→ℚ) : Prop :=
  (∀ x∈U,∀ y∈V,0≤K x y) ∧
  (∀ x∈U,∑ y∈V,K x y=1/(U.card : ℚ)) ∧
  (∀ y∈V,∑ x∈U,K x y=1/(V.card : ℚ)) ∧
  ∀ x∈U,∀ y∈V,¬R x y → K x y=0

theorem identityUniformCoupling (U : Finset α) :
    ∃ K : α→α→ℚ, IsUniformCoupling U U Eq K := by
  let K (x y : α) : ℚ := if x=y then 1/(U.card : ℚ) else 0
  refine ⟨K,?_,?_,?_,?_⟩
  · intro x hx y hy
    dsimp only [K]
    split <;> positivity
  · intro x hx
    simp [K,eq_comm (a:=x),hx]
  · intro y hy
    simp [K,hy]
  · exact fun x hx y hy h => if_neg h

theorem productUniformCoupling
    {U : Finset α} {V : Finset β} {U' : Finset γ} {V' : Finset δ}
    {R : α→β→Prop} {R' : γ→δ→Prop} {K : α→β→ℚ} {K' : γ→δ→ℚ}
    (hK : IsUniformCoupling U V R K) (hK' : IsUniformCoupling U' V' R' K') :
    IsUniformCoupling (U.product U') (V.product V')
      (fun x y => R x.1 y.1 ∧ R' x.2 y.2) (fun x y => K x.1 y.1*K' x.2 y.2) := by
  obtain ⟨n,row,col,zero⟩ := hK
  obtain ⟨n',row',col',zero'⟩ := hK'
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨a,b⟩ := Finset.mem_product.mp hx
    obtain ⟨c,d⟩ := Finset.mem_product.mp hy
    exact mul_nonneg (n _ a _ c) (n' _ b _ d)
  · intro x hx
    obtain ⟨a,b⟩ := Finset.mem_product.mp hx
    change (∑ y∈V ×ˢ V', K x.1 y.1*K' x.2 y.2)=1/((U ×ˢ U').card : ℚ)
    rw [Finset.sum_product V V' (fun y => K x.1 y.1*K' x.2 y.2),Finset.card_product,Nat.cast_mul]
    simp only [← Finset.mul_sum,row' _ b,← Finset.sum_mul,row _ a]
    rw [div_mul_div_comm,one_mul]
  · intro y hy
    obtain ⟨a,b⟩ := Finset.mem_product.mp hy
    change (∑ x∈U ×ˢ U', K x.1 y.1*K' x.2 y.2)=1/((V ×ˢ V').card : ℚ)
    rw [Finset.sum_product U U' (fun x => K x.1 y.1*K' x.2 y.2),Finset.card_product,Nat.cast_mul]
    simp only [← Finset.mul_sum,col' _ b,← Finset.sum_mul,col _ a]
    rw [div_mul_div_comm,one_mul]
  · intro x hx y hy h
    obtain ⟨a,b⟩ := Finset.mem_product.mp hx
    obtain ⟨c,d⟩ := Finset.mem_product.mp hy
    by_cases H : R x.1 y.1
    · simp [zero' _ b _ d (fun w => h ⟨H,w⟩)]
    · simp [zero _ a _ c H]

theorem consecutiveSubsetUniformCoupling (D : Finset α) {k : ℕ} (hk : k+1≤D.card) :
    ∃ K : Finset α→Finset α→ℚ,
        IsUniformCoupling (D.powersetCard k) (D.powersetCard (k+1)) (fun S T => S⊆T) K := by
  have P (j : ℕ) (hj : j≤D.card) : (D.powersetCard j).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_powersetCard]; exact Nat.choose_pos hj)
  have hU (s : Finset α) (hs : s∈D.powersetCard k) :
      ((D.powersetCard (k+1)).filter (fun t => s⊆t)).card=D.card-k := by
    obtain ⟨h,hs⟩ := Finset.mem_powersetCard.mp hs
    simpa only [hs] using count_one_element_extensions D s h
  have hV (t : Finset α) (ht : t∈D.powersetCard (k+1)) :
      ((D.powersetCard k).filter (fun s => s⊆t)).card=k+1 := by
    obtain ⟨h,ht⟩ := Finset.mem_powersetCard.mp ht
    simpa only [ht,Nat.add_sub_cancel] using count_one_element_predecessors D t h (by omega)
  obtain ⟨K,A,B,C,E⟩ := biregular_uniformCoupling _ _ (fun s t : Finset α => s⊆t)
    (P k (by omega)) (P (k+1) hk) (by omega : 0<D.card-k) hU hV
  exact ⟨K,A,B,C,fun s _ t _ h => E s t h⟩

#print axioms consecutiveSubsetUniformCoupling
#print axioms productUniformCoupling

end HTTrees
