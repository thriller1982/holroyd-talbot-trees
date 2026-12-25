module

public import HTTrees.EligibleCountCoupling
public import HTTrees.FiberUniformCoupling
public import HTTrees.ConsecutiveSubsetCouplings

@[expose] public section

namespace HTTrees

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def eligiblePairs (B : Finset α) (C : Finset β) (s : ℕ) : Finset (Finset α × Finset β) :=
  (B.powerset ×ˢ C.powerset).filter (fun x => 0<x.1.card ∧ x.1.card+x.2.card=s)

def eligiblePairProfile (B : Finset α) (C : Finset β) (s i : ℕ) :
    Finset (Finset α × Finset β) :=
  (eligiblePairs B C s).filter (fun x => x.1.card=i)

theorem mem_eligiblePairs {B : Finset α} {C : Finset β} {s : ℕ} {x : Finset α × Finset β} :
    x∈eligiblePairs B C s ↔ x.1⊆B ∧ x.2⊆C ∧ 0<x.1.card ∧ x.1.card+x.2.card=s := by
  simp only [eligiblePairs,Finset.mem_filter,Finset.mem_product,Finset.mem_powerset]
  tauto

theorem eligiblePairProfile_product {B : Finset α} {C : Finset β} {s i : ℕ}
    (hi : 0<i ∧ i≤s) :
    eligiblePairProfile B C s i=((B.powersetCard i) ×ˢ (C.powersetCard (s-i))) := by
  ext x
  simp only [eligiblePairProfile,Finset.mem_filter,mem_eligiblePairs,Finset.mem_product,Finset.mem_powersetCard]
  exact ⟨fun ⟨⟨a,b,c,h⟩,e⟩ => ⟨⟨a,e⟩,⟨b,by omega⟩⟩,
    fun ⟨⟨a,e⟩,⟨b,h⟩⟩ => ⟨⟨a,b,by omega,by omega⟩,e⟩⟩

theorem eligiblePairProfile_empty {B : Finset α} {C : Finset β} {s i : ℕ} (hi : ¬(0<i ∧ i≤s)) :
    eligiblePairProfile B C s i=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨u,e⟩ := Finset.mem_filter.mp hx
  obtain ⟨a,b,c,d⟩ := mem_eligiblePairs.mp u
  exact hi (by omega)

theorem eligiblePairProfile_card (B : Finset α) (C : Finset β) (s i : ℕ) :
    ((eligiblePairProfile B C s i).card : ℚ)=eligibleCountWeight B.card C.card s i := by
  unfold eligibleCountWeight
  split
  · rename_i h
    rw [eligiblePairProfile_product h,Finset.card_product,Finset.card_powersetCard,Finset.card_powersetCard,Nat.cast_mul]
  · rename_i h
    rw [eligiblePairProfile_empty h,Finset.card_empty,Nat.cast_zero]

theorem eligiblePairs_card_eq_cumulative (B : Finset α) (C : Finset β) {s N : ℕ} (hN : s<N) :
    ((eligiblePairs B C s).card : ℚ)=lowerCumulative (eligibleCountWeight B.card C.card s) N := by
  have H (x : Finset α × Finset β) (hx : x∈eligiblePairs B C s) : x.1.card∈Finset.range N := by
    have hh := (mem_eligiblePairs.mp hx).2.2.2
    exact Finset.mem_range.mpr (by omega)
  have E := Finset.sum_fiberwise_of_maps_to H (fun _ => (1:ℚ))
  simp only [Finset.sum_const,nsmul_one] at E
  unfold lowerCumulative
  rw [← E]
  exact Finset.sum_congr rfl fun _ _ => eligiblePairProfile_card _ _ _ _

theorem eligible_pair_local_coupling (B : Finset α) (C : Finset β) {s i j : ℕ}
    (hi : (eligiblePairProfile B C s i).Nonempty)
    (hj : (eligiblePairProfile B C (s+1) j).Nonempty)
    (hij : i≤j ∧ j≤i+1) :
    ∃ K, IsUniformCoupling (eligiblePairProfile B C s i) (eligiblePairProfile B C (s+1) j)
      (fun x y => x.1⊆y.1 ∧ x.2⊆y.2) K := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy⟩ := hj
  obtain ⟨xS',xi⟩ := Finset.mem_filter.mp hx
  obtain ⟨yS',yj⟩ := Finset.mem_filter.mp hy
  obtain ⟨xB,xC,x0,xS⟩ := mem_eligiblePairs.mp xS'
  obtain ⟨yB,yC,y0,yS⟩ := mem_eligiblePairs.mp yS' 
  rw [eligiblePairProfile_product (by omega : 0<i ∧ i≤s),
      eligiblePairProfile_product (by omega : 0<j ∧ j≤s+1)]
  rcases (show j=i ∨ j=i+1 by omega) with rfl|e
  · have E : s+1-j=(s-j)+1 := by omega
    rw [E]
    obtain ⟨K,hK⟩ := identityUniformCoupling (B.powersetCard j)
    obtain ⟨L,hL⟩ := consecutiveSubsetUniformCoupling C
      (show (s-j)+1≤C.card from (by omega : (s-j)+1=y.2.card).trans_le (Finset.card_le_card yC))
    obtain ⟨a,b,c,f⟩ := productUniformCoupling hK hL
    exact ⟨_,a,b,c,fun u hu v hv h => f u hu v hv (fun q => h ⟨q.1.le,q.2⟩)⟩
  · rw [e]
    rw [show s+1-(i+1)=s-i by omega]
    obtain ⟨K,hK⟩ := consecutiveSubsetUniformCoupling B (show i+1≤B.card from (by omega : i+1=y.1.card).trans_le (Finset.card_le_card yB))
    obtain ⟨L,hL⟩ := identityUniformCoupling (C.powersetCard (s-i))
    obtain ⟨a,b,c,f⟩ := productUniformCoupling hK hL
    exact ⟨_,a,b,c,fun u hu v hv h => f u hu v hv (fun q => h ⟨q.1,q.2.le⟩)⟩

theorem eligible_pair_uniform_coupling (B : Finset α) (C : Finset β) {s : ℕ}
    (hu : (eligiblePairs B C s).Nonempty) (hv : (eligiblePairs B C (s+1)).Nonempty) :
    ∃ K, IsUniformCoupling (eligiblePairs B C s) (eligiblePairs B C (s+1))
      (fun x y => x.1⊆y.1 ∧ x.2⊆y.2) K := by
  let U := eligiblePairs B C s
  let V := eligiblePairs B C (s+1)
  let N := s+2
  let I := Finset.range N
  let f (z : Finset α × Finset β) := z.1.card
  let A := eligibleCountWeight B.card C.card s
  let A' := eligibleCountWeight B.card C.card (s+1)
  let p (i : ℕ) := A i/lowerCumulative A N
  let q (j : ℕ) := A' j/lowerCumulative A' N
  let M := quantileCoupling p q
  have huE : (U.card : ℚ)=lowerCumulative A N := eligiblePairs_card_eq_cumulative B C (by omega)
  have hvE : (V.card : ℚ)=lowerCumulative A' N := eligiblePairs_card_eq_cumulative B C (by omega)
  have hP : 0<lowerCumulative A N := huE ▸ (by exact_mod_cast Finset.card_pos.mpr hu)
  have hQ : 0<lowerCumulative A' N := hvE ▸ (by exact_mod_cast Finset.card_pos.mpr hv)
  obtain ⟨row,col,band⟩ := eligible_count_quantile_coupling B.card C.card s N le_rfl hP hQ
  have nf (i j : ℕ) : 0≤M i j := intervalIntersectionMass_nonneg _ _ _ _
  have Ru (i : ℕ) (hi : i∈I) :
      ∑ j∈I,M i j=((U.filter (fun x => f x=i)).card : ℚ)/U.card := by
    rw [show (∑ j∈I,M i j)=p i from row i (Finset.mem_range.mp hi)]
    rw [show ((U.filter (fun x => f x=i)).card : ℚ)=A i from eligiblePairProfile_card B C s i,huE]
  have Rv (j : ℕ) (hj : j∈I) :
      ∑ i∈I,M i j=((V.filter (fun x => f x=j)).card : ℚ)/V.card := by
    rw [show (∑ i∈I,M i j)=q j from col j (Finset.mem_range.mp hj)]
    rw [show ((V.filter (fun x => f x=j)).card : ℚ)=A' j from eligiblePairProfile_card B C (s+1) j,hvE]
  have fu (x) (hx : x∈U) : f x∈I := by
    have h := (mem_eligiblePairs.mp hx).2.2.2
    exact Finset.mem_range.mpr (by dsimp [f,N]; omega)
  have fv (x) (hx : x∈V) : f x∈I := by
    have h := (mem_eligiblePairs.mp hx).2.2.2
    exact Finset.mem_range.mpr (by dsimp [f,N]; omega)
  apply liftUniformCoupling_uniformFibers U V I I f f _ fu fv M (fun i _ j _ => nf i j) Ru Rv
  intro i hi j hj z
  have Mpos : 0<M i j := lt_of_le_of_ne (nf i j) z.symm
  have hi' : (eligiblePairProfile B C s i).Nonempty := by
    have E := Finset.single_le_sum (f:=M i) (fun k _ => nf i k) hj
    rw [Ru i hi] at E
    exact Finset.card_pos.mp (by
      have U0 : (0:ℚ)<U.card := by exact_mod_cast Finset.card_pos.mpr hu
      have K := (lt_div_iff₀ U0).mp (Mpos.trans_le E)
      rw [zero_mul] at K
      exact_mod_cast K)
  have hj' : (eligiblePairProfile B C (s+1) j).Nonempty := by
    have E := Finset.single_le_sum (f:=fun k => M k j) (fun k _ => nf k j) hi
    rw [Rv j hj] at E
    exact Finset.card_pos.mp (by
      have V0 : (0:ℚ)<V.card := by exact_mod_cast Finset.card_pos.mpr hv
      have K := (lt_div_iff₀ V0).mp (Mpos.trans_le E)
      rw [zero_mul] at K
      exact_mod_cast K)
  have hband : i≤j ∧ j≤i+1 := by
    constructor <;> by_contra! h
    · exact z (band i j (Or.inl h))
    · exact z (band i j (Or.inr h))
  obtain ⟨K,hK⟩ := eligible_pair_local_coupling B C hi' hj' hband
  exact ⟨K,hK.1,hK.2.1,hK.2.2.1,hK.2.2.2⟩

#print axioms eligible_pair_uniform_coupling

end HTTrees
