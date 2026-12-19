module

public import HTTrees.EligiblePairCoupling

@[expose] public section

namespace HTTrees

variable {α : Type*} [DecidableEq α]

def eligibleSets (D B : Finset α) (s : ℕ) : Finset (Finset α) :=
  (D.powersetCard s).filter (fun x => (x∩B).Nonempty)

def eligibleSplit (B x : Finset α) : Finset α × Finset α := (x∩B,x\B)

theorem eligibleSplit_recombine (B x : Finset α) : (eligibleSplit B x).1∪(eligibleSplit B x).2=x := by
  ext u
  simp only [eligibleSplit,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
  tauto

theorem eligibleSplit_injective (B : Finset α) : Function.Injective (eligibleSplit B) := by
  intro x y he
  rw [← eligibleSplit_recombine B x,← eligibleSplit_recombine B y,he]

theorem eligibleSplit_image {D B : Finset α} (hb : B⊆D) (s : ℕ) :
    (eligibleSets D B s).image (eligibleSplit B)=eligiblePairs B (D\B) s := by
  ext x
  rw [Finset.mem_image,mem_eligiblePairs]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨h,t⟩ := Finset.mem_filter.mp hy
    obtain ⟨hD,hK⟩ := Finset.mem_powersetCard.mp h
    refine ⟨Finset.inter_subset_right,?_,Finset.card_pos.mpr t,?_⟩
    · intro u hu
      obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hu
      exact Finset.mem_sdiff.mpr ⟨hD h₁,h₂⟩
    · have hC := Finset.card_inter_add_card_sdiff y B
      exact hC.trans hK
  · rintro ⟨xB,xC,x0,xS⟩
    have d : Disjoint x.1 x.2 := by
      exact Finset.disjoint_left.mpr fun u hu hv => (Finset.mem_sdiff.mp (xC hv)).2 (xB hu)
    have h₁ : (x.1∪x.2)∩B=x.1 := by
      ext u
      simp only [Finset.mem_inter,Finset.mem_union]
      exact ⟨fun ⟨H,h⟩ => H.elim id (fun e => False.elim ((Finset.mem_sdiff.mp (xC e)).2 h)),
        fun h => ⟨Or.inl h,xB h⟩⟩
    have h₂ : (x.1∪x.2)\B=x.2 := by
      ext u
      simp only [Finset.mem_sdiff,Finset.mem_union]
      exact ⟨fun ⟨H,h⟩ => H.elim (fun e => False.elim (h (xB e))) id,
        fun h => ⟨Or.inr h,(Finset.mem_sdiff.mp (xC h)).2⟩⟩
    have hD : x.1∪x.2⊆D := Finset.union_subset (xB.trans hb) (xC.trans Finset.sdiff_subset)
    have hc : (x.1∪x.2).card=s := (Finset.card_union_of_disjoint d).trans xS
    exact ⟨x.1∪x.2,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hD,hc⟩,
      h₁.symm ▸ Finset.card_pos.mp x0⟩,Prod.ext h₁ h₂⟩

theorem eligibleSetUniformCoupling {D B : Finset α} (hb : B⊆D) {s : ℕ}
    (hu : (eligibleSets D B s).Nonempty) (hv : (eligibleSets D B (s+1)).Nonempty) :
    ∃ K, IsUniformCoupling (eligibleSets D B s) (eligibleSets D B (s+1))
      (fun x y => x⊆y) K := by
  let U := eligibleSets D B s
  let V := eligibleSets D B (s+1)
  let f := eligibleSplit B
  have E₀ : U.image f=eligiblePairs B (D\B) s := eligibleSplit_image hb s
  have E₁ : V.image f=eligiblePairs B (D\B) (s+1) := eligibleSplit_image hb (s+1)
  have HI : Function.Injective f := eligibleSplit_injective B
  obtain ⟨L,hL⟩ := eligible_pair_uniform_coupling B (D\B)
    (E₀ ▸ Finset.Nonempty.image hu f) (E₁ ▸ Finset.Nonempty.image hv f)
  rw [← E₀,← E₁] at hL
  obtain ⟨A,Bx,C,Z⟩ := hL
  let K (x y : Finset α) := L (f x) (f y)
  refine ⟨K,?_,?_,?_,?_⟩
  · exact fun x hx y hy => A _ (Finset.mem_image_of_mem f hx) _ (Finset.mem_image_of_mem f hy)
  · intro x hx
    have H := Bx (f x) (Finset.mem_image_of_mem f hx)
    rwa [Finset.sum_image HI.injOn,Finset.card_image_of_injective _ HI] at H
  · intro y hy
    have H := C (f y) (Finset.mem_image_of_mem f hy)
    rwa [Finset.sum_image HI.injOn,Finset.card_image_of_injective _ HI] at H
  · intro x hx y hy hz
    refine Z _ (Finset.mem_image_of_mem f hx) _ (Finset.mem_image_of_mem f hy) ?_
    rintro ⟨h₀,h₁⟩
    apply hz
    rw [← eligibleSplit_recombine B x,← eligibleSplit_recombine B y]
    exact Finset.union_subset_union h₀ h₁

theorem eligibleUpperShadow_density {D B : Finset α} (hb : B⊆D) {s : ℕ}
    (hu : (eligibleSets D B s).Nonempty) (hv : (eligibleSets D B (s+1)).Nonempty)
    {A T : Finset (Finset α)} (hA : A⊆eligibleSets D B s) (hT : T⊆eligibleSets D B (s+1))
    (hShadow : ∀ x∈A,∀ y∈eligibleSets D B (s+1),x⊆y → y∈T) :
    (A.card : ℚ)/(eligibleSets D B s).card≤(T.card : ℚ)/(eligibleSets D B (s+1)).card := by
  obtain ⟨K,hK⟩ := eligibleSetUniformCoupling hb hu hv
  obtain ⟨A',B',C',Z⟩ := hK
  exact uniformCoupling_shadowDensity hA hT K A' B' C'
    (fun x hx y hy hn => Z x (hA hx) y hy (fun h => hn (hShadow x hx y hy h)))

theorem eligibleLowerShadow_density {D B : Finset α} (hb : B⊆D) {s : ℕ}
    (hu : (eligibleSets D B s).Nonempty) (hv : (eligibleSets D B (s+1)).Nonempty)
    {A T : Finset (Finset α)} (hA : A⊆eligibleSets D B (s+1)) (hT : T⊆eligibleSets D B s)
    (hShadow : ∀ x∈A,∀ y∈eligibleSets D B s,y⊆x → y∈T) :
    (A.card : ℚ)/(eligibleSets D B (s+1)).card≤(T.card : ℚ)/(eligibleSets D B s).card := by
  obtain ⟨K,hK⟩ := eligibleSetUniformCoupling hb hu hv
  obtain ⟨A',B',C',Z⟩ := hK
  exact uniformCoupling_shadowDensity hA hT (fun x y => K y x) (fun x hx y hy => A' y hy x hx) C' B'
    (fun x hx y hy hn => Z y hy x (hA hx) (fun h => hn (hShadow x hx y hy h)))

#print axioms eligibleUpperShadow_density
#print axioms eligibleLowerShadow_density

end HTTrees
