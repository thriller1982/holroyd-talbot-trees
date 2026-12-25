module

public import HTTrees.Section8AtomMass
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace HTTrees.Section8

open scoped BigOperators

abbrev AtomIndex := Fin atomColumns.size
abbrev ChartIndex := Fin 3 × (Fin 16 × Fin 16)

def chartAtomEquiv : ChartIndex ≃ AtomIndex :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).trans
    (finCongr atomColumns_size.symm)

def atomEntry (a : AtomIndex) (h : Fin 16) : Int :=
  atomColumns[a][h.val]?.getD 0

theorem chartAtomEquiv_val (a : ChartIndex) :
    (chartAtomEquiv a).val = 256*a.1.val+(16*a.2.1.val+a.2.2.val) := by
  simp [chartAtomEquiv,finProdFinEquiv]
  omega

theorem atomEntry_of_chart (a : ChartIndex) (h : Fin 16) :
    atomEntry (chartAtomEquiv a) h = chartEntry a.1.val a.2.1.val a.2.2.val h.val := by
  have E := atomColumns_entry a.1.val a.2.1.val a.2.2.val h.val a.1.isLt a.2.1.isLt a.2.2.isLt h.isLt
  have V := chartAtomEquiv_val a
  rw [← V,Array.getElem?_eq_getElem (chartAtomEquiv a).isLt,
    Option.getD_some] at E
  exact E

theorem atomEntry_zero_pos (a : AtomIndex) : 0 < atomEntry a 0 := by
  let c := chartAtomEquiv.symm a
  have E : chartAtomEquiv c = a := chartAtomEquiv.apply_symm_apply a
  have H : 0 < atomEntry (chartAtomEquiv c) 0 := by
    rw [atomEntry_of_chart]
    exact chartEntry_zero_pos c.1.val c.2.1.val c.2.2.val c.2.1.isLt c.2.2.isLt
  rwa [E] at H

def unnormalizedChart (b : Fin 3) (u w : ℚ) (a : ChartIndex) : ℚ :=
  if a.1=b then chartMass b.val u w a.2.1.val a.2.2.val else 0

def unnormalizedAtom (b : Fin 3) (u w : ℚ) (a : AtomIndex) : ℚ :=
  unnormalizedChart b u w (chartAtomEquiv.symm a)

theorem unnormalizedAtom_moment (b : Fin 3) (u w : ℚ) (h : Fin 16)
    (hw₀ : 0≤w) (hw₁ : w≤1/61) :
    (∑ a : AtomIndex, unnormalizedAtom b u w a * (atomEntry a h : ℚ)) =
      chartMoment u w h.val := by
  rw [← chartAtomEquiv.sum_comp]
  simp only [unnormalizedAtom,Equiv.symm_apply_apply,atomEntry_of_chart]
  rw [Fintype.sum_prod_type]
  have E (c : Fin 3) :
      (∑ a : Fin 16 × Fin 16, unnormalizedChart b u w (c,a) *
        (chartEntry c.val a.1.val a.2.val h.val : ℚ)) =
      if c=b then chartMoment u w h.val else 0 := by
    by_cases H : c=b
    · subst c
      simp only [unnormalizedChart,ite_true]
      rw [Fintype.sum_prod_type,Finset.sum_fin_eq_sum_range,
        ← chartMoment_mass b.val h.val u w (by have := h.isLt; omega) hw₀ hw₁]
      apply Finset.sum_congr rfl
      intro i hi
      rw [dite_eq_left (Finset.mem_range.mp hi),Finset.sum_fin_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j hj
      rw [dite_eq_left (Finset.mem_range.mp hj)]
    · simp [unnormalizedChart,H]
  simp only [E,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- Every admissible pair of parameters, including every rectangle endpoint,
has a nonnegative probability vector on the original 768 packed columns. -/
theorem atom_convex_hull {u w : ℚ} (hu₀ : 0≤u) (hu₁ : u≤1/2) (hw₀ : 0≤w) (hw₁ : w≤1/61) :
    ∃ m : AtomIndex → ℚ, (∀ a, 0≤m a) ∧ (∑ a, m a = 1) ∧
      ∀ h : Fin 16, (∑ a, m a * ((atomEntry a h : ℚ)/(atomEntry a 0 : ℚ))) =
        chartMoment u w h.val := by
  obtain ⟨b,hy₀,hy₁,hz₀,hz₁⟩ := exists_homogeneous_chart hu₀ hu₁ hw₀ hw₁
  refine ⟨fun a => unnormalizedAtom b u w a * (atomEntry a 0 : ℚ),?_,?_,?_⟩
  · intro a
    apply mul_nonneg _ (by have H := (atomEntry_zero_pos a).le; exact_mod_cast H)
    unfold unnormalizedAtom unnormalizedChart
    split
    · exact chartMass_nonnegative b.val hy₀ hy₁ hz₀ hz₁ hw₀ hw₁ _ _
    · exact le_rfl
  · rw [unnormalizedAtom_moment b u w 0 hw₀ hw₁]
    exact chartMoment_zero u w
  · intro h
    convert unnormalizedAtom_moment b u w h hw₀ hw₁ using 1
    apply Finset.sum_congr rfl
    intro a ha
    have H : (0:ℚ) < atomEntry a 0 := by exact_mod_cast (atomEntry_zero_pos a)
    field_simp [H.ne']

#print axioms atom_convex_hull

end HTTrees.Section8
