module

public import HTTrees.Section8AtomMixture
public import HTTrees.Section8Kernel

@[expose] public section

namespace HTTrees.Section8

open HTTrees.Separation
open scoped BigOperators

theorem leafDenom_atomColumns_pos (s : System) (a : Fin s.groups × AtomIndex) :
    0 < leafDenom s atomColumns a :=
  atomEntry_zero_pos a.2

/-- Linear tests on a mixed chart are exactly the tests using its separate
group moment functionals. Every packed row uses these same 16 coordinates. -/
theorem atom_row_value (s : System) (rows : Array (Row s)) (w : Witness)
    (i : Fin w.size) (m : Fin s.groups × AtomIndex → ℚ)
    (L : Fin s.groups → Fin 16 → ℚ)
    (hl : ∀ g h, ∑ a, m (g,a) * normalizedEntry a h = L g h) :
    dot m (fun a => (leafAtom s atomColumns rows w i a : ℚ) /
          (leafDenom s atomColumns a : ℚ)) =
      ∑ g : Fin s.groups, ∑ h : Fin 16,
        (((rows[w[i].1]?.map (fun r => r.get (s.nvar+g.val*16+h))).getD 0 : Int) : ℚ) * L g h := by
  let c (g : Fin s.groups) (h : Fin 16) : ℚ :=
    (((rows[w[i].1]?.map (fun r => r.get (s.nvar+g.val*16+h))).getD 0 : Int) : ℚ)
  unfold dot
  rw [Fintype.sum_prod_type]
  change (∑ g : Fin s.groups, ∑ a : AtomIndex, m (g,a) *
      ((leafAtom s atomColumns rows w i (g,a) : ℚ) / (leafDenom s atomColumns (g,a) : ℚ))) =
        ∑ g : Fin s.groups, ∑ h : Fin 16, c g h * L g h
  have E (g : Fin s.groups) (a : AtomIndex) :
      (leafAtom s atomColumns rows w i (g,a) : ℚ) / (leafDenom s atomColumns (g,a) : ℚ) =
        ∑ h : Fin 16, c g h * normalizedEntry a h := by
    unfold leafAtom leafDenom normalizedEntry atomEntry
    push_cast
    simp only [c,div_eq_mul_inv,Finset.sum_mul,mul_assoc,Fin.val_zero]
  simp only [E,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g hg
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  rw [← hl g h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

#print axioms atom_row_value

end HTTrees.Section8
