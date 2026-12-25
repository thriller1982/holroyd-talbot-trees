module

public import HTTrees.Section8Kernel
public import HTTrees.DyadicGridCover

@[expose] public section

namespace HTTrees.Section8

open HTTrees.Separation
open scoped BigOperators

def gridRows (s : System) (idx : Nat) (B : GridBox (Fin s.ncut)) : Array (Row s) :=
  buildRows s idx (Array.ofFn B)

def orderRequired (s : System) (c h : Fin s.ncut) : Prop :=
  s = .j2 ∧ c.val = 0 ∧ h.val = 2

def certificateCheck (s : System) (idx : Nat) (atoms : Array (Array Int))
    (B : GridBox (Fin s.ncut)) (w : Witness) : Prop := LeafVerified s atoms (gridRows s idx B) w

/-- This is the interface for the mathematical reduction from (J2), (J5)
or (J7): any containing box gives the corresponding relaxed rows. -/
def relaxedFeasible (s : System) (idx : Nat) (atoms : Array (Array Int))
    (cuts : Fin s.ncut → ℚ) : Prop :=
  (∀ c h, orderRequired s c h → cuts h ≤ cuts c) ∧
  ∃ (x : Fin s.nvar → ℚ) (m : Fin s.groups × Fin atoms.size → ℚ),
    (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1) ∧ (∀ a, 0 ≤ m a) ∧ (∑ a, m a = 1) ∧
    ∀ B : GridBox (Fin s.ncut), (B.asBox 4096).Contains cuts →
      ∀ (w : Witness) (i : Fin w.size), w[i].1 < (gridRows s idx B).size →
      dot (fun j => (leafOrdinary s (gridRows s idx B) w i j : ℚ)) x +
        dot m (fun a =>
          (leafAtom s atoms (gridRows s idx B) w i a : ℚ) / (leafDenom s atoms a : ℚ)) ≤ 0

def unitGrid (s : System) : GridBox (Fin s.ncut) := fun _ => (0,4096)

/-- A verified tree of integer certificates rules out all relaxed
assignments on the full dyadic grid, without using any simplex result. -/
theorem relaxedInfeasible_of_gridCover (s : System) (idx : Nat) (atoms : Array (Array Int))
    (T : GridCover (Fin s.ncut) Witness)
    (ht : T.valid (certificateCheck s idx atoms) (orderRequired s) (unitGrid s))
    {cuts : Fin s.ncut → ℚ} (h0 : ∀ i, 0 ≤ cuts i) (h1 : ∀ i, cuts i ≤ 1) :
    ¬ relaxedFeasible s idx atoms cuts := by
  refine GridCover.sound (certificateCheck s idx atoms) (orderRequired s)
    (relaxedFeasible s idx atoms) (denom := 4096) (by decide) ?_ ?_ T ht ?_
  · intro B w hv u hu hf
    obtain ⟨_,x,m,hx,hx',hm,hn,hR⟩ := hf
    exact leaf_verified_excludes s atoms _ w hv x m hx hx' hm hn
      (fun i => hR B hu w i (hv.1 i).1)
  · exact fun c h hch u hf => hf.1 c h hch
  · intro i
    simpa [GridBox.asBox,unitGrid] using And.intro (h0 i) (h1 i)

#print axioms relaxedInfeasible_of_gridCover

end HTTrees.Section8
