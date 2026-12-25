module

public import HTTrees.Section8Rows

@[expose] public section

namespace HTTrees.Section8

theorem rowOf_get {s : System} (f : ℕ→Int) {i : ℕ} (hi : i<s.width) :
    (rowOf s f).get i = f i := by
  simp [Row.get,rowOf,Array.getElem?_ofFn,hi]

theorem rowOf_add (s : System) (f g : ℕ→Int) :
    rowOf s (f+g) = rowOf s f + rowOf s g := by
  change (⟨Array.ofFn (fun i : Fin s.width => f i + g i)⟩ : Row s) =
    ⟨Array.ofFn (fun i : Fin s.width => (rowOf s f).get i + (rowOf s g).get i)⟩
  apply congrArg (fun q : Fin s.width→Int => (⟨Array.ofFn q⟩ : Row s))
  funext i
  simp only [rowOf_get f i.isLt,rowOf_get g i.isLt]

theorem rowOf_sub (s : System) (f g : ℕ→Int) :
    rowOf s (f-g) = rowOf s f - rowOf s g := by
  change (⟨Array.ofFn (fun i : Fin s.width => f i - g i)⟩ : Row s) =
    ⟨Array.ofFn (fun i : Fin s.width => (rowOf s f).get i - (rowOf s g).get i)⟩
  apply congrArg (fun q : Fin s.width→Int => (⟨Array.ofFn q⟩ : Row s))
  funext i
  simp only [rowOf_get f i.isLt,rowOf_get g i.isLt]

#print axioms rowOf_add
#print axioms rowOf_sub
end HTTrees.Section8
