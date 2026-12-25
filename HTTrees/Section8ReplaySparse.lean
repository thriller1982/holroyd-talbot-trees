module

public import HTTrees.Section8PackedConstants

@[expose] public section

namespace HTTrees.Section8

open HTTrees.Separation

/-- Only witness-selected rows affect the leaf inequality. Replay may
materialize those rows without proving equalities for all unused rows. -/
theorem leafVerified_congr_selected (s : System) (rows rows' : Array (Row s))
    (atoms : Array (Array Int)) (w : Witness)
    (size : rows.size = rows'.size)
    (sel : ∀ i : Fin w.size, (rows[w[i].1]?).map Row.entries = (rows'[w[i].1]?).map Row.entries) :
    LeafVerified s atoms rows' w → LeafVerified s atoms rows w := by
  intro h
  have E (i : Fin w.size) : rows[w[i].1]?=rows'[w[i].1]? := by
    have H := congrArg (Option.map (fun x : Array Int => (⟨x⟩ : Row s))) (sel i)
    simpa only [Option.map_map,show ((fun x : Array Int => (⟨x⟩ : Row s)) ∘ Row.entries)=id by
      funext a; cases a; rfl,Option.map_id,id_eq] using H
  have EO : leafOrdinary s rows w = leafOrdinary s rows' w := by
    funext i j
    simp only [leafOrdinary,E i]
  have EA : leafAtom s atoms rows w = leafAtom s atoms rows' w := by
    funext i a
    simp only [leafAtom,E i]
  exact ⟨fun i=>by simpa only [size] using h.1 i,h.2.1,h.2.2.1,by simpa only [EO,EA] using h.2.2.2⟩

#print axioms leafVerified_congr_selected
end HTTrees.Section8
