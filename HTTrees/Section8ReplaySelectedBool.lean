module

public import HTTrees.Section8ReplaySparse

@[expose] public section

namespace HTTrees.Section8

open HTTrees.Separation

/-- Boolean selected-row equalities let the kernel replay a complete
witness support without invoking tactics separately for each row. -/
theorem leafVerified_congr_selected_bool (s : System) (rows rows' : Array (Row s))
    (atoms : Array (Array Int)) (w : Witness)
    (size : rows.size = rows'.size)
    (sel : ∀ i : Fin w.size,
      ((rows[w[i].1]?).map Row.entries == (rows'[w[i].1]?).map Row.entries) = true) :
    LeafVerified s atoms rows' w → LeafVerified s atoms rows w :=
  leafVerified_congr_selected s rows rows' atoms w size (fun i => beq_iff_eq.mp (sel i))

#print axioms leafVerified_congr_selected_bool
end HTTrees.Section8
