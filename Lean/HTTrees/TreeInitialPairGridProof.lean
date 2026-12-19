module

public import HTTrees.TreeInitialPairGridScalars

@[expose] public section

namespace HTTrees.Exterior

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem pair_grid_check_all :
    (List.range' 1 256).all (fun n => pairGridCheck n && pairGridLastCheck n)=true := by
  decide +kernel

#print axioms pair_grid_check_all

end HTTrees.Exterior
