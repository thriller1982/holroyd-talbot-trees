module

public import HTTrees.C1GridExtraction

@[expose] public section

namespace HTTrees.ForestAnalytic

open HTTrees.Exterior

theorem c1_prepared_row {r : ℕ} (H E : Array ℚ) (t : ℚ)
    (hH : ((List.range (max 40 (2*r))).map (c1ReplayRoot r 1)).toArray=H)
    (hE : ((List.range (max 40 (2*r))).map (c1ReplayRoot r 2)).toArray=E)
    (ht : c1RowTMax r=t)
    (hCheck : (List.range 98).all (fun i => c1IntervalTest r (290+i) H E t)=true) :
    c1ScalarRowReplay r=true := by
  have hh : (if r = 160 then c1Rho else
      min c1Rho (c1Bisect (r-1 : ℕ) (2*r-1 : ℕ) (2*r : ℕ) (c1Epsilon (r-1)) 24 0 (1/2)))=t := by
    exact ht
  unfold c1ScalarRowReplay
  dsimp only
  rw [hH,hE]
  simpa only [hh] using hCheck

end HTTrees.ForestAnalytic
