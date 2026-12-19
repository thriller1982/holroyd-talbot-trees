module

public import HTTrees.TreeInitialPairShortTraces
public import HTTrees.TreeInitialPairForestCross

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

/-- The second P3 alternative before replacing the exact moments by
their common normalized upper bounds. -/
theorem initial_pair_centered_bound {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {D : Finset (Fin n)} {x y p q : Fin n} (edge : SupportEdge G D p q x y)
    (hp : p∈D) (hq : q∈D) (hx : G.Adj x p) (hy : G.Adj y q) (xy : x≠y)
    (hr : 62≤r) (hn : 2*r≤n) (hm : MinRankOn G D (2*r))
    {F : Finset (Finset (Fin n))} (hF : F⊆degreeFaces G D r) (hI : Intersecting F)
    (sx : LeafStable F p x) (sy : LeafStable F q y) :
    let E := (D.erase x).erase y
    let A := outsideClosed G E p
    let B := outsideClosed G E q
    let m (S : Finset (Fin n)) := momentL G S (r-2)
    ((initialPairCentered F x y q).card:ℚ)+(initialPairCentered F y x p).card≤
      max (m A X+m B X+|m A momentX-m B momentX|)
        (((initialPairBoth F x y).card:ℚ)+max (m A (X^2)) (m B (X^2))) := by
  let E := (D.erase x).erase y
  let A := outsideClosed G E p
  let B := outsideClosed G E q
  let FA := initialPairCentered F y x p
  let FB := initialPairCentered F x y q
  let h := ((initialPairBoth F x y).card:ℚ)
  have EA : ((D.erase y).erase x)=E := Finset.erase_right_comm
  have Ecard : (initialPairBoth F y x).card=(initialPairBoth F x y).card := by
    congr 1
    ext S
    simp only [initialPairBoth,Finset.mem_filter]
    tauto
  have DA : FA⊆degreeFaces G A (r-2) := by
    have H := initial_pair_centered_domain (q:=p) (y:=x) hy (by omega : 2≤r) hF
    rwa [EA] at H
  have DB : FB⊆degreeFaces G B (r-2) := initial_pair_centered_domain (q:=q) (y:=y) hx (by omega) hF
  have CA : (FA.card:ℚ)≤h := by
    apply Nat.cast_le.mpr
    change FA.card≤(initialPairBoth F x y).card
    have H := Finset.card_le_card (initial_pair_centered_subset_double xy.symm edge.y_ne_p.symm sx)
    rwa [initial_pair_double_card,Ecard] at H
  have CB : (FB.card:ℚ)≤h := by
    apply Nat.cast_le.mpr
    change FB.card≤(initialPairBoth F x y).card
    have H := Finset.card_le_card (initial_pair_centered_subset_double xy edge.x_ne_q.symm sy)
    rwa [initial_pair_double_card] at H
  obtain ⟨_,ra,rb,_,_⟩ := initial_pair_domains edge hp hq hx hy hm (by omega)
  have ra' : MinRankOn G A (2*(r-4+2)) := fun S hs => (show 2*(r-4+2)≤2*r-2 by omega).trans (ra S hs)
  have rb' : MinRankOn G B (2*(r-4+2)) := fun S hs => (show 2*(r-4+2)≤2*r-2 by omega).trans (rb S hs)
  have P := initial_pair_forest_cross (k:=r-4) hG (by omega) ra' rb'
    (by simpa only [show r-4+2=r-2 by omega] using DA)
    (by simpa only [show r-4+2=r-2 by omega] using DB)
    (fun a ha b hb dis => initial_pair_centered_cross hx hy (by omega) hF hI b hb a ha dis.symm)
  rw [show r-4+2=r-2 by omega] at P
  change (FB.card:ℚ)+(FA.card:ℚ)≤_
  rcases P with PA|PB|PC
  · have H := add_le_add CB (PA.trans (le_max_left _ (momentL G B (r-2) (X^2))))
    exact H.trans (le_max_right _ _)
  · have H := add_le_add (PB.trans (le_max_right (momentL G A (r-2) (X^2)) _)) CA
    rw [add_comm _ h] at H
    exact H.trans (le_max_right _ _)
  · rw [add_comm (FA.card:ℚ)] at PC
    exact PC.trans (le_max_left _ _)

#print axioms initial_pair_centered_bound

theorem initial_pair_one_bound {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {D : Finset (Fin n)} {x y p q : Fin n} (hx : G.Adj x p) (hy : G.Adj y q)
    (ux : ∀ w∈D, G.Adj x w → w=p) (uy : ∀ w∈D, G.Adj y w → w=q) (xd : x∈D) (yd : y∈D)
    (hr : 62≤r) (hn : 2*r≤n) (hm : MinRankOn G D (2*r))
    {F : Finset (Finset (Fin n))} (hF : F⊆degreeFaces G D r) (hI : Intersecting F)
    {L : ℚ} (degreeCap : ∀ v,((F.filter (v∈ ·)).card:ℚ)≤L) :
    let E := (D.erase x).erase y
    let A := E.erase p
    let B := E.erase q
    let m (S : Finset (Fin n)) := momentL G S (r-1)
    ((initialPairOneTrace F x y).card:ℚ)+(initialPairOneTrace F y x).card≤
      max (m A X+m B X+|m A momentX-m B momentX|)
        (L-((initialPairBoth F x y).card:ℚ)+max (m A (X^2)) (m B (X^2))) := by
  let E := (D.erase x).erase y
  let A := E.erase p
  let B := E.erase q
  let FA := initialPairOneTrace F x y
  let FB := initialPairOneTrace F y x
  let h := ((initialPairBoth F x y).card:ℚ)
  have EA : ((D.erase y).erase x)=E := Finset.erase_right_comm
  have Ecard : (initialPairBoth F y x).card=(initialPairBoth F x y).card := by
    congr 1
    ext S
    simp only [initialPairBoth,Finset.mem_filter]
    tauto
  have DA : FA⊆degreeFaces G A (r-1) := initial_pair_one_trace_domain (y:=y) hx (by omega) hF
  have DB : FB⊆degreeFaces G B (r-1) := by
    have H := initial_pair_one_trace_domain (y:=x) hy (by omega : 1≤r) hF
    rwa [EA] at H
  have CA : (FA.card:ℚ)≤L-h := by
    have H := initial_pair_one_plus_both_le_fibre F x y
    have H' : (FA.card:ℚ)+h≤((F.filter (x∈ ·)).card:ℚ) := by dsimp only [h,FA,FB]; exact_mod_cast H
    linarith only [H',degreeCap x]
  have CB : (FB.card:ℚ)≤L-h := by
    have H := initial_pair_one_plus_both_le_fibre F y x
    rw [Ecard] at H
    have H' : (FB.card:ℚ)+h≤((F.filter (y∈ ·)).card:ℚ) := by dsimp only [h,FA,FB]; exact_mod_cast H
    linarith only [H',degreeCap y]
  have eqA : (((D.erase p).erase x).erase y)=A := by
    ext w
    simp only [A,E,Finset.mem_erase]
    tauto
  have eqB : (((D.erase q).erase y).erase x)=B := by
    ext w
    simp only [B,E,Finset.mem_erase]
    tauto
  have ra := (hm.erase_leaf_and_neighbor xd hx ux).erase y
  have rb := (hm.erase_leaf_and_neighbor yd hy uy).erase x
  rw [eqA,show 2*r-1-1=2*(r-3+2) by omega] at ra
  rw [eqB,show 2*r-1-1=2*(r-3+2) by omega] at rb
  have P := initial_pair_forest_cross (k:=r-3) hG (by omega) ra rb
    (by simpa only [show r-3+2=r-1 by omega] using DA)
    (by simpa only [show r-3+2=r-1 by omega] using DB)
    (initial_pair_one_trace_cross (by omega) (fun S h => (mem_degreeFaces.mp (hF h)).2.2) hI x y)
  rw [show r-3+2=r-1 by omega] at P
  change (FA.card:ℚ)+(FB.card:ℚ)≤_
  rcases P with PA|PB|PC
  · have H := add_le_add (PA.trans (le_max_left _ (momentL G B (r-1) (X^2)))) CB
    rw [add_comm _ (L-h)] at H
    exact H.trans (le_max_right _ _)
  · have H := add_le_add CA (PB.trans (le_max_right (momentL G A (r-1) (X^2)) _))
    exact H.trans (le_max_right _ _)
  · exact PC.trans (le_max_left _ _)

#print axioms initial_pair_one_bound

end HTTrees.Exterior
