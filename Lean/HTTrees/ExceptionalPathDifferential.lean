module

public import HTTrees.OneDirectStarGraph
public import HTTrees.FourVertexArmGraph
public import HTTrees.ForestExceptionalArm
public import HTTrees.LeafArmReduction

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Removing the isolated leaf in the parent's deletion term reduces
its normalization by one and gives the general E3 comparison. -/
theorem exceptional_parent_comparison (hc : ForestCoefficientComparison G)
    {J : Finset V} {z l : V} (hz : z ∈ J) (hl : l ∈ J)
    (hlz : G.Adj l z) (hlonly : ∀ w ∈ J, G.Adj l w → w = z)
    {n : ℤ} (hn : IsAdmissible G J n) :
    let P := forestH G J n
    let V := forestH G (J.erase z) n
    let R := forestH G (outsideClosed G J z) (n-1)
    IsAdmissible G (J.erase z) n ∧ P = V+X*R ∧ CoeffNN (V-R) := by
  have hzRank := hn.erase_support hl hlz hlonly
  let K := J.erase z
  have hlK : l ∈ K := Finset.mem_erase.mpr ⟨hlz.ne,hl⟩
  have hi : ∀ w ∈ K, ¬ G.Adj l w := fun w hw he =>
    (Finset.mem_erase.mp hw).1 (hlonly w (Finset.mem_of_mem_erase hw) he)
  have he : outsideClosed G J z ⊆ K.erase l := by
    intro w hw
    obtain ⟨hJ,hnz,hno⟩ := mem_outsideClosed.mp hw
    exact Finset.mem_erase.mpr ⟨fun e => hno (e.symm ▸ hlz.symm),Finset.mem_erase.mpr ⟨hnz,hJ⟩⟩
  have H := hc (outsideClosed G J z) (K.erase l) (n-1) he
    (hn.outsideClosed hz) (hzRank.erase l)
  rw [← forestH_isolated G K hlK hi] at H
  exact ⟨hzRank,forestH_delete G J hz n,H⟩

/-- Exceptional local case of the differential inequality, provided the
graph has the explicit two deletion branches. The parent leaf gives
all remaining comparison and admissibility facts. -/
theorem exceptional_path_differential (hG : G.IsAcyclic)
    (hc : ForestCoefficientComparison G) (D J : Finset V) {a b c d z l : V}
    (hpath : PathFourLabel G a b c d) (hb : b ∈ D)
    (hz : z ∈ J) (hl : l ∈ J) (hlz : G.Adj l z)
    (hlonly : ∀ w ∈ J, G.Adj l w → w = z)
    (hErase : D.erase b = ({a,c,d} : Finset V) ∪ J)
    (hClosed : outsideClosed G D b = ({d} : Finset V) ∪ J.erase z)
    (hAJ : Disjoint ({a,c,d} : Finset V) J)
    (hAdj : ∀ u ∈ ({a,c,d} : Finset V), ∀ v ∈ J, ¬ G.Adj u v)
    (hJ : J ⊂ D) {n : ℤ} (hn : IsAdmissible G J n)
    (IH : ∀ E : Finset V, E ⊂ D → ∀ t : ℤ, IsAdmissible G E t →
      SmoothNN (differentialE ((E.card : ℚ)-t) (forestH G E t))) :
    SmoothNN (differentialE ((D.card : ℚ)-((n+2 : ℤ) : ℚ)) (forestH G D (n+2))) := by
  let P := forestH G J n
  let V := forestH G (J.erase z) n
  let R := forestH G (outsideClosed G J z) (n-1)
  let h : ℚ := (D.card : ℚ)-((n+2 : ℤ) : ℚ)
  obtain ⟨hnV,hP,hVR⟩ := exceptional_parent_comparison hc hz hl hlz hlonly hn
  have hE : ({b,a,c,d} : Finset _).erase b = {a,c,d} :=
    Finset.erase_insert (by simp [hpath.ab.ne.symm,hpath.bc.ne,hpath.nb])
  have hR : forestH G ({a,c,d} : Finset _) 2 = 1+X := by
    have H := (path_four_attachment_factors hpath).2
    rw [hE] at H
    exact H
  have hsub : ({d} : Finset _) ⊆ ({a,c,d} : Finset _) := by simp
  have hseries : forestH G D (n+2) = (1+X)*P+X*V := by
    rw [forestH_delete G D hb,hErase,hClosed,
      show n+2=2+n by omega,
      show 2+n-1=1+n by omega,
      forestH_disjoint_union G hAJ hAdj,
      forestH_disjoint_union G (hAJ.mono hsub (Finset.erase_subset _ _))
        (fun u hu v hv => hAdj u (hsub hu) v (Finset.mem_of_mem_erase hv)),
      hR,forestH_singleton_one,one_mul]
  have hcA : ({a,c,d} : Finset _).card = 3 := by
    have H₁ : a ∉ ({c,d} : Finset _) := by simp [hpath.na,hpath.nc]
    have H₂ : c ∉ ({d} : Finset _) := by simp [hpath.cd.ne]
    rw [Finset.card_insert_of_notMem H₁,Finset.card_insert_of_notMem H₂,Finset.card_singleton]
  have H := Finset.card_erase_add_one hb
  rw [hErase,Finset.card_union_of_disjoint hAJ,hcA] at H
  have H' : (J.card : ℚ) + 4 = D.card := by exact_mod_cast (show J.card+4=D.card by omega)
  have Hs : ((J.erase z).card : ℚ) + 1 = J.card := by
    exact_mod_cast Finset.card_erase_add_one hz
  have hIP : SmoothNN (differentialE (h-2) P) := by
    have H := IH J hJ n hn
    rw [show h-2 = (J.card : ℚ)-n by dsimp [h]; rw [Int.cast_add]; norm_num; linarith]
    exact H
  have hIV : SmoothNN (differentialE (h-3) V) := by
    have H := IH (J.erase z) ((Finset.erase_subset _ _).trans_ssubset hJ) n hnV
    rw [show h-3 = ((J.erase z).card : ℚ)-n by dsimp [h]; rw [Int.cast_add]; norm_num; linarith]
    exact H
  have H' := exceptional_arm h P V R hP (coeffNN_forestH hG hnV) hVR hIP hIV
  exact (congrArg (fun T => SmoothNN (differentialE h T)) hseries).mpr H'

/-- The selected leaf and the far endpoint dominate the deleted arm;
the selected leaf also dominates the attachment vertex. -/
theorem exceptional_path_parent_rank (D J : Finset V) {a b c d : V}
    (hpath : PathFourLabel G a b c d)
    (hErase : D.erase b = ({a,c,d} : Finset V) ∪ J)
    (hAJ : Disjoint ({a,c,d} : Finset V) J)
    (hAdj : ∀ u ∈ ({a,c,d} : Finset V), ∀ v ∈ J, ¬ G.Adj u v)
    {M : ℤ} (hm : IsAdmissible G D M) :
    IsAdmissible G J (M-2) := by
  let T : Finset V := {a,d}
  have hT : MaximalIn G {a,c,d} T := by
    refine ⟨by simp [T,Finset.insert_subset_iff],?_,?_⟩
    · intro u hu v hv hne
      change u ∈ T at hu
      change v ∈ T at hv
      simp only [T,Finset.mem_insert,Finset.mem_singleton] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> subst u <;> subst v
      · exact False.elim (hne rfl)
      · exact hpath.ad
      · exact fun he => hpath.ad he.symm
      · exact False.elim (hne rfl)
    · intro u hu hnu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu <;> subst u
      · exact False.elim (hnu (by simp [T]))
      · exact ⟨d,by simp [T],hpath.cd⟩
      · exact False.elim (hnu (by simp [T]))
  intro t ht
  have H := hT.union_of_disconnected ht hAdj
  rw [← hErase] at H
  have H' : MaximalIn G D (T∪t) := by
    refine ⟨H.1.trans (Finset.erase_subset _ _),H.2.1,?_⟩
    intro w hw hn
    by_cases hw' : w = b
    · subst w
      exact ⟨a,Finset.mem_union_left _ (by simp [T]),hpath.ab.symm⟩
    · exact H.2.2 w (Finset.mem_erase.mpr ⟨hw',hw⟩) hn
  have hc := hm _ H'
  have hcT : T.card = 2 := by simp [T,hpath.nc]
  rw [Finset.card_union_of_disjoint (hAJ.mono hT.1 ht.1),hcT] at hc
  omega

/-- The actual deepest exceptional path when its parent has a leaf
neighbor. Here the branch partition and the parent rank are derived
from the local tree shape, not supplied as hypotheses. -/
theorem deepest_exceptional_differential [Fintype V] (hG : G.IsTree)
    (hc : ForestCoefficientComparison G) {r a b c d z l : V}
    (hac : a ≠ c) (hb : upperNeighbors G r b = {a,c})
    (ha : upperNeighbors G r a = ∅) (hcd : upperNeighbors G r c = {d})
    (hz : G.Adj z b) (hdz : G.dist r z + 1 = G.dist r b)
    (hmax : ∀ u, G.dist r u ≤ G.dist r b + 2)
    (hlz : G.Adj l z) (hlonly : ∀ w, G.Adj l w → w = z)
    {M : ℤ} (hm : IsAdmissible G Finset.univ M)
    (IH : ∀ E : Finset V, E ⊂ Finset.univ → ∀ t : ℤ, IsAdmissible G E t →
      SmoothNN (differentialE ((E.card : ℚ)-t) (forestH G E t))) :
    SmoothNN (differentialE (((Finset.univ : Finset V).card : ℚ)-M)
      (forestH G Finset.univ M)) := by
  classical
  let J := Finset.univ \ insert b ({a,c,d} : Finset V)
  have hB : (upperNeighbors G r b).biUnion (upperNeighbors G r) = {d} := by
    rw [hb,Finset.biUnion_insert,Finset.singleton_biUnion,ha,hcd,Finset.empty_union]
  have hA : upperNeighbors G r b ∪
      (upperNeighbors G r b).biUnion (upperNeighbors G r) = {a,c,d} := by
    rw [hB,hb]
    ext u
    simp
  have H := deepest_star_attachment hG hz hdz hmax
  dsimp only at H
  rw [hA,hB] at H
  change z ∈ J ∧ Finset.univ.erase b = ({a,c,d} : Finset V) ∪ J ∧
    outsideClosed G Finset.univ b = ({d} : Finset V) ∪ J.erase z ∧ Disjoint ({a,c,d} : Finset V) J ∧ _ at H
  obtain ⟨hzJ,hE,hC,hAJ,hAdj⟩ := H
  obtain ⟨hp,_⟩ := deepest_exceptional_path hG hac hb ha hcd hz hdz hmax
  have hlb : l ≠ b := by
    intro he
    have H := hlonly a (he.symm ▸ hp.ab.symm)
    have hAB : a ∈ upperNeighbors G r b := by rw [hb]; simp
    have hL := (mem_upperNeighbors.mp hAB).2
    rw [H] at hL
    omega
  have hlJ : l ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h =>
    (Finset.mem_insert.mp h).elim hlb (fun h => hAdj l h z hzJ hlz)⟩
  have hbJ : b ∉ J := by simp [J]
  have hJ : J ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, fun e => hbJ (e.symm ▸ Finset.mem_univ _)⟩
  have hn := exceptional_path_parent_rank Finset.univ J hp hE hAJ hAdj hm
  have H := exceptional_path_differential hG.isAcyclic hc Finset.univ J hp
    (Finset.mem_univ _) hzJ hlJ hlz (fun u _ => hlonly u) hE hC hAJ hAdj hJ hn IH
  simpa only [show M-2+2=M by omega] using H

#print axioms exceptional_parent_comparison
#print axioms exceptional_path_differential
#print axioms exceptional_path_parent_rank
#print axioms deepest_exceptional_differential

end HTTrees.ForestAnalytic
