module

public import HTTrees.ExteriorDegrees
public import HTTrees.ForestReduction
public import HTTrees.ForestSmooth

@[expose] public section

namespace HTTrees.Exterior

open PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type*} [LinearOrder V]

theorem coeff_independenceSeries_X_nat (G : SimpleGraph V) (D : Finset V) (k : ℕ) :
    coeff k (independenceSeries G D (X : ℕ⟦X⟧))=(degreeFaces G D k).card := by
  classical
  unfold independenceSeries
  simp only [map_sum,coeff_X_pow]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_one]
  change ((independentFaces G D).filter (fun s => k=s.card)).card=(degreeFaces G D k).card
  congr 1
  ext s
  rw [Finset.mem_filter,mem_independentFaces,mem_degreeFaces]
  grind

theorem degreeFaces_delete_card (G : SimpleGraph V) (D : Finset V)
    {x : V} (hx : x∈D) (k : ℕ) :
    (degreeFaces G D (k+1)).card=(degreeFaces G (D.erase x) (k+1)).card+
      (degreeFaces G (outsideClosed G D x) k).card := by
  have E := congrArg (coeff (k+1)) (independenceSeries_delete G D hx (X : ℕ⟦X⟧))
  rw [map_add,coeff_succ_X_mul] at E
  simpa only [coeff_independenceSeries_X_nat] using E

theorem degreeFaces_zero_card (G : SimpleGraph V) (D : Finset V) :
    (degreeFaces G D 0).card=1 := by
  have E : degreeFaces G D 0={∅} := by
    ext s
    rw [mem_degreeFaces,Finset.mem_singleton]
    constructor
    · exact fun h => Finset.card_eq_zero.mp h.2.2
    · rintro rfl
      exact ⟨Finset.empty_subset _,by intro a ha; simp at ha,rfl⟩
  rw [E,Finset.card_singleton]

theorem forest_exists_vertex_small_closed {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} (hD : D.Nonempty) :
    ∃ x∈D, D.card-2≤(outsideClosed G D x).card := by
  rcases forest_domain_leaf_or_isolated hG hD with ⟨x,hx,hi⟩|⟨x,hx,u,hu,ha,hU⟩
  · have E : outsideClosed G D x=D.erase x := by
      ext w
      exact ⟨fun h => Finset.mem_erase.mpr ⟨(mem_outsideClosed.mp h).2.1,(mem_outsideClosed.mp h).1⟩,
        fun h => mem_outsideClosed.mpr ⟨(Finset.mem_erase.mp h).2,(Finset.mem_erase.mp h).1,hi _ (Finset.mem_erase.mp h).2⟩⟩
    refine ⟨x,hx,?_⟩
    rw [E,Finset.card_erase_of_mem hx]
    omega
  · have E : outsideClosed G D x=(D.erase x).erase u := by
      ext w
      rw [mem_outsideClosed,Finset.mem_erase,Finset.mem_erase]
      exact ⟨fun ⟨h,hne,hn⟩ => ⟨fun e => hn (e.symm ▸ ha),hne,h⟩,
        fun ⟨hne',hne,h⟩ => ⟨h,hne,fun he => hne' (hU w h he)⟩⟩
    refine ⟨x,hx,?_⟩
    rw [E,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha.ne.symm,hu⟩),
      Finset.card_erase_of_mem hx]
    omega

/-- A forest has at least as many independent sets of a fixed size as
a path of the same order. No admissibility assumption is needed. -/
theorem forest_degreeFaces_ge_path {G : SimpleGraph V} (hG : G.IsAcyclic)
    (D : Finset V) (k : ℕ) :
    (D.card+1-k).choose k≤(degreeFaces G D k).card := by
  induction D using Finset.strongInduction generalizing k with
  | H D ih =>
    cases k with
    | zero => simp [degreeFaces_zero_card]
    | succ k =>
      by_cases h : D.card+1-(k+1)<k+1
      · rw [Nat.choose_eq_zero_of_lt h]
        exact Nat.zero_le _
      · have A : k+1≤D.card+1-(k+1) := by omega
        have hD : D.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x,hx,hJ⟩ := forest_exists_vertex_small_closed hG hD
        have E : D.erase x ⊂ D := Finset.erase_ssubset hx
        have J : outsideClosed G D x ⊂ D :=
          Finset.ssubset_of_subset_of_ssubset (fun z hz =>
            Finset.mem_erase.mpr ⟨(mem_outsideClosed.mp hz).2.1,(mem_outsideClosed.mp hz).1⟩) E
        have L := ih (D.erase x) E (k+1)
        have R := ih (outsideClosed G D x) J k
        have hL : D.card-k-1≤(D.erase x).card+1-(k+1) := by rw [Finset.card_erase_of_mem hx]; omega
        have hR : D.card-k-1≤(outsideClosed G D x).card+1-k := by omega
        rw [show D.card+1-(k+1)=(D.card-k-1)+1 by omega,Nat.choose_succ_succ',
          degreeFaces_delete_card G D hx]
        exact (Nat.add_le_add ((Nat.choose_le_choose k hR).trans R)
          ((Nat.choose_le_choose (k+1) hL).trans L)).trans_eq (Nat.add_comm _ _)

#print axioms forest_degreeFaces_ge_path

end HTTrees.Exterior
