module

public import HTTrees.ExteriorForest

@[expose] public section

namespace HTTrees.Exterior

variable {L V : Type*} [Field L] [CharZero L] [LinearOrder V]

noncomputable def zeroVertices (a : V → L) (D : Finset V) : Finset V := by
  classical
  exact D.filter (fun x => a x = 0)

omit [LinearOrder V] [CharZero L] in
@[simp] theorem mem_zeroVertices {a : V → L} {D : Finset V} {x : V} :
    x ∈ zeroVertices a D ↔ x ∈ D ∧ a x = 0 := by
  classical
  simp [zeroVertices]

omit [LinearOrder V] [CharZero L] in
theorem zeroVertices_mono (a : V → L) {D C : Finset V} (hs : C ⊆ D) :
    zeroVertices a C ⊆ zeroVertices a D := by
  intro x hx
  obtain ⟨hxD,hx0⟩ := mem_zeroVertices.mp hx
  exact mem_zeroVertices.mpr ⟨hs hxD,hx0⟩

omit [CharZero L] in
theorem zeroVertices_erase (a : V → L) (D : Finset V) (x : V) :
    zeroVertices a (D.erase x) = (zeroVertices a D).erase x := by
  ext y
  simp only [mem_zeroVertices, Finset.mem_erase]
  tauto

/-- Deletion/closed-neighborhood step for exactness of independent
face complexes. The statement exposes the only two exactness hypotheses. -/
theorem exact_of_deletion_and_closed {G : SimpleGraph V} (a : V → L)
    {D : Finset V} {x : V} (hx : x ∈ D) (r : ℕ)
    (hdel : ∀ w ∈ degreeSpace G (D.erase x) r, contraction a w = 0 →
      ∃ z ∈ degreeSpace G (D.erase x) (r+1), contraction a z = w)
    (hlink : ∀ k, r = k + 1 → ∀ w ∈ degreeSpace G (outsideClosed G D x) k,
      contraction a w = 0 → ∃ z ∈ degreeSpace G (outsideClosed G D x) (k+1),
        contraction a z = w)
    {w : E L V} (hw : w ∈ degreeSpace G D r) (hz : contraction a w = 0) :
    ∃ z ∈ degreeSpace G D (r+1), contraction a z = w := by
  have finish {u : E L V} (hu : u ∈ degreeSpace G D r) (hcu : contraction a u = 0)
      (hvu : coordinate L x u = 0) :
      ∃ z ∈ degreeSpace G D (r + 1), contraction a z = u := by
    have hu' := degreeSpace_mem_erase_of_coordinate_zero G D x r hu hvu
    obtain ⟨z,hz₁,hz₂⟩ := hdel u hu' hcu
    exact ⟨z, degreeSpace_mono G (Finset.erase_subset _ _) _ hz₁, hz₂⟩
  cases r with
  | zero => exact finish hw hz (contraction_degree_zero G D _ hw)
  | succ k =>
    have hmem := coordinate_mem_outsideClosed G D x k hw
    have hcycle : contraction a (coordinate L x w) = 0 := by
      have h := coordinate_anticomm_contraction x a w
      rw [hz, map_zero, eq_comm, neg_eq_zero] at h
      exact h
    obtain ⟨s,hs,hs'⟩ := hlink k rfl _ hmem hcycle
    let p := -(insertOperator L x s)
    have hp : p ∈ degreeSpace G D (k+1+1) :=
      Submodule.neg_mem _ (insertOperator_mem_of_outsideClosed G D hx hs)
    have hpv : coordinate L x p = -s := by
      have h := coordinate_insert x s
      rw [coordinate_zero_of_outsideClosed G D x _ hs, map_zero, add_zero] at h
      rw [show p = -(insertOperator L x s) from rfl, map_neg, h]
    have hrem : w - contraction a p ∈ degreeSpace G D (k+1) :=
      Submodule.sub_mem _ hw (contraction_mem_degreeSpace G D a (k+1) hp)
    have hcyc : contraction a (w - contraction a p) = 0 := by
      rw [map_sub, hz, contraction_sq_eq_zero, sub_zero]
    have hcoord : coordinate L x (w - contraction a p) = 0 := by
      rw [map_sub, coordinate_anticomm_contraction, hpv, map_neg, neg_neg, hs', sub_self]
    obtain ⟨q,hq,hq'⟩ := finish hrem hcyc hcoord
    refine ⟨p+q, Submodule.add_mem _ hp hq, ?_⟩
    rw [map_add, hq']
    abel

/-- In arbitrary covectors, homology in degree r forces at least m−r
zero coordinates, for m any lower bound on maximal independent sizes. -/
theorem forest_exact_lt_add_zeros {G : SimpleGraph V} (hG : G.IsAcyclic)
    (a : V → L) (D : Finset V) {m r : ℕ} (hm : MinRankOn G D m)
    (hr : r + (zeroVertices a D).card < m) {w : E L V}
    (hw : w ∈ degreeSpace G D r) (hz : contraction a w = 0) :
    ∃ z ∈ degreeSpace G D (r+1), contraction a z = w := by
  classical
  induction D using Finset.strongInduction generalizing m r w with
  | H D ih =>
    by_cases hn : (zeroVertices a D).Nonempty
    · obtain ⟨x,hx⟩ := hn
      obtain ⟨hxD,_⟩ := mem_zeroVertices.mp hx
      have hd : D.erase x ⊂ D := Finset.erase_ssubset hxD
      have hcD : outsideClosed G D x ⊆ D.erase x := by
        intro y hy
        obtain ⟨hyD, hyx, _⟩ := mem_outsideClosed.mp hy
        exact Finset.mem_erase.mpr ⟨hyx,hyD⟩
      have hc : outsideClosed G D x ⊂ D := lt_of_le_of_lt hcD hd
      have hdrop := Finset.card_erase_of_mem hx
      have hcount : (zeroVertices a (D.erase x)).card + 1 = (zeroVertices a D).card := by
        rw [zeroVertices_erase, hdrop]
        have := Finset.card_pos.mpr ⟨x,hx⟩
        omega
      have hcount' := Finset.card_le_card (zeroVertices_mono a hcD)
      apply exact_of_deletion_and_closed a hxD r _ _ hw hz
      · intro w hw hz
        exact ih (D.erase x) hd (hm.erase x) (by omega) hw hz
      · intro k hk w hw hz
        exact ih (outsideClosed G D x) hc (hm.outsideClosed hxD) (by omega) hw hz
    · have ha : ∀ x ∈ D, a x ≠ 0 := fun x hx hzero => hn ⟨x, mem_zeroVertices.mpr ⟨hx,hzero⟩⟩
      exact forest_full_support_exact_lt hG a D ha hm (by omega) hw hz

#print axioms forest_exact_lt_add_zeros

end HTTrees.Exterior
