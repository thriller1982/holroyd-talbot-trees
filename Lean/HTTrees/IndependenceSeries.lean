module

public import HTTrees.Deletion
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace HTTrees

open scoped BigOperators

variable {V R : Type*} [DecidableEq V] [CommSemiring R]

noncomputable def independentFaces (G : SimpleGraph V) (D : Finset V) : Finset (Finset V) := by
  classical
  exact D.powerset.filter (Independent G)

@[simp] theorem mem_independentFaces {G : SimpleGraph V} {D s : Finset V} :
    s ∈ independentFaces G D ↔ s ⊆ D ∧ Independent G s := by
  classical
  simp [independentFaces]

theorem faces_absent (G : SimpleGraph V) (D : Finset V) (x : V)
    [DecidablePred (fun s : Finset V => x ∈ s)] :
    ((independentFaces G D).filter (fun s => x ∉ s)) =
      independentFaces G (D.erase x) := by
  ext s
  rw [Finset.mem_filter, mem_independentFaces, mem_independentFaces]
  constructor
  · rintro ⟨⟨hs,hi⟩, hx⟩
    exact ⟨fun y hy => Finset.mem_erase.mpr ⟨fun e => hx (e ▸ hy), hs hy⟩, hi⟩
  · rintro ⟨hs,hi⟩
    exact ⟨⟨hs.trans (Finset.erase_subset _ _), hi⟩,
      fun hx => (Finset.mem_erase.mp (hs hx)).1 rfl⟩

theorem faces_present (G : SimpleGraph V) (D : Finset V) {x : V} (hx : x ∈ D) :
    ((independentFaces G D).filter (fun s => x ∈ s)) =
      (independentFaces G (outsideClosed G D x)).image (insert x) := by
  classical
  ext s
  rw [Finset.mem_filter, mem_independentFaces, Finset.mem_image]
  constructor
  · rintro ⟨⟨hsD, hsI⟩, hsx⟩
    refine ⟨s.erase x, mem_independentFaces.mpr ⟨?_, hsI.mono (Finset.erase_subset _ _)⟩,
      Finset.insert_erase hsx⟩
    intro y hy
    obtain ⟨hne, hys⟩ := Finset.mem_erase.mp hy
    exact mem_outsideClosed.mpr ⟨hsD hys, hne, hsI hsx hys hne.symm⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨htD,htI⟩ := mem_independentFaces.mp ht
    exact ⟨⟨Finset.insert_subset_iff.mpr ⟨hx, fun u hu => (mem_outsideClosed.mp (htD hu)).1⟩,
      independent_insert_iff.mpr ⟨htI, fun u hu => (mem_outsideClosed.mp (htD hu)).2.2⟩⟩,
        Finset.mem_insert_self _ _⟩

noncomputable def independenceSeries (G : SimpleGraph V) (D : Finset V) (z : R) : R :=
  ∑ s ∈ independentFaces G D, z ^ s.card

/-- Deletion–closed-neighborhood recurrence, in every commutative semiring.
Instantiating z with the polynomial indeterminate gives the independence polynomial. -/
theorem independenceSeries_delete (G : SimpleGraph V) (D : Finset V)
    {x : V} (hx : x ∈ D) (z : R) :
    independenceSeries G D z =
      independenceSeries G (D.erase x) z + z * independenceSeries G (outsideClosed G D x) z := by
  classical
  let faces := independentFaces G (outsideClosed G D x)
  have no_x {s : Finset V} (hs : s ∈ faces) : x ∉ s :=
    fun h => (mem_outsideClosed.mp ((mem_independentFaces.mp hs).1 h)).2.1 rfl
  have inj : Set.InjOn (insert x) (↑faces : Set (Finset V)) := by
    intro s hs t ht he
    simpa [Finset.erase_insert, no_x hs, no_x ht] using
      congrArg (fun u : Finset V => u.erase x) he
  unfold independenceSeries
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := independentFaces G D) (f := fun s => z ^ s.card) (p := fun s => x ∈ s),
    faces_present G D hx, faces_absent G D x, add_comm, Finset.sum_image inj, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.card_insert_of_notMem (no_x hs), pow_succ', mul_comm]

/-- At an isolated vertex, the closed neighborhood consists of that vertex. -/
theorem independenceSeries_isolated (G : SimpleGraph V) (D : Finset V)
    {x : V} (hx : x ∈ D) (hi : ∀ y ∈ D, ¬ G.Adj x y) (z : R) :
    independenceSeries G D z = (1 + z) * independenceSeries G (D.erase x) z := by
  have hD : outsideClosed G D x = D.erase x := by
    ext y
    rw [mem_outsideClosed, Finset.mem_erase]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2,h.1,hi y h.2⟩⟩
  rw [independenceSeries_delete G D hx, hD, add_mul, one_mul]

/-- Leaf/support form of the polynomial recurrence. -/
theorem independenceSeries_leaf_neighbor (G : SimpleGraph V) (D : Finset V)
    {leaf v : V} (hl : leaf ∈ D) (hv : v ∈ D) (hadj : G.Adj leaf v)
    (huniq : ∀ w ∈ D, G.Adj leaf w → w = v) (z : R) :
    independenceSeries G D z =
      (1 + z) * independenceSeries G ((D.erase v).erase leaf) z +
        z * independenceSeries G (outsideClosed G D v) z := by
  have hl' : leaf ∈ D.erase v := Finset.mem_erase.mpr ⟨hadj.ne, hl⟩
  have hh (w : V) (hw : w ∈ D.erase v) : ¬ G.Adj leaf w :=
    fun h => (Finset.mem_erase.mp hw).1 (huniq w (Finset.mem_erase.mp hw).2 h)
  rw [independenceSeries_delete G D hv, independenceSeries_isolated G _ hl' hh]

#print axioms independenceSeries_leaf_neighbor

end HTTrees
