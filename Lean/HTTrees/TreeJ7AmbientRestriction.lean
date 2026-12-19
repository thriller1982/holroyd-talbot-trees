module

public import HTTrees.TreeJ7OrdinaryImage

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

theorem contraction_agree_on_degree {V K : Type*} [LinearOrder V] [Field K]
    (G : SimpleGraph V) (D : Finset V) {a b : V→K}
    (h : ∀ x∈D, a x=b x) (m : ℕ) {w : E K V} (hw : w∈degreeSpace G D m) :
    contraction a w=contraction b w := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s,hs,rfl⟩ := hu
    simp only [contraction_basis]
    apply Finset.sum_congr rfl
    intro x hx
    rw [h x ((mem_degreeFaces.mp hs).1 hx)]
  | zero => simp
  | add z y _ _ hz hy => simp only [map_add,hz,hy]
  | smul c z _ hz => simp only [map_smul,hz]

private theorem graded_ext {K V E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {A B : GradedContractionSystem K V E} (p : A.piece=B.piece) (c : A.contract=B.contract) : A=B := by
  cases A
  cases B
  cases p
  cases c
  rfl

private theorem ambient_ext {n : ℕ} {A B : ExteriorAmbient n}
    (r : A.rational=B.rational) (e : A.extended=B.extended) : A=B := by
  cases A
  cases B
  cases r
  cases e
  rfl

private theorem gen {n : ℕ} {K : Type*} [Field K] (G : SimpleGraph (Fin n)) (D : Finset (Fin n))
    {c d : Fin n→K} (hh : ∀ x∈D, c x=d x) (m : ℕ) :
      (degreeSpace G D (m+1)).map (contraction c)=(degreeSpace G D (m+1)).map (contraction d) ∧
      CycleSpace (contraction c) (degreeSpace G D m)=CycleSpace (contraction d) (degreeSpace G D m) := by
  constructor
  · ext w
    simp only [Submodule.mem_map]
    exact ⟨fun ⟨z,hz,hzw⟩=>⟨z,hz,(contraction_agree_on_degree G D hh _ hz).symm.trans hzw⟩,
      fun ⟨z,hz,hzw⟩=>⟨z,hz,(contraction_agree_on_degree G D hh _ hz).trans hzw⟩⟩
  · ext w
    simp only [mem_cycleSpace]
    exact ⟨fun ⟨hz,hzw⟩=>⟨hz,(contraction_agree_on_degree G D hh _ hz).symm.trans hzw⟩,
      fun ⟨hz,hzw⟩=>⟨hz,(contraction_agree_on_degree G D hh _ hz).trans hzw⟩⟩

/-- A covector coordinate outside a forest domain cannot change its
kernel or image ambient, including its rational and extended forms. -/
theorem forestAmbient_eq_of_agree {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n))
    {a b : Fin n→ℚ} (h : ∀ x∈D, a x=b x) :
    ExteriorAmbient.forestImage G D a=ExteriorAmbient.forestImage G D b ∧
    ExteriorAmbient.forestKernel G D a=ExteriorAmbient.forestKernel G D b := by
  let L := CovectorField (Fin n)
  have E (x) (hx : x∈D) : algebraMap ℚ L (a x)=algebraMap ℚ L (b x) := congrArg (algebraMap ℚ L) (h x hx)
  have imQ : (ExteriorAmbient.forestImage G D a).rational.piece=
      (ExteriorAmbient.forestImage G D b).rational.piece :=
    funext fun m=>(gen G D h m).1
  have imL : (ExteriorAmbient.forestImage G D a).extended.piece=
      (ExteriorAmbient.forestImage G D b).extended.piece :=
    funext fun m=>(gen G D E m).1
  have keQ : (ExteriorAmbient.forestKernel G D a).rational.piece=
      (ExteriorAmbient.forestKernel G D b).rational.piece :=
    funext fun m=>(gen G D h m).2
  have keL : (ExteriorAmbient.forestKernel G D a).extended.piece=
      (ExteriorAmbient.forestKernel G D b).extended.piece :=
    funext fun m=>(gen G D E m).2
  exact ⟨ambient_ext (graded_ext imQ rfl) (graded_ext imL rfl),
    ambient_ext (graded_ext keQ rfl) (graded_ext keL rfl)⟩

#print axioms forestAmbient_eq_of_agree

end HTTrees.Exterior
