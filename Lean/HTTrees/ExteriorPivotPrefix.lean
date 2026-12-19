module

public import HTTrees.ExteriorPivotExtension

@[expose] public section

namespace HTTrees.Exterior

variable {L : Type*} [Field L]

def finHead (n i : ℕ) : Finset (Fin n) := Finset.univ.filter (fun x => x.val < i)

@[simp] theorem mem_finHead {n i : ℕ} {x : Fin n} : x∈finHead n i ↔ x.val < i := by
  simp [finHead]

theorem finHead_succ {n i : ℕ} (hi : i < n) : finHead n (i+1)=insert ⟨i,hi⟩ (finHead n i) := by
  ext x
  simp only [mem_finHead,Finset.mem_insert]
  have E : x=⟨i,hi⟩ ↔ x.val=i := ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩
  rw [E]
  omega

/-- After taking successive links, the leading faces are exactly
the faces left after removing an occupied initial interval. -/
theorem exterior_pivot_prefix_iff {n : ℕ} (U : ℕ → Submodule L (E L (Fin n)))
    (hs : ∀ i ≤ n, MonomialSupportOn ((finHead n i)ᶜ) (U i))
    (hstep : ∀ i, ∀ hi : i < n, U (i+1)=(U i).map (coordinate L ⟨i,hi⟩)) :
    ∀ i ≤ n, ∀ s : Finset (Fin n), ∀ (_hsub : finHead n i⊆s),
      s∈pivots (lexWeight (Fin n)) (U 0) ↔
        s \ finHead n i∈pivots (lexWeight (Fin n)) (U i) := by
  intro i
  induction i with
  | zero =>
    intro _ s _
    have H : finHead n 0=∅ := by ext x; simp
    rw [H,Finset.sdiff_empty]
  | succ i ih =>
    intro hin s hsub
    have hi : i < n := by omega
    let x : Fin n := ⟨i,hi⟩
    rw [finHead_succ hi] at hsub ⊢
    have hx : x∈s := hsub (Finset.mem_insert_self _ _)
    have hxH : x∉finHead n i := by simp [x]
    have hsub0 : finHead n i⊆s := fun _ h => hsub (Finset.mem_insert_of_mem h)
    have hxt : x∈s \ finHead n i := Finset.mem_sdiff.mpr ⟨hx,hxH⟩
    rw [ih (by omega) s hsub0,hstep i hi]
    have H : s \ insert x (finHead n i)=(s \ finHead n i).erase x := by
      ext y
      simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase,not_or]
      tauto
    change s \ finHead n i∈pivots (lexWeight (Fin n)) (U i) ↔ _
    rw [H,lex_pivot_link_iff (hs i (by omega)) (x:=x) (by
      intro y hy
      have hy' := Finset.mem_compl.mp hy
      rw [mem_finHead] at hy'
      exact Nat.le_of_not_gt hy'),Finset.insert_erase hxt]
    simp

#print axioms exterior_pivot_prefix_iff

end HTTrees.Exterior
