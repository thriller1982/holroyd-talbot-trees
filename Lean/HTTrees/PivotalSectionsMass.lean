module

public import HTTrees.PivotalTraceMass
public import HTTrees.ShiftWeighted

@[expose] public section

namespace HTTrees

def absentSection (U : Finset (Finset ℕ)) (v : ℕ) : Finset (Finset ℕ) :=
  U.filter (v ∉ ·)

def presentSection (U : Finset (Finset ℕ)) (v : ℕ) : Finset (Finset ℕ) :=
  (Finset.range v).powerset.filter (fun S => insert v S∈U)

def pivotalFamily (U : Finset (Finset ℕ)) (v : ℕ) : Finset (Finset ℕ) :=
  presentSection U v \ absentSection U v

def stripUpward (Q : Finset (Finset ℕ)) (v : ℕ) : Finset (Finset ℕ) :=
  (Finset.range v).powerset.filter (fun S => (Q.filter (· ⊆ S)).Nonempty)

theorem mem_stripUpward {Q : Finset (Finset ℕ)} {v : ℕ} {S : Finset ℕ} :
    S∈stripUpward Q v ↔ S⊆Finset.range v ∧ ∃ A∈Q,A⊆S := by
  simp [stripUpward,Finset.Nonempty]

theorem stripUpward_upward (Q : Finset (Finset ℕ)) (v : ℕ) :
    UpwardIn (Finset.range v) (stripUpward Q v) := by
  intro S hS T hST hT
  obtain ⟨_,A,hA,hAS⟩ := mem_stripUpward.mp hS
  exact mem_stripUpward.mpr ⟨hT,A,hA,hAS.trans hST⟩

theorem mem_isPivotal {U : Finset (Finset ℕ)} {v : ℕ} {S : Finset ℕ} :
    S∈pivotalFamily U v ↔ IsPivotal U v S := by
  have H (hS : S⊆Finset.range v) : v∉S := fun hv => (Nat.lt_irrefl _) (Finset.mem_range.mp (hS hv))
  unfold pivotalFamily presentSection absentSection IsPivotal
  simp only [Finset.mem_sdiff,Finset.mem_filter,Finset.mem_powerset]
  tauto

theorem absentSection_box {U : Finset (Finset ℕ)} {v : ℕ}
    (hU : U⊆(Finset.range (v+1)).powerset) {S : Finset ℕ} (hS : S∈absentSection U v) :
    S⊆Finset.range v := by
  obtain ⟨hSU,hn⟩ := Finset.mem_filter.mp hS
  intro x hx
  have hl := Finset.mem_range.mp (Finset.mem_powerset.mp (hU hSU) hx)
  exact Finset.mem_range.mpr (by have he : x≠v := fun h => hn (h ▸ hx); omega)

theorem absentSection_le_present {U : Finset (Finset ℕ)} {v : ℕ}
    (hU : U⊆(Finset.range (v+1)).powerset) (hup : UpwardIn (Finset.range (v+1)) U) :
    absentSection U v⊆presentSection U v := by
  intro S hS
  have hSU := (Finset.mem_filter.mp hS).1
  have hbox := Finset.mem_powerset.mp (hU hSU)
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (absentSection_box hU hS),
    hup S hSU _ (Finset.subset_insert _ _) (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),hbox⟩)⟩

theorem absentSection_shifted_box {U : Finset (Finset ℕ)} {v : ℕ}
    (hU : U⊆(Finset.range (v+1)).powerset) (hs : ShiftedFaces U) :
    ShiftedFaces (absentSection U v) := by
  intro S hS x y hxy hy hx
  obtain ⟨hSU,hv⟩ := Finset.mem_filter.mp hS
  have hyv := Finset.mem_range.mp (absentSection_box hU hS hy)
  exact Finset.mem_filter.mpr ⟨hs _ hSU hxy hy hx,by simp [Ne.symm (Nat.ne_of_lt (hxy.trans hyv)),hv]⟩

theorem presentSection_shifted {U : Finset (Finset ℕ)} {v : ℕ} (hs : ShiftedFaces U) :
    ShiftedFaces (presentSection U v) := by
  intro S hS x y hxy hy hx
  obtain ⟨hbox,hSU⟩ := Finset.mem_filter.mp hS
  have sy := Finset.mem_range.mp (Finset.mem_powerset.mp hbox hy)
  have sx := hxy.trans sy
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
    ⟨Finset.mem_range.mpr sx,(Finset.erase_subset _ _).trans (Finset.mem_powerset.mp hbox)⟩),?_⟩
  have H := hs _ hSU hxy (Finset.mem_insert_of_mem hy) (by simp [hx,Nat.ne_of_lt sx])
  rwa [Finset.erase_insert_of_ne (Nat.ne_of_lt sy).symm,Finset.insert_comm x v] at H

theorem traceWeight_split {P : Finset (Finset ℕ)} {k b v : ℕ} {S : Finset ℕ}
    (hS : S⊆Finset.range v) :
    traceWeight P k b v S=traceWeight P k b (v+1) S+traceWeight P k b (v+1) (insert v S) := by
  classical
  let C (A : Finset ℕ) := cappedProjection A k b
  let F (e : ℕ) (T : Finset ℕ) := (shiftedRank P k).filter (fun A => C A∩Finset.range e=T)
  have hv : v∉S := fun h => (Nat.lt_irrefl _) (Finset.mem_range.mp (hS h))
  have HE : F v S=F (v+1) S ∪ F (v+1) (insert v S) := by
    ext A
    have H (T : Finset ℕ) (hT : C A∩Finset.range (v+1)=T) :
        C A∩Finset.range v=T∩Finset.range v := by
      rw [← hT,Finset.inter_assoc,Finset.inter_eq_right.mpr (Finset.range_subset_range.mpr (Nat.le_succ _))]
    have HI : insert v S∩Finset.range v=S := by
      ext z
      by_cases h : z=v
      · subst z; simp [hv]
      · simp only [Finset.mem_insert,Finset.mem_inter,Finset.mem_range,h,false_or]
        exact ⟨And.left,fun hz => ⟨hz,Finset.mem_range.mp (hS hz)⟩⟩
    simp only [F,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨hA,hE⟩
      rw [Finset.range_add_one]
      by_cases h : v∈C A
      · exact Or.inr ⟨hA,by rw [Finset.inter_insert_of_mem h,hE]⟩
      · exact Or.inl ⟨hA,by rw [Finset.inter_insert_of_notMem h,hE]⟩
    · rintro (⟨hA,ha⟩ | ⟨hA,ha⟩)
      · exact ⟨hA,(H _ ha).trans (Finset.inter_eq_left.mpr hS)⟩
      · exact ⟨hA,(H _ ha).trans HI⟩
  have hd : Disjoint (F (v+1) S) (F (v+1) (insert v S)) := by
    apply Finset.disjoint_left.mpr
    intro A hA hB
    have H := ((Finset.mem_filter.mp hA).2).symm.trans (Finset.mem_filter.mp hB).2
    exact hv (H.symm ▸ Finset.mem_insert_self _ _)
  change ((F v S).card : ℚ)=((F (v+1) S).card : ℚ)+((F (v+1) (insert v S)).card : ℚ)
  rw [HE,Finset.card_union_of_disjoint hd,Nat.cast_add]

noncomputable def traceFamilyMass (P : Finset (Finset ℕ)) (k b v : ℕ) (U : Finset (Finset ℕ)) : ℚ :=
  ∑ S ∈ U,traceWeight P k b v S

theorem traceFamilyMass_mono {P U V : Finset (Finset ℕ)} {k b v : ℕ} (h : U⊆V) :
    traceFamilyMass P k b v U≤traceFamilyMass P k b v V :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun S _ _ => traceWeight_nonneg P k b v S)

/-- The new mass beyond the absent section comes exclusively
from pivotal prefixes followed by a success. -/
theorem traceFamilyMass_pivotal_split {P U : Finset (Finset ℕ)} {k b v : ℕ}
    (hU : U⊆(Finset.range (v+1)).powerset) (hup : UpwardIn (Finset.range (v+1)) U) :
    traceFamilyMass P k b (v+1) U =
      traceFamilyMass P k b v (absentSection U v)+
        ∑ S ∈ pivotalFamily U v,traceWeight P k b (v+1) (insert v S) := by
  classical
  let U₀ := absentSection U v
  let U₁ := presentSection U v
  let V := pivotalFamily U v
  let w (e : ℕ) (S : Finset ℕ) := traceWeight P k b e S
  have H01 : U₀⊆U₁ := absentSection_le_present hU hup
  have Himg : U₁.image (insert v)=U.filter (v∈·) := by
    ext S
    constructor
    · rintro h
      obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).2,Finset.mem_insert_self _ _⟩
    · rintro h
      obtain ⟨hU₁,hv⟩ := Finset.mem_filter.mp h
      have Hbox : S.erase v ⊆ Finset.range v := by
        intro x hx
        have h := Finset.mem_erase.mp hx
        have hn := Finset.mem_range.mp ((Finset.mem_powerset.mp (hU hU₁)) h.2)
        exact Finset.mem_range.mpr (by have hh := h.1; omega)
      exact Finset.mem_image.mpr ⟨S.erase v,Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr Hbox,by rwa [Finset.insert_erase hv]⟩,Finset.insert_erase hv⟩
  have Hinj : Set.InjOn (insert v) (↑U₁ : Set (Finset ℕ)) := by
    intro A hA B hB h
    have H (S : Finset ℕ) (hS : S∈U₁) : v∉S := fun hv =>
      (Nat.lt_irrefl _) (Finset.mem_range.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hv))
    have HE := congrArg (fun S : Finset ℕ => S.erase v) h
    simpa only [Finset.erase_insert (H A hA),Finset.erase_insert (H B hB)] using HE
  have HV : U₁=U₀∪V := by
    change U₁=U₀∪(U₁\U₀)
    rw [Finset.union_sdiff_self_eq_union,Finset.union_eq_right.mpr H01]
  have Hd : Disjoint U₀ V := Finset.disjoint_sdiff
  change (∑ S ∈ U,w (v+1) S)=(∑ S ∈ U₀,w v S)+∑ S ∈ V,w (v+1) (insert v S)
  rw [← Finset.sum_filter_add_sum_filter_not (p:=fun S => v∉S) U (w (v+1))]
  have Him : (∑ S ∈ U.filter (fun S => ¬v∉S),w (v+1) S)=∑ S ∈ U₁,w (v+1) (insert v S) := by
    simp only [not_not]
    rw [← Himg,Finset.sum_image Hinj]
  rw [Him,HV,Finset.sum_union Hd]
  change ((∑ S ∈ U₀,w (v+1) S)+
    ((∑ S ∈ U₀,w (v+1) (insert v S))+∑ S ∈ V,w (v+1) (insert v S))) =
    (∑ S ∈ U₀,w v S)+∑ S ∈ V,w (v+1) (insert v S)
  rw [← add_assoc,← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun S hS => (traceWeight_split (P:=P) (k:=k) (b:=b) (absentSection_box hU hS)).symm)

#print axioms traceFamilyMass_pivotal_split

end HTTrees
