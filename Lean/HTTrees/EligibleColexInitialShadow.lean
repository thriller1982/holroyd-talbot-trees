module

public import HTTrees.EligibleSetCoupling
public import Mathlib.Combinatorics.SetFamily.KruskalKatona

@[expose] public section

namespace HTTrees

open Finset Finset.Colex

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- Initial segment inside the eligible members of a fixed layer. -/
def EligibleColexInitial (B : Finset α) (P : Finset (Finset α)) (r : ℕ) : Prop :=
  P⊆eligibleSets univ B r ∧
  ∀ x∈P,∀ y∈eligibleSets univ B r,toColex y≤toColex x → y∈P

noncomputable def eligibleColexClosure (P : Finset (Finset α)) (r : ℕ) : Finset (Finset α) := by
  classical
  exact (univ.powersetCard r).filter (fun x => ∃ y∈P,toColex x≤toColex y)

theorem mem_eligibleColexClosure {P : Finset (Finset α)} {r : ℕ} {x : Finset α} :
    x∈eligibleColexClosure P r ↔ x.card=r ∧ ∃ y∈P,toColex x≤toColex y := by
  classical
  simp [eligibleColexClosure]

theorem eligibleColexClosure_initial (P : Finset (Finset α)) (r : ℕ) :
    IsInitSeg (eligibleColexClosure P r) r := by
  refine ⟨?_,?_⟩
  · intro x hx
    exact (mem_eligibleColexClosure.mp hx).1
  · intro x y hx hy
    obtain ⟨_,z,hz,hxz⟩ := mem_eligibleColexClosure.mp hx
    exact mem_eligibleColexClosure.mpr ⟨hy.2,z,hz,hy.1.le.trans hxz⟩

theorem eligibleColexClosure_inter {B : Finset α} {P : Finset (Finset α)} {r : ℕ}
    (hP : EligibleColexInitial B P r) :
    eligibleColexClosure P r∩eligibleSets univ B r=P := by
  ext x
  rw [mem_inter,mem_eligibleColexClosure]
  constructor
  · rintro ⟨⟨_,y,hy,hxy⟩,hx⟩
    exact hP.2 y hy x hx hxy
  · intro hx
    have H := hP.1 hx
    exact ⟨⟨(mem_powersetCard.mp (mem_filter.mp H).1).2,x,hx,le_rfl⟩,H⟩

/-- If the distinguished block contains the least position, removing the
ineligible portion of an initial colex segment does not change its ordinary
immediate lower shadow. -/
theorem colex_shadow_inter_eligible {B : Finset α} {P : Finset (Finset α)} {r : ℕ}
    (hP : IsInitSeg P r) {b : α} (hb : b∈B) (hmin : ∀ a : α,b≤a) :
    shadow (P∩eligibleSets univ B r)=shadow P := by
  apply Subset.antisymm (shadow_monotone inter_subset_left)
  intro x hx
  obtain ⟨y,hy,a,ha,rfl⟩ := mem_shadow_iff.mp hx
  by_cases hbY : b∈y
  · exact mem_shadow_iff.mpr ⟨y,mem_inter.mpr ⟨hy,mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,hP.1 hy⟩,⟨b,mem_inter.mpr ⟨hbY,hb⟩⟩⟩⟩,
      a,ha,rfl⟩
  · let z := insert b (y.erase a)
    have hb' : b∉y.erase a := fun e => hbY (mem_of_mem_erase e)
    have az : a∉z := fun h => (mem_insert.mp h).elim
      (fun e => hbY (e ▸ ha)) (notMem_erase _ _)
    have zr : z.card=r := by
      dsimp only [z]
      rw [card_insert_of_notMem hb',card_erase_of_mem ha,hP.1 hy]
      have hN := card_pos.mpr ⟨a,ha⟩
      rw [hP.1 hy] at hN
      omega
    have ltZ : toColex z<toColex y := by
      rw [toColex_lt_toColex_iff_exists_forall_lt]
      refine ⟨a,ha,az,?_⟩
      intro c hc hcy
      have e : c=b := (mem_insert.mp hc).resolve_right (fun k => hcy (mem_of_mem_erase k))
      subst c
      exact lt_of_le_of_ne (hmin a) (fun k => hbY (k.symm ▸ ha))
    have Z := hP.2 hy ⟨ltZ,zr⟩
    have zB : z∈eligibleSets univ B r :=
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,zr⟩,
        ⟨b,mem_inter.mpr ⟨mem_insert_self _ _,hb⟩⟩⟩
    exact mem_shadow_iff_insert_mem.mpr ⟨b,hb',mem_inter.mpr ⟨Z,zB⟩⟩

theorem eligible_colex_initial_shadow_initial {B : Finset α} {P : Finset (Finset α)} {r : ℕ}
    (hP : EligibleColexInitial B P r) {b : α} (hb : b∈B) (hmin : ∀ a : α,b≤a) :
    IsInitSeg (shadow P) (r-1) := by
  have H := eligibleColexClosure_initial P r
  rw [← eligibleColexClosure_inter hP,colex_shadow_inter_eligible H hb hmin]
  exact H.shadow

#print axioms eligible_colex_initial_shadow_initial

end HTTrees
