module

public import HTTrees.TreePaletteCover
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace HTTrees

variable {V J : Type*} [DecidableEq V] [Fintype V] [DecidableEq J]

def paletteChildren (lv : V → ℕ) (par : V → V) (v : V) : Finset V :=
  Finset.univ.filter fun w => 0<lv w ∧ par w=v

private theorem paletteChild_level {lv : V → ℕ} {par : V → V}
    (hpar : ∀ v, 0<lv v → lv (par v)+1=lv v) {w v : V}
    (hw : w∈paletteChildren lv par v) : lv w=lv v+1 := by
  obtain ⟨h0,hp⟩ := (Finset.mem_filter.mp hw).2
  rw [← hp,hpar w h0]

/-- Simultaneous integer realization of all local star marginals:
a colour selects no adjacent parent/child pair and dominates every vertex. -/
theorem rooted_palette_gluing (lv : V → ℕ) (par : V → V)
    (hpar : ∀ v, 0<lv v → lv (par v)+1=lv v)
    (U : Finset J) (a : V → ℕ) (ha : ∀ v, a v≤U.card)
    (hadj : ∀ v, 0<lv v → a v+a (par v)≤U.card)
    (hdom : ∀ v, U.card≤a v+(if lv v=0 then 0 else a (par v))+
      ∑ w∈paletteChildren lv par v,a w) :
    ∃ C : V → Finset J, (∀ v, C v⊆U ∧ (C v).card=a v) ∧
      (∀ v, 0<lv v → Disjoint (C v) (C (par v))) ∧
      ∀ v x, x∈U → x∈C v ∨ (0<lv v ∧ x∈C (par v)) ∨
        ∃ w∈paletteChildren lv par v,x∈C w := by
  classical
  have stage (k : ℕ) : ∃ C : V → Finset J,
      (∀ v, lv v≤k → C v⊆U ∧ (C v).card=a v) ∧
      (∀ v, 0<lv v → lv v≤k → Disjoint (C v) (C (par v))) ∧
      ∀ v x, lv v<k → x∈U → x∈C v ∨ (0<lv v ∧ x∈C (par v)) ∨
        ∃ w∈paletteChildren lv par v,x∈C w := by
    induction k with
    | zero =>
      have chooseV (v : V) : ∃ A : Finset J, A⊆U ∧ A.card=a v :=
        Finset.exists_subset_card_eq (ha v)
      choose C hC using chooseV
      exact ⟨C,fun v _ => hC v,fun _ h hl => by omega,fun _ _ h _ => by omega⟩
    | succ k ih =>
      obtain ⟨C,hC,hEdge,hDom⟩ := ih
      let PC (v : V) : Finset J := if lv v=0 then ∅ else C (par v)
      have loc (v : V) (hv : lv v=k) :
          ∃ T : V → Finset J, (∀ w∈paletteChildren lv par v, T w⊆U \ C v ∧ (T w).card=a w) ∧
            ∀ x∈U, x∈C v ∨ x∈PC v ∨ ∃ w∈paletteChildren lv par v,x∈T w := by
        have hcv := hC v hv.le
        have hp (h : lv v≠0) : lv (par v)≤k := by
          have := hpar v (by omega)
          omega
        have hP : PC v⊆U := by
          by_cases h : lv v=0 <;> simp only [PC,h,ite_true,ite_false]
          · exact Finset.empty_subset _
          · exact (hC (par v) (hp h)).1
        have hDis : Disjoint (C v) (PC v) := by
          by_cases h : lv v=0 <;> simp only [PC,h,ite_true,ite_false]
          · exact Finset.disjoint_empty_right _
          · exact hEdge v (by omega) hv.le
        have hPc : (PC v).card=(if lv v=0 then 0 else a (par v)) := by
          by_cases h : lv v=0 <;> simp only [PC,h,ite_true,ite_false,Finset.card_empty]
          exact (hC (par v) (hp h)).2
        apply finite_palettes_cover_star _ _ _ _ a hcv.1 hP hDis
        · intro w hw
          obtain ⟨h0,hp⟩ := (Finset.mem_filter.mp hw).2
          rw [hcv.2,← hp]
          exact hadj w h0
        · rw [hcv.2,hPc]
          exact hdom v
      choose T hT hCover using loc
      let B (w : V) : Finset J :=
        if hw : lv w=k+1 then
          T (par w) (by have := hpar w (by omega); omega) w else C w
      have hold (w : V) (hw : lv w≤k) : B w=C w :=
        dif_neg (by omega)
      have hnew (w : V) (hw : lv w=k+1) :
          B w⊆U \ C (par w) ∧ (B w).card=a w := by
        have mp : lv (par w)=k := by have := hpar w (by omega); omega
        have mem : w∈paletteChildren lv par (par w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,rfl⟩
        dsimp only [B]
        rw [dif_pos hw]
        exact hT (par w) mp w mem
      refine ⟨B,?_,?_,?_⟩
      · intro w hw
        by_cases H : lv w=k+1
        · exact ⟨(hnew w H).1.trans Finset.sdiff_subset,(hnew w H).2⟩
        · rw [hold w (by omega)]
          exact hC w (by omega)
      · intro w hw0 hw
        have hp := hpar w hw0
        rw [hold (par w) (by omega)]
        by_cases H : lv w=k+1
        · exact Finset.disjoint_left.mpr (fun x hx hxP => (Finset.mem_sdiff.mp ((hnew w H).1 hx)).2 hxP)
        · rw [hold w (by omega)]
          exact hEdge w hw0 (by omega)
      · intro v x hv hx
        rw [hold v (by omega)]
        by_cases hv' : lv v=k
        · rcases hCover v hv' x hx with hxC | hxP | ⟨w,hw,hxW⟩
          · exact Or.inl hxC
          · have hv0 : 0<lv v := by
              by_contra! h
              have z : lv v=0 := by omega
              simpa [PC,z] using hxP
            have hp := hpar v hv0
            exact Or.inr (Or.inl ⟨hv0,by rwa [hold (par v) (by omega),← show PC v=C (par v) from if_neg (by omega)]⟩)
          · have hl := paletteChild_level hpar hw
            refine Or.inr (Or.inr ⟨w,hw,?_⟩)
            dsimp only [B]
            rw [dif_pos (show lv w=k+1 by omega)]
            have E := (Finset.mem_filter.mp hw).2.2
            subst v
            exact hxW
        · rcases hDom v x (by omega) hx with hxC | ⟨hv0,hxP⟩ | ⟨w,hw,hxW⟩
          · exact Or.inl hxC
          · have hp := hpar v hv0
            exact Or.inr (Or.inl ⟨hv0,by rwa [hold (par v) (by omega)]⟩)
          · have hl := paletteChild_level hpar hw
            exact Or.inr (Or.inr ⟨w,hw,by rwa [hold w (by omega)]⟩)
  let K := (Finset.univ : Finset V).sup lv
  have hK (v : V) : lv v≤K := Finset.le_sup (Finset.mem_univ v)
  obtain ⟨C,hC,hE,hD⟩ := stage (K+1)
  exact ⟨C,fun v => hC v (by have := hK v; omega),
    fun v h => hE v h (by have := hK v; omega),
    fun v x h => hD v x (by have := hK v; omega) h⟩

#print axioms rooted_palette_gluing

end HTTrees
