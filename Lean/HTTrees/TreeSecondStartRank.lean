module

public import HTTrees.ExteriorPartsRank
public import HTTrees.TreeSecondStartCut

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

theorem second_start_image_rank {V : Type*} [LinearOrder V] [Fintype V]
    (F : Finset (Finset V)) (a b : V → ℚ) :
    let U := faceSpan (K:=ℚ) F
    let X := U.map (contraction a)
    let X₁ := X.map (contraction b)
    let W := CycleSpace (contraction a) U
    let W₀ := CycleSpace (contraction b) W
    Module.finrank ℚ X₁+F.card≤
      Module.finrank ℚ (U.map (contraction b))+Module.finrank ℚ X+Module.finrank ℚ W₀ := by
  let U := faceSpan (K:=ℚ) F
  let X := U.map (contraction a)
  let Y := U.map (contraction b)
  let X₁ := X.map (contraction b)
  let W := CycleSpace (contraction a) U
  let W₀ := CycleSpace (contraction b) W
  let W₁ := W.map (contraction b)
  let : Module.Finite ℚ (E ℚ V) := Module.Finite.of_basis faceBasis
  have anti (z : E ℚ V) : contraction a (contraction b z)= -contraction b (contraction a z) :=
    DFunLike.congr_fun (contraction_anticomm b a) z
  have hXY : Y.map (contraction a)=X₁ := by
    apply le_antisymm
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hz
      obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
      rw [anti]
      exact Submodule.neg_mem _ (Submodule.mem_map.mpr ⟨contraction a x,Submodule.mem_map.mpr ⟨x,hx,rfl⟩,rfl⟩)
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hz
      obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
      have N := Submodule.neg_mem (Y.map (contraction a))
        (Submodule.mem_map.mpr ⟨contraction b x,Submodule.mem_map.mpr ⟨x,hx,rfl⟩,rfl⟩)
      rw [anti,neg_neg] at N
      exact N
  have incl : W₁≤CycleSpace (contraction a) Y := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hz
    obtain ⟨yu,ya⟩ := mem_cycleSpace.mp hy
    refine mem_cycleSpace.mpr ⟨Submodule.mem_map.mpr ⟨y,yu,rfl⟩,?_⟩
    rw [anti,ya,map_zero,neg_zero]
  have L := Submodule.finrank_mono incl
  have Yd := dimension_split (contraction a) Y
  rw [hXY] at Yd
  have Ud := dimension_split (contraction a) U
  have Wd := dimension_split (contraction b) W
  have Eu : Module.finrank ℚ U=F.card :=
    (Module.finrank_eq_card_basis (faceSpanBasis (L:=ℚ) F)).trans (Fintype.card_coe _)
  rw [Eu] at Ud
  change F.card=Module.finrank ℚ X+Module.finrank ℚ W at Ud
  change Module.finrank ℚ W=Module.finrank ℚ W₁+Module.finrank ℚ W₀ at Wd
  change Module.finrank ℚ X₁+F.card≤Module.finrank ℚ Y+Module.finrank ℚ X+Module.finrank ℚ W₀
  omega

#print axioms second_start_image_rank

theorem second_start_rank_finish {P P₂ X X₁ W₀ d : ℚ}
    (P0 : 0≤P) (p₂ : (362/1000)*P≤P₂)
    (hd : (774/1000)*P≤d) (hx : X≤(49/100)*P)
    (i1 : X₁+d≤2*X+W₀)
    (i2 : X₁≤(1-2052/10000)*P₂ ∨ W₀≤(154/1000)*P₂) :
    X₁≤(8/10)*P₂ := by
  rcases i2 with H|H
  · linarith only [H,p₂,P0]
  · linarith only [H,i1,hd,hx,p₂,P0]

#print axioms second_start_rank_finish

end HTTrees.Exterior
