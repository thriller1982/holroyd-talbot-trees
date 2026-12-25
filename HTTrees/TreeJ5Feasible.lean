module

public import HTTrees.Section8J5SoundRows
public import HTTrees.TreeJ8LaurentBound

@[expose] public section

namespace HTTrees.Section8

open ForestAnalytic HTTrees.Separation PowerSeries
open scoped BigOperators PowerSeries

set_option allowUnsafeReducibility true
attribute [local reducible] System.nvar System.groups System.ncut

theorem j5_forest_relaxed_feasible {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {D : Finset V} {r : ℕ} (hr : 62≤r)
    (hm : IsAdmissible G D (2*r:ℤ)) (idx : ℕ) {s t : ℚ}
    (_hs : 0≤s) (hst : s≤1) (_ht : 0≤t) (htt : t≤1)
    (x : Fin 2→ℚ) (hx : ∀ i, 0≤x i) (hx' : ∀ i, x i≤1)
    (hP : 0 < momentL G D r X) (hLaurent : momentL G D r 1≤5*momentL G D r X)
    (a : ℚ) (ha : a=momentL G D r (X^2)/momentL G D r X)
    (A0 : 362/1000≤a) (A1 : a≤templateR-(35/100)/(r:ℚ))
    (A2 : momentL G D r (X^3)/momentL G D r X≤(38766/100000)*a)
    (Hₗ : ((j4[idx]?.getD (0,0,0,0)).1:ℚ)/1000≤x 0+x 1)
    (Hₕ : x 0+x 1≤((j4[idx]?.getD (0,0,0,0)).2.1:ℚ)/1000)
    (H₀ : (((j4[idx]?.getD (0,0,0,0)).2.2.1:ℚ)/1000)*a≤x 0)
    (H₁ : x 0≤(((j4[idx]?.getD (0,0,0,0)).2.2.2:ℚ)/1000)*a)
    (hbox : ∀ p q u v : ℕ, p≤4096 → q≤4096 → u≤4096 → v≤4096 →
      s≤(p:ℚ)/4096 → t≤(q:ℚ)/4096 → 1-s≤(u:ℚ)/4096 → 1-t≤(v:ℚ)/4096 →
      x 0≤momentL G D r (X^2*Exterior.initialGridPoly 12 p)/momentL G D r X ∧
      x 1≤momentL G D r (X*(1-X)*Exterior.initialGridPoly 12 q)/momentL G D r X ∧
      templateQ0 a+(53/100)/(r:ℚ) ≤ x 0+x 1+
        momentL G D r ((1-X)^2*Exterior.initialGridPoly 12 u)/momentL G D r X+
        momentL G D r (X*(1-X)*Exterior.initialGridPoly 12 v)/momentL G D r X) :
    relaxedFeasible .j5 idx atomColumns (fun j => if j.val=0 then s else t) := by
  obtain ⟨m,hm0,hm1,hmM,hmD⟩ := tilted_forest_atom_mixture hG hr hm hP
  let L : Fin 16→ℚ := fun h => ∑ a, m a*normalizedEntry a h
  have L0 : L 0=1 := by simpa only [L,normalizedEntry_zero,mul_one] using hm1
  have L1 : L 1=a := by
    change (∑ a, m a*normalizedEntry a 1)=_
    rw [hmM 1 (by decide),show (1:Fin 16).val=1 by rfl,pow_one,← pow_two,← ha]
  have L2 : L 2≤(38766/100000)*L 1 := by
    change (∑ a, m a*normalizedEntry a 2)≤_
    rw [hmM 2 (by decide),L1,show (2:Fin 16).val=2 by rfl,← pow_succ']
    exact A2
  have J8 := Exterior.j8_relaxation hr (d:=L 15) hmD A1
  refine ⟨(by intro c h O; cases O.1),x,fun a => m a.2,hx,hx',
    (fun p => hm0 p.2),?_,?_⟩
  · rw [Fintype.sum_prod_type,Fin.sum_univ_one,hm1]
  · intro B hB w i hi
    let B0 := B 0
    let B1 := B 1
    have BS : B0.1/ (4096:ℚ) ≤ s ∧ s ≤ B0.2/(4096:ℚ) := by
      simpa [GridBox.asBox,B0] using hB 0
    have BT : B1.1/ (4096:ℚ) ≤ t ∧ t ≤ B1.2/(4096:ℚ) := by
      simpa [GridBox.asBox,B1] using hB 1
    have NS : B0.1≤4096 := by exact_mod_cast (show (B0.1:ℚ)≤4096 by linarith only [BS.1,hst])
    have NT : B1.1≤4096 := by exact_mod_cast (show (B1.1:ℚ)≤4096 by linarith only [BT.1,htt])
    have VS : 1-s≤((4096-B0.1:ℕ):ℚ)/4096 := by
      rw [Nat.cast_sub NS]
      linarith only [BS.1]
    have VT : 1-t≤((4096-B1.1:ℕ):ℚ)/4096 := by
      rw [Nat.cast_sub NT]
      linarith only [BT.1]
    have ms (k : ℕ) (u : ℚ) (hu : u≤1) (hk : u≤(k:ℚ)/4096) :
        u≤((min k 4096:ℕ):ℚ)/4096 := by
      by_cases W : k≤4096
      · simpa only [min_eq_left W] using hk
      · rw [min_eq_right (by omega)]
        simpa using hu
    obtain ⟨H0,H1,HD⟩ := hbox (min B0.2 4096) (min B1.2 4096) (4096-B0.1) (4096-B1.1)
      (min_le_right ..) (min_le_right ..) (by omega) (by omega)
      (ms _ _ hst BS.2) (ms _ _ htt BT.2) VS VT
    rw [show (4096:ℕ)=2^12 by decide,initialGridPoly_clamp] at H0 H1
    let E (f : Weight) (k : ℕ) := momentL G D r (X*intPolyToSeries (bracketPoly f 0 k))/momentL G D r X
    have ER (f : Weight) (k : ℕ) : rowLinear .j5 (bracket .j5 f k) x (fun _ => L) =
        (scale:ℚ)*E f k := j5_rowLinear_bracket_forest m hmM x f k
    have E0 : x 0≤E wtT B0.2 := by
      simpa only [E,j5_wtT,← mul_assoc,← pow_two,mul_assoc (a := X^2)] using H0
    have EQ (k : ℕ) : E wtQ k =
        momentL G D r (X*(1-X)*Exterior.initialGridPoly 12 k)/momentL G D r X := by
      simp only [E,j5_wtQ,mul_assoc]
    have EW := j5_wtQ2T_capacity (k:=4096-B0.1) (by omega) hP hLaurent
    have D' : templateQ0 (L 1)+(52/100)*L 15≤x 0+x 1+E wtQ2T (4096-B0.1)+E wtQ (4096-B1.1) := by
      rw [L1,EQ]
      exact J8.2.trans (HD.trans (by dsimp only [E]; linarith only [EW]))
    have MA : L 1+(34/100)*L 15≤38766/100000 := by rw [L1]; exact J8.1
    have X1 : x 1≤E wtQ B1.2 := by rw [EQ]; exact H1
    rw [← L1] at A0 H₀ H₁
    have RS : ∀ R ∈ (rowsJ5 idx #[(B0.1,B0.2),(B1.1,B1.2)]).toList, rowLinear .j5 R x (fun _ => L)≤0 :=
      j5_rows_nonpos idx B0.1 B0.2 B1.1 B1.2 x L L0 A0 MA L2 Hₗ Hₕ H₀ H₁
        (E wtT B0.2) (E wtQ B1.2) (E wtQ2T (4096-B0.1)) (E wtQ (4096-B1.1))
        (ER wtT B0.2) (ER wtQ B1.2) (ER wtQ2T (4096-B0.1)) (ER wtQ (4096-B1.1)) E0 X1 D'
    let R := (gridRows .j5 idx B)[w[i].1]'hi
    rw [leafRow_eq_rowLinear .j5 _ w i R (Array.getElem?_eq_getElem hi) x _ _ (fun g h => rfl)]
    apply RS
    have Ebox : (Array.ofFn B)=#[(B0.1,B0.2),(B1.1,B1.2)] := by rfl
    have HR : R ∈ (gridRows .j5 idx B).toList := Array.getElem_mem_toList _
    simpa only [gridRows,buildRows,Ebox] using HR

#print axioms j5_forest_relaxed_feasible

end HTTrees.Section8
