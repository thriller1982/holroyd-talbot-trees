module

public import HTTrees.TreeMatchingTerminalReserve

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

theorem matching_terminal_link_gain_aux (hG : G.IsTree) {r : ℕ}
    (hm : IsAdmissible G Finset.univ (2*(r:ℤ))) {v : V} (hv : v∈matchingCore G)
    (S : Finset V) (hS : ∀ s∈S,s∈matchingTerminalSupports G ∧ G.Adj v s) :
    let J := outsideClosed G Finset.univ v
    let D := J∪S
    IsAdmissible G D (2*(r:ℤ)-1) ∧
      independenceSeries G D (X:ℚ⟦X⟧)=(1+ForestAnalytic.toZ)^S.card*independenceSeries G J X := by
  classical
  let J := outsideClosed G Finset.univ v
  let Z (D : Finset V) := independenceSeries G D (X:ℚ⟦X⟧)
  change IsAdmissible G (J∪S) (2*(r:ℤ)-1) ∧ Z (J∪S)=(1+ForestAnalytic.toZ)^S.card*Z J
  induction S using Finset.induction_on with
  | empty => simpa [J] using hm.outsideClosed (Finset.mem_univ v)
  | @insert s S hs ih =>
    let D := J∪S
    obtain ⟨hd,hZ⟩ := ih (fun w hw=>hS w (Finset.mem_insert_of_mem hw))
    obtain ⟨ht,hvS⟩ := hS s (Finset.mem_insert_self _ _)
    obtain ⟨y,c,hy,hC,a,hne,H⟩ := matching_terminal_neighbors ht
    have hc : c=v := by
      rcases (H v).mp hvS.symm with E|E
      · exact ((matching_core_mem.mp hv).2 (E.symm ▸ matching_leaves_mem.mpr ⟨s,hy⟩)).elim
      · exact E.symm
    subst c
    have yv : y≠v := hne
    have yJ : y∈J := mem_outsideClosed.mpr ⟨Finset.mem_univ _,yv,fun a => hvS.ne (hy.2 v a.symm)⟩
    have yD : y∈D := Finset.mem_union_left _ yJ
    have sD : s∉D := fun h => (Finset.mem_union.mp h).elim
      (fun p => (mem_outsideClosed.mp p).2.2 hvS) hs
    have vD : v∉D := fun h => (Finset.mem_union.mp h).elim
      (fun p => (mem_outsideClosed.mp p).2.1 rfl)
      (fun p => (hS v (Finset.mem_insert_of_mem p)).2.ne rfl)
    have iso : ∀ w∈D, ¬G.Adj y w := fun w hw a => sD ((hy.2 w a) ▸ hw)
    have own : ∀ w∈D,G.Adj s w → w=y := fun w hw a =>
      ((H w).mp a).resolve_right (fun e => vD (e ▸ hw))
    have R : outsideClosed G (insert s D) s=D.erase y := by
      ext w
      constructor
      · intro wD
        obtain ⟨E,N,No⟩ := mem_outsideClosed.mp wD
        exact Finset.mem_erase.mpr ⟨fun h=>No (h.symm ▸ hy.1.symm),
          (Finset.mem_insert.mp E).resolve_left N⟩
      · intro wD
        obtain ⟨N,E⟩ := Finset.mem_erase.mp wD
        exact mem_outsideClosed.mpr ⟨Finset.mem_insert_of_mem E,fun h => sD (h ▸ E),fun a=>N (own w E a)⟩
    have EQ : Z (insert s D)=(1+ForestAnalytic.toZ)*Z D := by
      have R' := independenceSeries_delete G (insert s D) (Finset.mem_insert_self _ _) (X:ℚ⟦X⟧)
      rw [Finset.erase_insert sD,R] at R'
      have I : Z D=(1+X)*Z (D.erase y) := independenceSeries_isolated G D yD iso X
      change Z (insert s D)=Z D+X*Z (D.erase y) at R'
      rw [R',add_mul,one_mul,I,mul_left_comm ForestAnalytic.toZ,← mul_assoc (1+X) ForestAnalytic.toZ,toZ_cancel]
    have U : J∪insert s S=insert s D := by ext w; simp [D]
    rw [U,Finset.card_insert_of_notMem hs,pow_succ]
    refine ⟨IsAdmissible.insert_on_isolate yD sD hy.1 iso own hd,?_⟩
    change Z D=(1+ForestAnalytic.toZ)^S.card*Z J at hZ
    rw [EQ,hZ]
    ring

/-- Keeping k terminal branches supplies the exact test polynomial
used in the first-range terminal estimate. -/
theorem matching_terminal_link_gain (hG : G.IsTree) {r : ℕ} (hr : 1≤r)
    (hm : IsAdmissible G Finset.univ (2*(r:ℤ))) {v : V} (hv : v∈matchingCore G)
    (S : Finset V) (hS : ∀ s∈S,s∈matchingTerminalSupports G ∧ G.Adj v s) :
    let J := outsideClosed G Finset.univ v
    let H := forestH G J ((2*r-1:ℕ):ℤ)
    phi (r-1) (2*r-1) (H*(X+(1-X)*(1+X)^S.card))≤c1P G r := by
  classical
  let J := outsideClosed G Finset.univ v
  let D := J∪S
  let E := (Finset.univ : Finset V).erase v
  let Z (D : Finset V) := independenceSeries G D (X:ℚ⟦X⟧)
  obtain ⟨hD,hZE⟩ := matching_terminal_link_gain_aux hG hm hv S hS
  have EM : IsAdmissible G E (2*(r:ℤ)-1) := hm.erase v
  have Dm : IsAdmissible G D ((2*r-1:ℕ):ℤ) := by
    rwa [show ((2*r-1:ℕ):ℤ)=2*(r:ℤ)-1 by omega]
  have Em : IsAdmissible G E ((2*r-1:ℕ):ℤ) := by
    rwa [show ((2*r-1:ℕ):ℤ)=2*(r:ℤ)-1 by omega]
  have sub : D⊆E := by
    intro w hw
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rcases Finset.mem_union.mp hw with j|s
    · exact (mem_outsideClosed.mp j).2.1
    · exact (hS w s).2.ne.symm
  have H := domainMoment_mono hG.isAcyclic sub (M:=2*r-1) (k:=r) (by omega) Dm Em coeffNN_X
  unfold domainMoment at H
  rw [momentSubst_X] at H
  change coeff r (Z D*ForestAnalytic.toZ)≤coeff r (Z E*ForestAnalytic.toZ) at H
  have hCorr : Z Finset.univ=Z E+X*Z J := independenceSeries_delete G Finset.univ (Finset.mem_univ v) X
  have hU : (X:ℚ⟦X⟧)*(1-ForestAnalytic.toZ)=ForestAnalytic.toZ := by
    have Q := toZ_cancel
    rw [add_mul,one_mul] at Q
    linear_combination -Q
  change phi (r-1) (2*r-1) (forestH G J ((2*r-1:ℕ):ℤ)*(X+(1-X)*(1+X)^S.card))≤
    coeff r (Z Finset.univ*momentSubst X)
  have shift (f : ℚ⟦X⟧) : coeff r (X*f)=coeff (r-1) f := by
    conv_lhs => rw [← show r-1+1=r by omega,coeff_succ_X_mul]
  have F : coeff r (Z Finset.univ*momentSubst X)=
      coeff r (Z E*ForestAnalytic.toZ)+coeff (r-1) (Z J*ForestAnalytic.toZ) := by
    rw [hCorr,momentSubst_X,add_mul,map_add,mul_assoc X,shift]
  rw [forest_phi_actual_coeff G J (by omega),F]
  have Q : coeff (r-1) (Z J*momentSubst (X+(1-X)*(1+X)^S.card))=
      coeff r (Z D*ForestAnalytic.toZ)+coeff (r-1) (Z J*ForestAnalytic.toZ) := by
    simp only [map_add momentSubst,map_mul momentSubst,map_sub momentSubst,map_one momentSubst,map_pow momentSubst,momentSubst_X,mul_add,map_add]
    have aux : Z D*ForestAnalytic.toZ=
        X*(Z J*((1-ForestAnalytic.toZ)*(1+ForestAnalytic.toZ)^S.card)) := by
      change Z D=(1+ForestAnalytic.toZ)^S.card*Z J at hZE
      rw [hZE]
      calc
        _ = ForestAnalytic.toZ*(Z J*(1+ForestAnalytic.toZ)^S.card) := by ring
        _ = (X*(1-ForestAnalytic.toZ))*(Z J*(1+ForestAnalytic.toZ)^S.card) := by rw [hU]
        _ = _ := by ring
    rw [aux,shift,add_comm]
  rw [Q]
  exact add_le_add H le_rfl

#print axioms matching_terminal_link_gain

end HTTrees.Exterior
