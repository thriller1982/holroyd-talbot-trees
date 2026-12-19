module

public import HTTrees.ForestE3
public import HTTrees.ForestStarGraph
public import HTTrees.LeafArmReduction

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries
variable {V : Type*} [DecidableEq V]

noncomputable def reverseDeficit (h : ℚ) (P : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  C h * P-(1-X)*derivative P

theorem reverseDeficit_raise {h k : ℚ} (hk : h ≤ k) {P : ℚ⟦X⟧} (hP : CoeffNN P)
    (hRev : CoeffNN (reverseDeficit h P)) : CoeffNN (reverseDeficit k P) := by
  have E : reverseDeficit k P = reverseDeficit h P+C (k-h)*P := by
    simp [reverseDeficit,map_sub]
    ring
  rw [E]
  exact hRev.add ((coeffNN_C (sub_nonneg.mpr hk)).mul hP)

theorem reverseDeficit_leaf (h : ℚ) (A B : ℚ⟦X⟧) :
    reverseDeficit h (A+X*B) =
      reverseDeficit (h-1) A + X*reverseDeficit (h-1) B+(A-B)+C 2*X*B := by
  simp [reverseDeficit,Derivation.leibniz,smul_eq_mul,derivative_X,map_sub,map_ofNat]
  ring

theorem reverseDeficit_geom_pow (n : ℕ) : reverseDeficit (n:ℚ) ((geom 1)^n)=0 := by
  cases n with
  | zero => simp [reverseDeficit,Derivation.map_one_eq_zero]
  | succ n =>
    rw [reverseDeficit,Derivation.leibniz_pow,derivative_geom_one,Nat.succ_sub_one,nsmul_eq_mul,smul_eq_mul]
    rw [show (↑(n+1):ℚ⟦X⟧)=C (↑(n+1):ℚ) by simp]
    have E : (1-X : ℚ⟦X⟧)*((geom 1)^(n-0)*(geom 1)^2)=(geom 1)^(n+1) := by
      rw [Nat.sub_zero,← pow_add,show n+2=1+(n+1) by omega,pow_add,pow_one,←mul_assoc,
        q_mul_geom,one_mul]
    simp only [Nat.sub_zero] at E
    rw [←mul_assoc (1-X),mul_comm (1-X),mul_assoc,E,sub_self]

theorem outsideClosed_subset_erase_leaf {G : SimpleGraph V} {D : Finset V}
    {u v : V} (ha : G.Adj u v) : outsideClosed G D v ⊆ (D.erase v).erase u := by
  intro x hx
  obtain ⟨hxD,hxv,hno⟩ := mem_outsideClosed.mp hx
  exact Finset.mem_erase.mpr ⟨fun e=>hno (e.symm ▸ ha.symm),Finset.mem_erase.mpr ⟨hxv,hxD⟩⟩

/-- G7. One leaf reduction proves the upper differential inequality;
there is no need to enumerate shifted multisets, and negative parameters
arising in the induction are handled by the empty-forest geometric series. -/
theorem forest_reverse_differential {G : SimpleGraph V} (hG : G.IsAcyclic)
    (D : Finset V) {e : ℤ} (he : IsAdmissible G D e) :
    CoeffNN (reverseDeficit ((D.card:ℚ)-(e:ℚ)) (forestH G D e)) := by
  induction D using Finset.strongInduction generalizing e with
  | H D IH =>
    by_cases h : D.Nonempty
    · rcases forest_domain_leaf_or_isolated hG h with ⟨v,hv,hiso⟩ | ⟨u,hu,v,hv,ha,hleaf⟩
      · rw [forestH_isolated G D hv hiso]
        have W := IH (D.erase v) (Finset.erase_ssubset hv) (he.erase v)
        rw [Finset.card_erase_of_mem hv,Nat.cast_sub (Finset.card_pos.mpr ⟨v,hv⟩),Nat.cast_one,Int.cast_sub,Int.cast_one] at W
        convert W using 1
        ring
      · let J := (D.erase v).erase u
        let K := outsideClosed G D v
        let A := forestH G J (e-1)
        let B := forestH G K (e-1)
        let h := (D.card:ℚ)-(e:ℚ)
        have hu' : u∈D.erase v := Finset.mem_erase.mpr ⟨ha.ne,hu⟩
        have hJ : IsAdmissible G J (e-1) := he.erase_leaf_neighbor hu ha hleaf
        have hK : IsAdmissible G K (e-1) := he.outsideClosed hv
        have ksub : K⊆J := outsideClosed_subset_erase_leaf ha
        have jsub : J ⊂ D := (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hv)
        have hJA := IH J jsub hJ
        have hKB := IH K (ksub.trans_ssubset jsub) hK
        have cc : (J.card:ℚ)=D.card-2 := by
          unfold J
          have a := Finset.card_erase_add_one hu'
          have b := Finset.card_erase_add_one hv
          have E : J.card+2=D.card := by dsimp [J]; omega
          have E' := congrArg (fun x : ℕ=>(x:ℚ)) E
          push_cast at E'
          linarith
        have kB : (K.card:ℚ) ≤ J.card := by exact_mod_cast Finset.card_le_card ksub
        have jh : (J.card:ℚ)-((e-1:ℤ):ℚ)=h-1 := by rw [cc,Int.cast_sub,Int.cast_one]; dsimp [h]; ring
        rw [jh] at hJA
        have kH := reverseDeficit_raise (k:=h-1) (show (K.card:ℚ)-((e-1:ℤ):ℚ) ≤ h-1 by linarith only [kB,jh])
          (coeffNN_forestH hG hK) hKB
        have hAB : CoeffNN (A-B) := forestCoefficientComparison_of_acyclic hG K J (e-1) ksub hK hJ
        rw [forestH_leaf_neighbor G D hu hv ha hleaf,reverseDeficit_leaf]
        exact ((hJA.add (coeffNN_X.mul kH)).add hAB).add
          (((coeffNN_C (by norm_num)).mul coeffNN_X).mul (coeffNN_forestH hG hK))
    · have hD := Finset.not_nonempty_iff_eq_empty.mp h
      subst D
      have empty : MaximalIn G ∅ ∅ := by simp [MaximalIn,Independent]
      have hN := he ∅ empty
      dsimp [IsAdmissible] at he
      simp only [Finset.card_empty,Nat.le_zero] at hN
      have EE : e=-(Int.toNat (-e):ℤ) := by omega
      rw [EE,forestH,independenceSeries_empty,mul_one,scaleAt_neg,Finset.card_empty,Nat.cast_zero,Int.cast_neg,
        Int.cast_natCast,sub_neg_eq_add,zero_add,reverseDeficit_geom_pow]
      exact coeffNN_zero

#print axioms forest_reverse_differential
end HTTrees.ForestAnalytic
