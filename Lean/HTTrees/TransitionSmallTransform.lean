module

public import HTTrees.TemplateTailMonotonicity
public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

/-- Exact transform of a prefix with at least as many successes as failures. -/
theorem phi_vertex_prefix (K B a b : ℕ) (hKB : K≤B) (hba : b≤a) :
    phi K (K+B) (X^a*(1-X)^b)=(transitionPrefix K B a b : ℚ) := by
  by_cases ha : a≤K
  · have HA := phi_X_pow_mul (K-a) (K-a+B) a ((1-X)^b)
    rw [show K-a+a=K by omega,show K-a+B+a=K+B by omega] at HA
    rw [HA]
    unfold transitionPrefix
    have hb : b≤B := hba.trans (ha.trans hKB)
    simp only [ha,hb,and_self,ite_true,transitionFastChoose_eq]
    have hGen : ∀ (j B : ℕ), j≤B → phi (K-a) (K-a+B) ((1-X)^j)=
        ((K-a+B-j).choose (K-a) : ℚ) := by
      intro j
      induction j with
      | zero => intro B _; simp [phi_one]
      | succ j ih =>
        intro B hB
        rw [show K-a+B=K-a+(B-1)+1 by omega,pow_succ,
          mul_comm ((1-X)^j),phi_pascal (by omega : K-a≤K-a+(B-1)),
          ih _ (by omega)]
        rw [show K-a+(B-1)+1=K-a+B by omega]
        congr 2
        omega
    rw [hGen b B hb,show K-a+B-b=K+B-a-b by omega]
  · rw [transitionPrefix,ite_eq_right (by simp [ha]),Nat.cast_zero]
    exact phi_X_pow_zero_of_lt (by omega) _

theorem phi_vertexTemplateF_count (K B d : ℕ) (hKB : K≤B) :
    phi K (K+B) (vertexTemplateF d) = ∑ i ∈ Finset.range d,
      ((transitionPrefix K B (i+1) i + transitionPrefix K B (i+1) (i+1) : ℕ) : ℚ) := by
  rw [vertexTemplateF,Finset.mul_sum,phi_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have HC : (C (2 : ℚ) : ℚ⟦X⟧)=2 := by rw [show (2:ℚ)=1+1 by norm_num,map_add,map_one]; norm_num
  have E : (C 2*X-X^2)*momentX^i =
      X^(i+1)*(1-X)^i+X^(i+1)*(1-X)^(i+1) := by
    rw [HC,momentX,mul_pow,pow_succ,pow_succ]
    ring
  rw [E,phi_add,phi_vertex_prefix K B _ _ hKB (by omega),
    phi_vertex_prefix K B _ _ hKB (by omega),Nat.cast_add]

theorem phi_vertexTemplate_count (K B d j : ℕ) (hKB : K≤B) :
    phi K (K+B) (vertexTemplateF d+C (j : ℚ)*momentX^d)=
      (transitionTemplateCount K B d j : ℚ) := by
  rw [phi_add,phi_C_mul,phi_vertexTemplateF_count K B d hKB,
    momentX,mul_pow,phi_vertex_prefix K B d d hKB le_rfl]
  simp [transitionTemplateCount]

theorem transitionTemplateValue_eq (K B d j : ℕ) (hKB : K≤B) :
    transitionTemplateValue K B d j =
      phi K (K+B) (vertexTemplateF d+C (j : ℚ)*momentX^d)/phi K (K+B) 1 := by
  rw [phi_vertexTemplate_count K B d j hKB,phi_one,transitionTemplateValue,transitionFastChoose_eq]

#print axioms transitionTemplateValue_eq

end HTTrees.ForestAnalytic
