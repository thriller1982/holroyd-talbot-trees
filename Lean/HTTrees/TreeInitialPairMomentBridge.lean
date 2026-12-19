module

public import HTTrees.TreeInitialPairSlope
public import HTTrees.ForestDoubleSupport

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

variable {V : Type*} [LinearOrder V]

theorem initial_pair_moment_at {G : SimpleGraph V} (D : Finset V) {k M : ℕ}
    (h : k≤M) (f : ℚ⟦X⟧) :
    momentL G D k f=phi k M (f*forestH G D (M:ℤ)) := by
  rw [mul_comm f,forest_phi_actual_coeff _ _ h]
  rfl

theorem initial_pair_split_domain_moment {G : SimpleGraph V} {D E A B : Finset V}
    (h : independenceSeries G D (X:ℚ⟦X⟧)=independenceSeries G E X+
      X*independenceSeries G B X)
    {r : ℕ} (hr : 0<r) (f : ℚ⟦X⟧) :
    momentL G D r f=momentL G E r f+momentL G B (r-1) f := by
  change coeff r (independenceSeries G D X*momentSubst f)=
    coeff r (independenceSeries G E X*momentSubst f)+coeff (r-1) (independenceSeries G B X*momentSubst f)
  rw [h,add_mul,map_add,mul_assoc,← show r-1+1=r by omega,coeff_succ_X_mul,Nat.add_sub_cancel]

theorem initial_pair_deleted_support_moment {G : SimpleGraph V}
    {E : Finset V} {p q : V} (ha : G.Adj p q) (hq : q∈E)
    {r : ℕ} (hr : 0<r) (f : ℚ⟦X⟧) :
    momentL G (E.erase p) r f=momentL G ((E.erase p).erase q) r f+
      momentL G (outsideClosed G E q) (r-1) f := by
  have H := independenceSeries_delete G (E.erase p) (Finset.mem_erase.mpr ⟨ha.ne.symm,hq⟩) (X:ℚ⟦X⟧)
  rw [outsideClosed_erase_of_adj G E ha.symm] at H
  exact initial_pair_split_domain_moment (A:=E) H hr f

theorem initial_pair_insert_isolate_moment {G : SimpleGraph V} {U : Finset V} {x : V}
    (xu : x∉U) (xi : ∀ w∈U, ¬G.Adj x w) {r : ℕ} (hr : 0<r) (f : ℚ⟦X⟧) :
    momentL G (insert x U) r f=momentL G U r f+momentL G U (r-1) f := by
  have xi' : ∀ w∈insert x U, ¬G.Adj x w := by
    intro w hw ha
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact ha.ne rfl
    · exact xi _ hw ha
  have H := independenceSeries_isolated G (insert x U) (Finset.mem_insert_self _ _) xi' (X:ℚ⟦X⟧)
  rw [Finset.erase_insert xu,add_mul,one_mul] at H
  exact initial_pair_split_domain_moment (A:=U) H hr f

theorem initial_pair_second_moment_subdomain {G : SimpleGraph V} (hG : G.IsAcyclic)
    {A B : Finset V} (h : A⊆B) {r M : ℕ} (hr : r≤M)
    (hA : IsAdmissible G A (M:ℤ)) (hB : IsAdmissible G B (M:ℤ)) :
    momentL G A r (X^2)≤momentL G B r (X^2) := by
  rw [initial_pair_moment_at A hr,initial_pair_moment_at B hr,← sub_nonneg,← phi_sub,← mul_sub]
  exact phi_nonneg _ _ ((coeffNN_X.pow 2).mul
    (forestCoefficientComparison_of_acyclic hG _ _ _ h hA hB))

theorem initial_pair_third_lower {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {r : ℕ} (hr : 62≤r) (hm : IsAdmissible G D (2*r:ℤ)) :
    (76/100)*momentL G D r (X^2)-(147/1000)*momentL G D r X≤
      momentL G D r (X^3) := by
  let S := forestH G D (2*r:ℤ)
  have HT (f : ℚ⟦X⟧) : momentL G D r (X*f)=phi (r-1) (2*r-1) (f*S) := by
    rw [momentL_eq_phi,mul_assoc]
    have Q := phi_X_mul (r-1) (2*r-1) (f*S)
    rwa [show r-1+1=r by omega,show 2*r-1+1=2*r by omega] at Q
  have F := initial_pair_two_affine_mixture (K:=r-1) (B:=r) (by omega) (coeffNN_forestH hG hm)
  rw [show r-1+r=2*r-1 by omega] at F
  change (76/100)*phi (r-1) (2*r-1) (X*S)-(147/1000)*phi (r-1) (2*r-1) S≤
    phi (r-1) (2*r-1) (X^2*S) at F
  have H := HT (1:ℚ⟦X⟧)
  rw [mul_one,one_mul] at H
  rw [← HT X,← H,← HT (X^2),← pow_two X,← pow_succ' X 2] at F
  exact F

#print axioms initial_pair_deleted_support_moment
#print axioms initial_pair_insert_isolate_moment
#print axioms initial_pair_second_moment_subdomain
#print axioms initial_pair_third_lower

theorem initial_pair_residual_moment {G : SimpleGraph V} (D : Finset V) {r : ℕ} (hr : 2≤r)
    (f : ℚ⟦X⟧) :
    momentL G D (r-1) (X*f)=momentL G D (r-2) ((1-X)*f) := by
  let M := 2*r-2
  let H := forestH G D (M:ℤ)
  have Norm₁ := initial_pair_moment_at (G:=G) D (M:=M) (k:=r-1) (by dsimp [M]; omega) (X*f)
  have Norm₂ := initial_pair_moment_at (G:=G) D (M:=M) (k:=r-2) (by dsimp [M]; omega) ((1-X)*f)
  rw [Norm₁,Norm₂,mul_assoc,mul_assoc]
  have E := phi_X_mul (r-2) (M-1) (f*H)
  rw [show r-2+1=r-1 by omega,show M-1+1=M by dsimp [M]; omega] at E
  have P := phi_pascal (k:=r-2) (M:=M-1) (by dsimp [M]; omega) (f*H)
  rw [show M-1+1=M by dsimp [M]; omega] at P
  change phi (r-1) M (X*(f*H))=phi (r-2) M ((1-X)*(f*H))
  exact E.trans P.symm

theorem initial_pair_residual_moments {G : SimpleGraph V} (D : Finset V) {r : ℕ} (hr : 2≤r) :
    momentL G D (r-1) X=momentL G D (r-2) 1-momentL G D (r-2) X ∧
    momentL G D (r-1) (X^2)=momentL G D (r-2) X-momentL G D (r-2) (X^2) := by
  have H := initial_pair_residual_moment (G:=G) D hr (1:ℚ⟦X⟧)
  have J := initial_pair_residual_moment (G:=G) D hr (X:ℚ⟦X⟧)
  rw [mul_one,mul_one,map_sub] at H
  rw [show (1-X)*(X:ℚ⟦X⟧)=X-X^2 by ring,map_sub,← pow_two X] at J
  exact ⟨H,J⟩

theorem initial_pair_whole_to_deleted {G : SimpleGraph V} {D : Finset V} {p q x y : V}
    (edge : SupportEdge G D p q x y) (hp : p∈D) (hq : q∈D) (hx : G.Adj x p) (hy : G.Adj y q)
    {r : ℕ} (hr : 0<r) (f : ℚ⟦X⟧) :
    let E := (D.erase x).erase y
    let U := (E.erase p).erase q
    momentL G D r ((1-X)*f)=momentL G E r f+momentL G U (r-1) f := by
  let E := (D.erase x).erase y
  let U := (E.erase p).erase q
  obtain ⟨I,J⟩ := initial_pair_polynomials edge hp hq hx hy (X:ℚ⟦X⟧)
  have K : independenceSeries G D (X:ℚ⟦X⟧)=(1+X)*(independenceSeries G E X+X*independenceSeries G U X) := by
    change independenceSeries G D (X:ℚ⟦X⟧)=(1+X)*(independenceSeries G ((D.erase x).erase y) X+
      X*independenceSeries G ((((D.erase x).erase y).erase p).erase q) X)
    rw [I,J]
    ring
  change coeff r (independenceSeries G D X*momentSubst ((1-X)*f))=
    coeff r (independenceSeries G E X*momentSubst f)+coeff (r-1) (independenceSeries G U X*momentSubst f)
  rw [map_mul momentSubst,momentSubst_one_sub_X,K,show (1+X)*(independenceSeries G E X+X*independenceSeries G U X)*
      (geom (-1)*momentSubst f)=((1+X)*geom (-1))*((independenceSeries G E X+X*independenceSeries G U X)*momentSubst f) by ring,
      one_add_X_mul_geom_neg,one_mul,add_mul,map_add,mul_assoc]
  have C := coeff_succ_X_mul (r-1) (independenceSeries G U X*momentSubst f)
  rw [show r-1+1=r by omega] at C
  rw [C]

#print axioms initial_pair_residual_moments
#print axioms initial_pair_whole_to_deleted

theorem initial_pair_deleted_moments {G : SimpleGraph V} {D : Finset V} {p q x y : V}
    (edge : SupportEdge G D p q x y) (hp : p∈D) (hq : q∈D) (hx : G.Adj x p) (hy : G.Adj y q)
    {r : ℕ} (hr : 2≤r) :
    let E := (D.erase x).erase y
    let U := (E.erase p).erase q
    let P := momentL G D r X
    let a := momentL G D r (X^2)
    let a₃ := momentL G D r (X^3)
    let j := momentL G U (r-2) 1
    let l := momentL G U (r-2) X
    let l₂ := momentL G U (r-2) (X^2)
    momentL G E r X=P-a-j+l ∧
    momentL G E r (X^2)=a-a₃-l+l₂ := by
  let E := (D.erase x).erase y
  let U := (E.erase p).erase q
  have P := initial_pair_whole_to_deleted edge hp hq hx hy (r:=r) (by omega) (X:ℚ⟦X⟧)
  have Q := initial_pair_whole_to_deleted edge hp hq hx hy (r:=r) (by omega) (X^2:ℚ⟦X⟧)
  dsimp only at P Q
  rw [show (1-X)*(X:ℚ⟦X⟧)=X-X^2 by ring,map_sub] at P
  rw [show (1-X)*(X^2:ℚ⟦X⟧)=X^2-X^3 by ring,map_sub] at Q
  have ⟨A,B⟩ := initial_pair_residual_moments (G:=G) U hr
  change _ ∧ _
  constructor <;> linarith only [P,Q,A,B]

#print axioms initial_pair_deleted_moments

end HTTrees.Exterior
