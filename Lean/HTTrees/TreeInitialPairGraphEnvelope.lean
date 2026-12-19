module

public import HTTrees.TreeInitialPairGridEnvelope
public import HTTrees.TreeInitialPairGridCut
public import HTTrees.TreeRankFourMoments
public import HTTrees.TreeSingleVertexNumerical
public import HTTrees.TreeInitialPairMomentBridge

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

variable {V : Type*} [LinearOrder V]

theorem initial_pair_graph_lower_envelope {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {k z : ℕ} (hk : 60≤k) (hz : 1≤z) (hz' : z≤256)
    (hm : IsAdmissible G D (2*k:ℤ)) (hn : 4*k≤D.card) :
    let m := momentL G D k
    m (initialGridPoly 10 (512+z))≤m X+pairGridU false z*(m X-m (X^2)) ∧
    m (initialGridPoly 10 (768+z))≤2*m X-m (X^2)+pairGridU true z*(m 1-2*m X+m (X^2)) := by
  let H := forestH G D (2*k:ℤ)
  let m := momentL G D k
  have H0 : CoeffNN H := coeffNN_forestH hG hm
  have H1 : SmoothNN (differentialE (2*(k:ℚ)) H) := by
    refine forest_differential_lower hG D hm ?_
    have Q : (4:ℚ)*(k:ℚ)≤D.card := by exact_mod_cast hn
    push_cast
    linarith
  obtain ⟨L,R⟩ := pair_grid_lower_half_envelope hk hz hz' H0 H1
  have Norm (f : ℚ⟦X⟧) : m f=phi k (2*k) (H*f) := by
    rw [initial_pair_moment_at (G:=G) _ (M:=2*k) (by omega),mul_comm f]
    push_cast
    rfl
  simp only [← Norm] at L R
  rw [show (momentX:ℚ⟦X⟧)=X-X^2 by unfold momentX; ring,map_sub] at L
  have P2 : m (2*X-X^2)=2*m X-m (X^2) := by
    have H := map_add m X X
    rw [show (2*X-X^2:ℚ⟦X⟧)=X+X-X^2 by ring,map_sub,H]
    ring
  have P3 : m ((1-X)^2)=m 1-2*m X+m (X^2) := by
    have H := map_add m X X
    rw [show ((1-X)^2:ℚ⟦X⟧)=1-(X+X)+X^2 by ring,map_add,map_sub,H]
    ring
  rw [P2,P3] at R
  exact ⟨L,R⟩

theorem initial_pair_graph_upper_envelope {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {k z : ℕ} (hk : 62≤k) (hz : 1≤z) (hz' : z≤256)
    (hm : IsAdmissible G D (2*k-2:ℤ)) (hn : 4*k-2≤D.card) :
    let m := momentL G D k
    (2 < z → m (initialGridPoly 10 (513-z))≤m X-pairGridV false z*(m X-m (X^2))) ∧
    m (initialGridPoly 10 (257-z))≤(1-pairGridV true z)*m (X^2) := by
  let H := forestH G D (2*k-2:ℤ)
  let m := momentL G D k
  have H0 : CoeffNN H := coeffNN_forestH hG hm
  have H1 : SmoothNN (differentialE (2*(k:ℚ)) H) := by
    refine forest_differential_lower hG D hm ?_
    have Q : (4:ℚ)*(k:ℚ)-2≤D.card := by
      have W : ((4*k-2:ℕ):ℚ)≤D.card := by exact_mod_cast hn
      rwa [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at W
    push_cast
    linarith
  obtain ⟨L,R⟩ := pair_grid_upper_half_envelope hk hz hz' H0 H1
  have Norm (f : ℚ⟦X⟧) : m f=phi k (2*k-2) (H*f) := by
    rw [initial_pair_moment_at (G:=G) _ (M:=2*k-2) (by omega),mul_comm f,
      show ((2*k-2:ℕ):ℤ)=2*k-2 by omega]
  simp only [← Norm] at L R
  rw [show (momentX:ℚ⟦X⟧)=X-X^2 by unfold momentX; ring,map_sub] at L
  exact ⟨L,R⟩

#print axioms initial_pair_graph_lower_envelope
#print axioms initial_pair_graph_upper_envelope

theorem initial_pair_full_grid_poly (d : ℕ) :
    initialGridPoly d (2^d)=1 := by
  induction d with
  | zero => norm_num [initialGridPoly]
  | succ d ih =>
    have H : ¬(2:ℕ)^(d+1)≤2^d := by
      rw [pow_succ]
      have N : 0<(2:ℕ)^d := by positivity
      omega
    rw [initialGridPoly,ite_eq_right H,show (2:ℕ)^(d+1)-2^d=2^d by rw [pow_succ]; omega,ih,mul_one]
    ring

theorem initial_pair_graph_selected_cut {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {D : Finset (Fin n)} {x y p q : Fin n} (xy : x≠y)
    (edge : SupportEdge G D p q x y) (hp : p∈D) (hq : q∈D)
    (hl : ∀ w∈D, G.Adj x w → w=p) (hx : G.Adj x p) (hy : G.Adj y q)
    (hr : 62≤r) (hm : MinRankOn G D (2*r)) (hn : 4*r≤D.card)
    {F : Finset (Finset (Fin n))} (hF : F⊆degreeFaces G D r) (hI : Intersecting F) :
    let E := (D.erase x).erase y
    let U := (E.erase p).erase q
    let H := insert x U
    let eps := (2/1000000)*momentL G D r X
    ∃ (i : ℕ), 513 ≤ i ∧ i ≤ 1024 ∧
      (((initialPairLifted F x y p q).card:ℚ)≤momentL G H (r-1) (initialGridPoly 10 i)+eps ∧
      ((initialPairBoth F x y).card:ℚ)≤momentL G U (r-2) (initialGridPoly 10 i)) ∧
      (513 < i → ((initialPairNone F x y).card:ℚ)≤momentL G E r (initialGridPoly 10 (1024-(i-1)))+eps) := by
  let E := (D.erase x).erase y
  let U := (E.erase p).erase q
  let H := insert x U
  let eps := (2/1000000)*momentL G D r X
  have Pw : 0≤eps := by
    have H := forestNormalization_ge_choose hG (by omega : 0<r) (G:=G) (D:=D) (by
      change MinRankOn G D (2*(r:ℤ)).toNat
      rw [show (2*(r:ℤ)).toNat=2*r by omega]
      exact hm)
    exact mul_nonneg (by norm_num) ((by positivity : 0≤((2*r-1).choose (r-1):ℚ)).trans H)
  have Norm (A : Finset (Fin n)) (k : ℕ) : momentL G A k 1=((degreeFaces G A k).card:ℚ) := by
    change coeff k (independenceSeries G A X*momentSubst 1)=_
    rw [map_one,mul_one,coeff_independenceSeries_X_rat]
  have ⟨_,bu,wh⟩ := initial_pair_lifted_domains xy hl hx hy (by omega) hF
  have single : initialGridPoly 10 1024=1 := initial_pair_full_grid_poly 10
  have last : ((initialPairLifted F x y p q).card:ℚ)≤momentL G H (r-1) (initialGridPoly 10 1024)+eps ∧
      ((initialPairBoth F x y).card:ℚ)≤momentL G U (r-2) (initialGridPoly 10 1024) := by
    rw [single,Norm,Norm,← initial_pair_double_card]
    refine ⟨?_,?_⟩
    · have R : ((initialPairLifted F x y p q).card:ℚ)≤((degreeFaces G H (r-1)).card:ℚ) := by
        exact_mod_cast Finset.card_le_card wh
      linarith only [R,Pw]
    · exact_mod_cast Finset.card_le_card bu
  exact initial_pair_grid_select
    (fun i => momentL G E r (initialGridPoly 10 (1024-i))+eps)
    (fun i => momentL G H (r-1) (initialGridPoly 10 i)+eps)
    (fun i => momentL G U (r-2) (initialGridPoly 10 i))
    (fun i _ hi => initial_pair_actual_grid_cross hG xy edge hp hq hl hx hy hr hm hn hF hI hi) last

#print axioms initial_pair_graph_selected_cut

end HTTrees.Exterior
