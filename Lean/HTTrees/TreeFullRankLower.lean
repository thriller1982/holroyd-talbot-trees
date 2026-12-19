module

public import HTTrees.TreeDegreePhiCuts
public import HTTrees.ExteriorGenericFamilyHead

@[expose] public section

namespace HTTrees.Exterior

open ExactCover ForestAnalytic PowerSeries
open scoped PowerSeries

private theorem pivotal_tail_rec (K B : ℕ) {c : ℚ}
    (hb : 1≤B)
    (h : 1≤K → phi (K-1) (K-1+(B-1)) (momentX*pivotalGeom)≤
      c*phi (K-1) (K-1+(B-1)) 1) :
    phi K (K+B) (momentX*pivotalGeom)≤(1+c)*phi K (K+B) momentX := by
  have E := degree_phi_after_prefix pivotalGeom K B 1 1 hb (c:=1+c) (fun hk => by
    conv_lhs => rw [pivotalGeom_rec,phi_add]
    linarith only [h hk])
  rw [pow_one,pow_one,← momentX] at E
  exact E

theorem pivotal_tail_half (K B : ℕ) (h : K≤B) :
    phi K (K+B) (momentX*pivotalGeom)≤(1/2)*phi K (K+B) 1 := by
  induction K generalizing B with
  | zero =>
    rw [phi_one]
    norm_num [phi,momentX,mul_assoc,coeff_zero_X_mul]
  | succ K ih =>
    by_cases BB : B=1
    · have hK : K=0 := by omega
      subst K
      subst B
      have R := pivotal_tail_rec 1 1 (c:=0) (by decide) (fun _ => by
        norm_num [phi,momentX,mul_assoc,coeff_zero_X_mul])
      have P := degree_phi_pair 1 1 (by decide) (by decide)
      norm_num at R P
      exact R.trans P
    · have H := pivotal_tail_rec (K+1) B (c:=1/2) (by omega)
        (fun _ => ih (B-1) (by omega))
      have R := degree_phi_pair (K+1) B h (by omega)
      have E : (B:ℚ)/(2*(2*(B:ℚ)-1))≤1/3 := by
        have BB2 : (2:ℚ)≤B := by exact_mod_cast (show 2≤B by omega)
        apply (div_le_iff₀ (by linarith : 0<2*(2*(B:ℚ)-1))).mpr
        linarith
      have I := R.trans (mul_le_mul_of_nonneg_right E (phi_nonneg _ _ coeffNN_one))
      exact H.trans ((mul_le_mul_of_nonneg_left I (by norm_num : (0:ℚ)≤1+1/2)).trans_eq (by ring))

def pivotalTailCap : ℕ → ℚ
  | 0 => 1/2
  | j+1 => (253/1000)*(1+pivotalTailCap j)

theorem pivotal_tail_cap (d K B : ℕ) (h : K≤B) (hb : 52+d≤B) :
    phi K (K+B) (momentX*pivotalGeom)≤pivotalTailCap d*phi K (K+B) 1 := by
  induction d generalizing K B with
  | zero => exact pivotal_tail_half _ _ h
  | succ d ih =>
    have H := pivotal_tail_rec K B (c:=pivotalTailCap d) (by omega)
      (fun _ => ih (K-1) (B-1) (by omega) (by omega))
    have R := degree_phi_pair K B h (by omega)
    have E : (B:ℚ)/(2*(2*(B:ℚ)-1))≤253/1000 := by
      have B1 : (53:ℚ)≤B := by exact_mod_cast (show 53≤B by omega)
      apply (div_le_iff₀ (by linarith : 0<2*(2*(B:ℚ)-1))).mpr
      linarith
    have I := R.trans (mul_le_mul_of_nonneg_right E (phi_nonneg _ _ coeffNN_one))
    have NN (t : ℕ) : 0≤pivotalTailCap t := by
      induction t with
      | zero => norm_num [pivotalTailCap]
      | succ t ih => exact mul_nonneg (by norm_num) (by linarith)
    exact H.trans ((mul_le_mul_of_nonneg_left I (by linarith only [NN d] : 0≤1+pivotalTailCap d)).trans_eq
      (by rw [pivotalTailCap]; ring))

theorem forest_pivotal_tail_344 {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {D : Finset V} {r : ℕ} (hr : 62≤r)
    (hm : IsAdmissible G D (2*r:ℤ)) :
    momentL G D r ((1-X)*pivotalUpper)≤(344/1000)*momentL G D r X := by
  let H := forestH G D (2*r:ℤ)
  have H0 : CoeffNN H := coeffNN_forestH hG hm
  have T (f : ℚ⟦X⟧) : momentL G D r (X*f)=phi (r-1) (2*r-1) (H*f) := by
    rw [momentL_eq_phi,mul_assoc]
    have Q := phi_X_mul (r-1) (2*r-1) (f*H)
    rw [show r-1+1=r by omega,show 2*r-1+1=2*r by omega] at Q
    nth_rw 2 [mul_comm f H] at Q
    exact Q
  have U := degree_phi_mix_bound (K:=r-1) (B:=r) (F:=momentX*pivotalGeom) (G:=1) H0
    (c:=pivotalTailCap 10) (fun k hk => pivotal_tail_cap 10 k r (by omega) hr)
  rw [show r-1+r=2*r-1 by omega,← T,← T,mul_one] at U
  have E : (1-X)*pivotalUpper=X*(momentX*pivotalGeom) := by rw [pivotalUpper,momentX]; ring
  have p0 : 0≤momentL G D r X := by
    have Q := T 1
    rw [mul_one,mul_one] at Q
    rw [Q]
    exact phi_nonneg _ _ H0
  rw [E]
  exact U.trans (mul_le_mul_of_nonneg_right (by norm_num [pivotalTailCap]) p0)

#print axioms forest_pivotal_tail_344

theorem tree_full_support_rank_gt_43 {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    (hr : 62≤r) (hm : MinRankOn G Finset.univ (2*r)) (hn : 4*r≤n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hsize : (774/1000)*momentL G Finset.univ r X<(F.card:ℚ)) :
    (43/100)*momentL G Finset.univ r X<
      (familyContractionRank F (supportCovector (L:=ℚ) Finset.univ):ℚ) := by
  let R : ℚ := familyContractionRank F (supportCovector (L:=ℚ) Finset.univ)
  let T := momentL G Finset.univ r momentT₀
  have E : forestThreshold G Finset.univ Finset.univ (r-1)=T := by
    rw [forestThreshold_full_support hG _ hm (by omega),show r-1+1=r by omega]
  have C := forest_no_large_generic (r:=r) (by omega) hG hm hn hF hI (e:=R-T)
    (by change R≤forestThreshold G Finset.univ Finset.univ (r-1)+(R-T); rw [E]; linarith)
  rw [momentF_eq_tails,map_add] at C
  have S : pivotalUpper=momentT₀ := by unfold pivotalUpper pivotalGeom momentT₀ momentR₀; ring
  have Adm : IsAdmissible G Finset.univ (2*r:ℤ) := by
    change MinRankOn G Finset.univ (2*r:ℤ).toNat
    simpa only [show (2*r:ℤ).toNat=2*r by omega] using hm
  have B := forest_pivotal_tail_344 hG hr Adm
  rw [S] at B
  change _<R
  change (F.card:ℚ)≤T+momentL G Finset.univ r ((1-X)*momentT₀)+(R-T) at C
  linarith only [B,C,hsize]

#print axioms tree_full_support_rank_gt_43

end HTTrees.Exterior
