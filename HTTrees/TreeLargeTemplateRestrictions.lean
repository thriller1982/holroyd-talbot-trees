module

public import HTTrees.TreeTransitionErrorDecay
public import HTTrees.TemplateErrorConsequences
public import HTTrees.ForestThreeIsolatesBound
public import HTTrees.ForestTemplateD1
public import HTTrees.C1ClipApply

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

set_option maxHeartbeats 1500000 in
theorem tree_large_template_R1_except_order {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {r d : ℕ} (hr : 22≤r) (hd : 1≤d) (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : c1ScalarRowReplay (min r 160)=true) (v : Fin n)
    (hT : (maxStar G r : ℚ)-2*standardTransitionError (r-2)/((r-2 : ℕ)/(n : ℚ)) <
      forestTemplateNumerator G Finset.univ v r d) :
    let P := momentL G Finset.univ r X
    let a := momentL G Finset.univ r (X*X)/P
    let Q := (maxStar G r : ℚ)/P
    62≤r ∧ (362/1000:ℚ)<a ∧ a≤templateR-(35/100)/(r:ℚ) ∧
      (774/1000:ℚ)<templateQ0 a+(53/100)/(r:ℚ) ∧ templateQ0 a+(53/100)/(r:ℚ)≤Q ∧
      Q<82/100 ∧ Q<(145/100*a+75625/1000000)/(7753125/10000000)+(44/100)/(r:ℚ) := by
  let D : Finset (Fin n) := Finset.univ
  let P := momentL G D r X
  let a := momentL G D r (X*X)/P
  let Q := (maxStar G r : ℚ)/P
  let Y := vertexMomentL G D v r 1/P
  let T := forestTemplateNumerator G D v r d/P
  let e := standardTransitionError (r-2)
  let row := templateRow d
  let η := transitionErrorMajorant r
  have hm' : InRange G r := ⟨by omega,fun A hA => hm A (maximalIn_univ_iff.mpr hA)⟩
  have hn : 4*r≤n := by simpa only [Fintype.card_fin] using IsTree_four_mul_le_card hG hm'
  have adm : IsAdmissible G D (2*(r:ℤ)) := by
    change MinRankOn G D (2*(r:ℤ)).toNat
    simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
  have hP : 0<P := c1P_pos hG.isAcyclic (by omega) adm
  have hY : Y≤Q := c1Sigma_le_Q (by omega) hP v
  have D₂ : (0:ℚ)<((r-2 : ℕ) : ℚ) := by exact_mod_cast (show 0<r-2 by omega)
  have D₃ : (0:ℚ)<(r:ℚ)-2 := by
    have E : (((r-2 : ℕ) : ℚ))=(r:ℚ)-2 := by rw [Nat.cast_sub (by omega),Nat.cast_ofNat]
    exact E ▸ D₂
  have R : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  have N : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  have E := forest_R2_error hr hn hG.isAcyclic adm
  have err : 2*e/((r-2 : ℕ)/(n : ℚ))/P≤η/(r:ℚ) := by
    apply (le_div_iff₀ R).mpr
    have H : 2*e/((r-2 : ℕ)/(n : ℚ))/P*(r:ℚ)=2*(r:ℚ)*e*n/(((r:ℚ)-2)*P) := by
      rw [Nat.cast_sub (by omega : 2≤r),Nat.cast_ofNat]
      field_simp [D₃.ne',hP.ne',N.ne'] <;> ring
    rw [H]
    exact E
  have QT : Q<T+η/(r:ℚ) := by
    have S := (div_lt_div_of_pos_right hT hP)
    change ((maxStar G r : ℚ)-2*e/((r-2 : ℕ)/(n:ℚ)))/P<T at S
    rw [sub_div] at S
    linarith only [S,err]
  have TB := forest_template_table hG.isAcyclic (Finset.mem_univ v) (by omega : 5≤r) hd adm hP
  have HL : Q<templateLambda row*a+templateC0 row+
      (templateC1 row-templateC0 row)*Y+(templateC row false+η)/(r:ℚ) := by
    change T≤templateLambda row*a+templateC0 row+(templateC1 row-templateC0 row)*Y+
      templateC row (decide (r≤8))/(r:ℚ) at TB
    rw [decide_eq_false (by omega : ¬r≤8)] at TB
    rw [add_div]
    linarith only [TB,QT]
  have MOM := tree_main_moments_bounds hG (by omega : 5≤r) hm
  have Ha : a≤templateR-(35/100)/(r:ℚ) := by simpa only [templateR,div_div] using MOM.1.2
  have Eη := transitionErrorMajorant_bounds hr
  have a32 : 32/100<a := template_error_a_above_point32 row hr MOM.1.1 hY Eη.1.le
    (fun h => by
      have L := tree_Q_lower hG (by omega : 2≤r) hm
      apply le_trans _ L
      have R' : (5:ℚ)≤r := by exact_mod_cast (show 5≤r by omega)
      have V : (0:ℚ)<27*((r:ℚ)-1) := by linarith
      have b : (4:ℚ)/(27*((r:ℚ)-1))≤1/27 := (div_le_div_iff₀ V (by norm_num)).mpr (by linarith)
      have b0 : (0:ℚ)≤4/(27*((r:ℚ)-1)) := by positivity
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith [MOM.1.1])
        (by linarith only [h,b])) HL
  have hC := tree_C1_of_certified_row hG v (by omega : 5≤r) hm ((by norm_num : (29:ℚ)/100≤32/100).trans a32.le) hReplay
  unfold c1Delta at hC
  rw [show 1-c1Rho=(61234/100000:ℚ) by norm_num [c1Rho],div_div] at hC
  have HQ : templateQ0 a+(53/100)/(r:ℚ)≤Q := by
    unfold templateQ0
    change 1-((1/2-a)/(61234/100000)-53/(100*r))<Q at hC
    rw [div_div]
    linarith only [hC]
  obtain ⟨hth,r29,hfine,htop,hQline⟩ := template_error_R4 row hr hY Eη.1.le Ha HQ HL
  have η' := (Eη.2 r29).le
  have H0 : (362/1000:ℚ)<a := lt_of_le_of_lt (by unfold templateAThreshold; split <;> norm_num) hth
  have Qlo : (774/1000:ℚ)<templateQ0 a+(53/100)/(r:ℚ) := by
    unfold templateQ0
    linarith only [H0,show (0:ℚ)≤(53/100)/(r:ℚ) by positivity]
  refine ⟨?_,H0,Ha,Qlo,HQ,?_,hQline η'⟩
  · by_cases rr : row=0
    · have dd : d=1 := by
        have L := congrArg Fin.val rr
        change min (d-1) 4=0 at L
        omega
      obtain ⟨Qcap,Ylo⟩ := show Q<823/1000 ∧ 774/1000<Y from by simpa only [rr,ite_true] using htop
      have hlo : (774/1000)*P<vertexMomentL G D v r 1 := (lt_div_iff₀ hP).mp Ylo
      have hh (w : Fin n) (hw : w∈D) : vertexMomentL G D w r 1<(823/1000)*P :=
        (div_lt_iff₀ hP).mp ((c1Sigma_le_Q (by omega) hP w).trans_lt Qcap)
      haveI : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩⟩
      have hi := forest_link_isolated_card_le_three hG.isAcyclic (by omega) adm (Finset.mem_univ v)
        (fun w hw => by obtain ⟨z,hz⟩ := hG.connected.preconnected.exists_adj_of_nontrivial w;
                        exact ⟨z,Finset.mem_univ _,hz⟩) hP hh hlo
      have F := forest_templateD1_line hG.isAcyclic (Finset.mem_univ v) (hfine η').1 adm hi hP
      have TF : T≤126/100*a+(1-Y)*(templateD1C+(16/100)/(r:ℚ))+
        Y*(templateD1C'+templateD1c'/(r:ℚ)) := by simpa only [T,dd] using F
      have HR := template_D1_final_error (hfine η').1 hY Ha HQ
        (QT.trans_le (add_le_add TF (div_le_div_of_nonneg_right η' R.le)))
      exact HR.2
    · exact (show (62:ℕ)≤71 by decide).trans ((hfine η').2 rr)
  · by_cases rr : row=0
    · have dd : d=1 := by
        have L := congrArg Fin.val rr
        change min (d-1) 4=0 at L
        omega
      obtain ⟨Qcap,Ylo⟩ := show Q<823/1000 ∧ 774/1000<Y from by simpa only [rr,ite_true] using htop
      have hlo : (774/1000)*P<vertexMomentL G D v r 1 := (lt_div_iff₀ hP).mp Ylo
      have hh (w : Fin n) (hw : w∈D) : vertexMomentL G D w r 1<(823/1000)*P :=
        (div_lt_iff₀ hP).mp ((c1Sigma_le_Q (by omega) hP w).trans_lt Qcap)
      haveI : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩⟩
      have hi := forest_link_isolated_card_le_three hG.isAcyclic (by omega) adm (Finset.mem_univ v)
        (fun w hw => by obtain ⟨z,hz⟩ := hG.connected.preconnected.exists_adj_of_nontrivial w;
                        exact ⟨z,Finset.mem_univ _,hz⟩) hP hh hlo
      have F := forest_templateD1_line hG.isAcyclic (Finset.mem_univ v) (hfine η').1 adm hi hP
      have TF : T≤126/100*a+(1-Y)*(templateD1C+(16/100)/(r:ℚ))+
        Y*(templateD1C'+templateD1c'/(r:ℚ)) := by simpa only [T,dd] using F
      exact (template_D1_final_error (hfine η').1 hY Ha HQ
        (QT.trans_le (add_le_add TF (div_le_div_of_nonneg_right η' R.le)))).1
    · simpa only [if_neg rr] using htop

#print axioms tree_large_template_R1_except_order

end HTTrees.Exterior
