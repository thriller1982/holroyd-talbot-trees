module

public import HTTrees.ExteriorAtomicTelescope
public import HTTrees.GenericForestSeries
public import HTTrees.CentralQuotaForest
public import HTTrees.AtomicComplementaryQuota
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

private theorem shifted_vertex_slice_le {P : Finset (Finset ℕ)} (hP : ShiftedFaces P)
    (k q y : ℕ) (hqy : q ≤ y) :
    ((shiftedPattern P q k ∅).filter (fun A => y∈A)).card ≤
      ((shiftedPattern P q k ∅).filter (fun A => q∈A)).card := by
  classical
  rcases eq_or_lt_of_le hqy with rfl|hlt
  · exact le_rfl
  let f (A : Finset ℕ) := if q∈A then A else insert q (A.erase y)
  have hqny : q≠y := hlt.ne
  apply Finset.card_le_card_of_injOn f
  · intro A hA
    obtain ⟨hA,hy⟩ := Finset.mem_filter.mp hA
    by_cases hq : q∈A
    · exact Finset.mem_filter.mpr ⟨by simpa [f,hq] using hA,by simp [f,hq]⟩
    · obtain ⟨H,hcut⟩ := Finset.mem_filter.mp hA
      obtain ⟨H,hk⟩ := Finset.mem_filter.mp H
      simp only [f,ite_eq_right hq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hP A H hlt hy hq,?_⟩,?_⟩,Finset.mem_insert_self _ _⟩
      · rw [Finset.card_insert_of_notMem (fun H => hq (Finset.mem_erase.mp H).2),
          Finset.card_erase_of_mem hy,hk]
        have := Finset.card_pos.mpr ((show A.Nonempty from ⟨y,hy⟩))
        omega
      · apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨hzA,hzq⟩ := Finset.mem_inter.mp hz
        rcases Finset.mem_insert.mp hzA with rfl|hzA
        · exact Nat.lt_irrefl _ (Finset.mem_range.mp hzq)
        · exact Finset.notMem_empty z (hcut ▸ Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hzA).2,hzq⟩)
  · intro A hA B hB E
    have hyA := (Finset.mem_filter.mp hA).2
    have hyB := (Finset.mem_filter.mp hB).2
    by_cases hqA : q∈A <;> by_cases hqB : q∈B
    · simpa only [f,ite_eq_left hqA,ite_eq_left hqB] using E
    · simp only [f,ite_eq_left hqA,ite_eq_right hqB] at E
      have H : y∉insert q (B.erase y) := by simp [hqny.symm]
      exact False.elim (H (E ▸ hyA))
    · simp only [f,ite_eq_left hqB,ite_eq_right hqA] at E
      have H : y∉insert q (A.erase y) := by simp [hqny.symm]
      exact False.elim (H (E.symm ▸ hyB))
    · simp only [f,ite_eq_right hqA,ite_eq_right hqB] at E
      have X := congrArg (fun T => insert y (T.erase q)) E
      simpa only [Finset.erase_insert (fun H => hqA (Finset.mem_erase.mp H).2),
        Finset.erase_insert (fun H => hqB (Finset.mem_erase.mp H).2),
        Finset.insert_erase hyA,Finset.insert_erase hyB] using X

theorem shifted_first_available_at_least_average {P : Finset (Finset ℕ)} (hP : ShiftedFaces P)
    {n q k : ℕ} (hN : ∀ A∈P, A⊆Finset.range n) :
    k*(shiftedPattern P q k ∅).card  ≤
      n*((shiftedPattern P q k ∅).filter (fun A => q∈A)).card := by
  classical
  let S := shiftedPattern P q k ∅
  let r (A : Finset ℕ) (i : ℕ) := i∈A
  have E := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=S) (t:=Finset.range n) r
  have H (A : Finset ℕ) (hA : A∈S) : ((Finset.range n).bipartiteAbove r A).card=k := by
    obtain ⟨hA,hk⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hA).1
    have E' : (Finset.range n).bipartiteAbove r A=A := by
      ext z
      rw [Finset.mem_bipartiteAbove]
      exact ⟨fun h => h.2,fun hx => ⟨hN A hA hx,hx⟩⟩
    rw [E',hk]
  rw [Finset.sum_congr rfl H,Finset.sum_const,nsmul_eq_mul] at E
  change S.card*k=∑ b∈Finset.range n,(S.bipartiteBelow r b).card at E
  rw [Nat.mul_comm k S.card,E]
  calc
    _  ≤  ∑ _i∈Finset.range n, (S.filter (fun A => q∈A)).card := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hiq : q ≤ i
      · exact shifted_vertex_slice_le hP k q i hiq
      · have HX : S.bipartiteBelow r i=∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro A ha
          rw [Finset.mem_bipartiteBelow] at ha
          obtain ⟨ha,hi⟩ := ha
          exact Finset.notMem_empty i ((Finset.mem_filter.mp ha).2 ▸
            Finset.mem_inter.mpr ⟨hi,Finset.mem_range.mpr (by omega)⟩)
        rw [HX,Finset.card_empty]
        omega
    _ = _ := by simp [S]

theorem shifted_first_after_two_pattern (P : Finset (Finset ℕ)) (k : ℕ) :
    (shiftedPattern P 2 k ∅).filter (fun A => 2∈A)=shiftedPattern P 3 k {2} := by
  ext A
  simp only [shiftedPattern,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hA,h₂⟩,h⟩
    refine ⟨hA,?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨hx,h₃⟩ := Finset.mem_inter.mp hx
      apply Finset.mem_singleton.mpr
      have H := Finset.mem_range.mp h₃
      by_contra hn
      have hn' := Finset.mem_inter.mpr ⟨hx,Finset.mem_range.mpr (by omega : x<2)⟩
      exact Finset.notMem_empty x (h₂ ▸ hn')
    · intro hx
      rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_inter.mpr ⟨h,by decide⟩
  · rintro ⟨hA,hx⟩
    refine ⟨⟨hA,?_⟩,(Finset.mem_inter.mp (hx.symm ▸ Finset.mem_singleton_self 2)).1⟩
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x h'
    obtain ⟨h',h₂⟩ := Finset.mem_inter.mp h'
    have h₃ : x∈A∩Finset.range 3 := Finset.mem_inter.mpr ⟨h',Finset.mem_range.mpr (by
      have := Finset.mem_range.mp h₂
      omega)⟩
    have E := Finset.mem_singleton.mp (hx ▸ h₃)
    exact (Nat.not_lt_of_ge E.ge) (Finset.mem_range.mp h₂)

theorem forest_first_two_omitted_prefix_mass {n k : ℕ} (hk : 0<k)
    {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic) {J : Finset (Fin n)}
    (hm : MinRankOn G J (2*k+3)) :
    let H := numeratorNormalize (2*k+2) (geom (-1)*independenceSeries G J X)
    0<quotaWeight H k (k+1) ∧
    ∀ c : ℚ, 2/3<c → c ≤ 1 → (k : ℚ)/n*quotaWeight H k (k+1) ≤ atomicQuotaMass H k (k+1) c := by
  let P := genericForestFaceFamily G J
  have hP (A : Finset ℕ) (hA : A∈P) : A⊆Finset.range n := by
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hA
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr i.isLt
  have H := shifted_first_available_at_least_average
    (genericForestFaceFamily_shifted G J) (k:=k) (q:=2) hP
  rw [shifted_first_after_two_pattern] at H
  have hm' : MinRankOn G J (k+(k+3)) := by convert hm using 1; omega
  have E := genericForestFaceFamily_pattern_count hG J (k:=k) (b:=k+3) (q:=2)
    hm' (S:=∅) (Finset.empty_subset _) (by simp) (by simp)
  have E' := genericForestFaceFamily_pattern_count hG J (k:=k) (b:=k+3) (q:=3)
    hm' (S:={2}) (by simp) (by simpa only [Finset.card_singleton] using Nat.one_le_of_lt hk) (by simp)
  simp only [Finset.card_empty,Nat.sub_zero,show k+3-2=k+1 by omega,
    show k+(k+3)=2*k+3 by omega] at E
  simp only [Finset.card_singleton,show 3-1=2 by decide,show k+3-2=k+1 by omega,
    show k+(k+3)=2*k+3 by omega] at E'
  have H' : (k : ℚ)*((shiftedPattern P 2 k ∅).card : ℚ) ≤
      (n : ℚ)*((shiftedPattern P 3 k {2}).card : ℚ) := by exact_mod_cast H
  rw [E,E'] at H'
  rw [numeratorNormalize_geom_neg_mul,numeratorNormalize_independence,
    show 2*k+2+1=2*k+3 by omega]
  let S := forestH G J (↑(2*k+3 : ℕ) : ℤ)
  have Hnn : CoeffNN S := coeffNN_forestH hG (m:=↑(2*k+3 : ℕ)) (by simpa only [IsAdmissible,Int.toNat_natCast] using hm)
  have Hpos : 0<quotaWeight S k (k+1) := by
    rw [quotaWeight_eq_sum_layers]
    have H0 : 0<atomicLayerWeight S k (k+1) 0 := by
      unfold atomicLayerWeight
      rw [forestH_coeff_zero_nat]
      exact mul_pos (by norm_num) (by exact_mod_cast Nat.choose_pos (by omega : k ≤ k-0+(k+1)))
    exact H0.trans_le (Finset.single_le_sum (f:=atomicLayerWeight S k (k+1))
      (fun i _ => mul_nonneg (Hnn i) (by positivity)) (by simp))
  refine ⟨Hpos,?_⟩
  intro c hc hc₁
  have Hn : (0:ℚ)<n := by
    have Hle := hm.le_domain_card.trans (Finset.card_le_univ J)
    simp only [Fintype.card_fin] at Hle
    exact_mod_cast (show 0<n by omega)
  have Hratio : (k : ℚ)/n*quotaWeight S k (k+1) ≤ quotaWeight S (k-1) (k+1) := by
    simpa only [div_mul_eq_mul_div] using ((div_le_iff₀ Hn).mpr (by linarith only [H']) :
      (k : ℚ)*quotaWeight S k (k+1)/n ≤ quotaWeight S (k-1) (k+1))
  have EH := atomicQuotaMass_half S (k-1) k
  rw [show k-1+1=k by omega] at EH
  exact Hratio.trans (EH ▸ atomicQuotaMass_mono Hnn k (k+1) (show (1/2:ℚ) ≤ c by linarith))

#print axioms shifted_first_available_at_least_average
#print axioms shifted_first_after_two_pattern
#print axioms forest_first_two_omitted_prefix_mass

end HTTrees.Exterior
