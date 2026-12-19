module

public import HTTrees.ExteriorConcentration

@[expose] public section

namespace HTTrees.Exterior

variable {L V : Type*} [Field L] [CharZero L] [LinearOrder V]

def IsDegreeBoundary (G : SimpleGraph V) (D : Finset V) (a : V → L) (k : ℕ)
    (w : E L V) : Prop :=
  ∃ z ∈ degreeSpace G D (k+1), contraction a z = w

def HasDegreeHomology (G : SimpleGraph V) (D : Finset V) (a : V → L) (k : ℕ) : Prop :=
  ∃ w ∈ degreeSpace G D k, contraction a w = 0 ∧ ¬ IsDegreeBoundary G D a k w

private theorem homology_exact_of_ne_degree {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {a : V → L} (ha : ∀ x∈D, a x≠0) {j k : ℕ}
    (hj : HasDegreeHomology G D a j) (hjk : k≠j)
    {w : E L V} (hw : w∈degreeSpace G D k) (hc : contraction a w=0) :
    IsDegreeBoundary G D a k w := by
  obtain ⟨i,g,_,_,R⟩ := forest_full_support_single_generator hG a D ha
  obtain ⟨z,hz,hzc,hnb⟩ := hj
  have E : j=i := by
    by_contra e
    obtain ⟨c,p,hp,hc,he⟩ := R j z hz hzc
    exact hnb ⟨p,hp,by simpa [hc e] using he.symm⟩
  obtain ⟨c,p,hp,hc,he⟩ := R k w hw hc
  exact ⟨p,hp,by simpa [hc (E ▸ hjk)] using he.symm⟩

private theorem coord_zero_of_erase {G : SimpleGraph V} {D : Finset V} {x : V}
    {k : ℕ} {u : E L V} (hu : u∈degreeSpace G (D.erase x) k) : coordinate L x u=0 := by
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨s,hs,rfl⟩ := hw
    have H := (mem_degreeFaces.mp hs).1
    have hv : x∉s := fun h => (Finset.mem_erase.mp (H h)).1 rfl
    simp [hv]
  | zero => simp
  | add y z _ _ hy hz => simp [hy,hz]
  | smul c y _ hy => simp [hy]

private theorem coordinate_cycle_of_boundary_in_erase {G : SimpleGraph V} {D : Finset V}
    {x : V} {a : V → L} {k : ℕ} {w : E L V} (hw : w∈degreeSpace G D (k+1))
    (hdel : contraction a w∈degreeSpace G (D.erase x) k) :
    contraction a (coordinate L x w)=0 := by
  have H := coordinate_anticomm_contraction x a w
  rw [coord_zero_of_erase hdel,zero_eq_neg] at H
  exact H

private theorem coordinate_split_boundary {G : SimpleGraph V} {D : Finset V}
    {x : V} (hx : x∈D) {a : V → L} {k : ℕ} {w : E L V}
    (hw : w∈degreeSpace G D (k+1)) (hdel : contraction a w∈degreeSpace G (D.erase x) k) :
    IsDegreeBoundary G (D.erase x) a k (contraction a w - a x • coordinate L x w) := by
  let z := coordinate L x w
  have hz : z∈degreeSpace G (outsideClosed G D x) k := coordinate_mem_outsideClosed G D x k hw
  have hc : contraction a z=0 := coordinate_cycle_of_boundary_in_erase hw hdel
  have hix : coordinate L x (insertOperator L x z)=z := by
    have H := coordinate_insert x z
    rw [coordinate_zero_of_outsideClosed G D x _ hz,map_zero,add_zero] at H
    exact H
  have hi := contraction_insert a x z
  rw [hc,map_zero,add_zero] at hi
  refine ⟨w - insertOperator L x z,degreeSpace_mem_erase_of_coordinate_zero G D x _
    (Submodule.sub_mem _ hw (insertOperator_mem_of_outsideClosed G D hx hz)) ?_,?_⟩
  · rw [map_sub,hix,sub_self]
  · rw [map_sub,hi]

private theorem degreeBoundary_smul {G : SimpleGraph V} {D : Finset V} {a : V → L}
    {k : ℕ} {w : E L V} (h : IsDegreeBoundary G D a k w) (c : L) :
    IsDegreeBoundary G D a k (c • w) := by
  obtain ⟨p,hp,hp'⟩ := h
  exact ⟨c • p,Submodule.smul_mem _ c hp,by rw [map_smul,hp']⟩

private theorem degreeBoundary_add {G : SimpleGraph V} {D : Finset V} {a : V → L}
    {k : ℕ} {u w : E L V} (h : IsDegreeBoundary G D a k u)
    (h' : IsDegreeBoundary G D a k w) : IsDegreeBoundary G D a k (u+w) := by
  obtain ⟨p,hp,hp'⟩ := h
  obtain ⟨q,hq,hq'⟩ := h'
  exact ⟨p+q,Submodule.add_mem _ hp hq,by rw [map_add,hp',hq']⟩

private theorem link_scaled_boundary {G : SimpleGraph V} {D : Finset V} {x : V} {a : V → L}
    {k : ℕ} {w : E L V} (h : IsDegreeBoundary G (outsideClosed G D x) a k w) :
    IsDegreeBoundary G (D.erase x) a k (a x • w) := by
  obtain ⟨p,hp,hp'⟩ := degreeBoundary_smul h (a x)
  exact ⟨p,degreeSpace_mono G (fun y hy =>
    Finset.mem_erase.mpr ⟨(mem_outsideClosed.mp hy).2.1,(mem_outsideClosed.mp hy).1⟩) _ hp,hp'⟩

/-- If both the full-support forest and the deletion of one vertex have
nonzero homology, their homology degrees agree. -/
theorem forest_deletion_same_homology_degree {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {x : V} (hx : x∈D) {a : V → L} (ha : ∀ y∈D, a y≠0)
    {j k : ℕ} (hj : HasDegreeHomology G (D.erase x) a j)
    (hk : HasDegreeHomology G D a k) : j=k := by
  by_contra hjk
  have delA : ∀ y∈D.erase x, a y≠0 := fun y hy => ha y (Finset.mem_of_mem_erase hy)
  have linkA : ∀ y∈outsideClosed G D x, a y≠0 :=
    fun y hy => ha y (mem_outsideClosed.mp hy).1
  obtain ⟨u,hu,huc,hnU⟩ := hj
  obtain ⟨w,hw,hwc,hnW⟩ := hk
  obtain ⟨v,hv,hvc⟩ := homology_exact_of_ne_degree hG ha ⟨w,hw,hwc,hnW⟩ hjk
    (degreeSpace_mono G (Finset.erase_subset _ _) _ hu) huc
  have hvdel : contraction a v∈degreeSpace G (D.erase x) j := hvc ▸ hu
  let z := coordinate L x v
  have hz : z ∈ degreeSpace G (outsideClosed G D x) j := coordinate_mem_outsideClosed G D x _ hv
  have hzc : contraction a z=0 := coordinate_cycle_of_boundary_in_erase hv hvdel
  have hsplit : IsDegreeBoundary G (D.erase x) a j (u - a x • z) := by
    simpa only [hvc] using coordinate_split_boundary hx hv hvdel
  have zn : ¬ IsDegreeBoundary G (D.erase x) a j (a x • z) := by
    intro b
    apply hnU
    convert degreeBoundary_add hsplit b using 1
    exact (sub_add_cancel _ _).symm
  have Hlink : HasDegreeHomology G (outsideClosed G D x) a j :=
    ⟨z,hz,hzc,fun b => zn (link_scaled_boundary b)⟩
  have hdex : ∀ r, j≠r → ∀ t∈degreeSpace G (D.erase x) r,
      contraction a t=0 → IsDegreeBoundary G (D.erase x) a r t :=
    fun _ e _ ht htc => homology_exact_of_ne_degree hG delA ⟨u,hu,huc,hnU⟩ e.symm ht htc
  cases k with
  | zero =>
    have H := degreeSpace_mem_erase_of_coordinate_zero G D x 0 hw (contraction_degree_zero G D _ hw)
    obtain ⟨p,hp,hpc⟩ := hdex 0 hjk w H hwc
    exact hnW ⟨p,degreeSpace_mono G (Finset.erase_subset _ _) _ hp,hpc⟩
  | succ l =>
    let t := coordinate L x w
    have ht : t∈degreeSpace G (outsideClosed G D x) l := coordinate_mem_outsideClosed G D x _ hw
    have hwd : contraction a w∈degreeSpace G (D.erase x) l := by
      rw [hwc]
      exact Submodule.zero_mem _
    have htc : contraction a t=0 := coordinate_cycle_of_boundary_in_erase hw hwd
    have htB : IsDegreeBoundary G (outsideClosed G D x) a l t := by
      by_cases hlj : l=j
      · subst l
        obtain ⟨i,g,_,_,repr⟩ := forest_full_support_single_generator hG a _ linkA
        obtain ⟨c,p,hp,hc,he⟩ := repr j t ht htc
        by_cases c₀ : c=0
        · exact ⟨p,hp,by simpa [c₀] using he.symm⟩
        · have hb : IsDegreeBoundary G (D.erase x) a j (a x • t) := by
            have H := coordinate_split_boundary hx hw hwd
            rw [hwc,zero_sub] at H
            simpa only [neg_smul,one_smul,neg_neg] using degreeBoundary_smul H (-1)
          have pB : IsDegreeBoundary G (outsideClosed G D x) a j (contraction a p) :=
            ⟨p,hp,rfl⟩
          have HB := degreeBoundary_add hb (degreeBoundary_smul (link_scaled_boundary pB) (-1))
          have E : a x • t + (-1 : L) • (a x • contraction a p) = c • (a x • g) := by
            rw [he,smul_add,smul_comm (a x) c]
            simp
          rw [E] at HB
          have gB : IsDegreeBoundary G (D.erase x) a j (a x • g) := by
            simpa only [smul_smul,← mul_assoc,inv_mul_cancel₀ c₀,one_mul] using degreeBoundary_smul HB c⁻¹
          apply (zn _).elim
          obtain ⟨b,q,hq,_,hZ⟩ := repr j z hz hzc
          rw [hZ,smul_add,smul_comm (a x) b]
          exact degreeBoundary_add (degreeBoundary_smul gB b) (link_scaled_boundary ⟨q,hq,rfl⟩)
      · exact homology_exact_of_ne_degree hG linkA Hlink hlj ht htc
    obtain ⟨p,hp,hpc⟩ := htB
    let P := -(insertOperator L x p)
    have hP : P∈degreeSpace G D (l+1+1) :=
      Submodule.neg_mem _ (insertOperator_mem_of_outsideClosed G D hx hp)
    have hPx : coordinate L x P = -p := by
      have H := coordinate_insert x p
      rw [coordinate_zero_of_outsideClosed G D x _ hp,map_zero,add_zero] at H
      rw [show P = -(insertOperator L x p) from rfl, map_neg,H]
    have hR : w-contraction a P∈degreeSpace G (D.erase x) (l+1) :=
      degreeSpace_mem_erase_of_coordinate_zero G D x _ (Submodule.sub_mem _ hw
        (contraction_mem_degreeSpace G D a (l+1) hP))
        (by rw [map_sub,coordinate_anticomm_contraction,hPx,map_neg,neg_neg,hpc,sub_self])
    have hRc : contraction a (w-contraction a P)=0 := by
      rw [map_sub,hwc,contraction_sq_eq_zero,sub_zero]
    obtain ⟨q,hq,hqc⟩ := hdex (l+1) hjk _ hR hRc
    apply hnW
    refine ⟨P+q,Submodule.add_mem _ hP (degreeSpace_mono G (Finset.erase_subset _ _) _ hq),?_⟩
    rw [map_add,hqc]
    abel

#print axioms forest_deletion_same_homology_degree

end HTTrees.Exterior
