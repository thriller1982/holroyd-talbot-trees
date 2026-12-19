module

public import HTTrees.ContractionDepthTower

@[expose] public section

namespace HTTrees.ExactCover

open Cardinal

universe u

variable {F L V M : Type u} [Field F] [Field L] [Algebra F L]
  [DecidableEq V] [AddCommGroup M] [Module L M]

def GradedContractionSystem.sup (C D : GradedContractionSystem L V M)
    (h : C.contract=D.contract) : GradedContractionSystem L V M where
  piece k := C.piece k ⊔ D.piece k
  contract := C.contract
  prev b k x hx := by
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    refine Submodule.mem_sup.mpr ⟨C.contract b y,C.prev b k y hy,
      C.contract b z,?_ ,(map_add _ _ _).symm⟩
    rw [h]
    exact D.prev b k z hz
  zero b x hx := by
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,C.zero b y hy,h,D.zero b z hz,add_zero]
  sq := C.sq
  anti := C.anti

/-- Under a common contracting differential, the sum has the same depth
if its intersection loses at most one unit of depth. -/
theorem GradedContractionSystem.sup_depth_of_inf
    (C D E : GradedContractionSystem L V M) (hCD : C.contract = D.contract)
    (hCE : C.contract = E.contract) (hE : ∀ j, E.piece j = C.piece j ⊓ D.piece j)
    (A : Finset V) {d : ℕ} (hd : d≤A.card)
    (hC : C.HasDepth F A d) (hD : D.HasDepth F A d) (hI : E.HasDepth F A (d-1)) :
    (C.sup D hCD).HasDepth F A d := by
  intro b j hj ht x hx
  obtain ⟨hx,hxc⟩ := mem_cycleSpace.mp hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  change C.contract b (y+z)=0 at hxc
  have he : C.contract b y+C.contract b z=0 := by simpa only [map_add] using hxc
  have HI : ∃ t∈E.piece j, C.contract b t=C.contract b y := by
    cases j with
    | zero => exact ⟨0,Submodule.zero_mem _,by rw [map_zero,C.zero b y hy]⟩
    | succ k =>
      have hk : k<d-1 := by omega
      have hk' : ((A.card-(d-1)+k : ℕ) : Cardinal) <
        Algebra.trdeg F (IntermediateField.adjoin F (b '' (A : Set V))) := by
        simpa only [show A.card-(d-1)+k=A.card-d+(k+1) by omega] using ht
      have H : C.contract b y∈E.piece k := by
        rw [hE]
        exact ⟨C.prev b k y hy,by
          rw [eq_neg_of_add_eq_zero_left he,hCD]
          exact Submodule.neg_mem _ (D.prev b k z hz)⟩
      have Hz : E.contract b (C.contract b y)=0 := by rw [← hCE,C.sq]
      obtain ⟨t,ht,hte⟩ := hI b k hk hk' _ (mem_cycleSpace.mpr ⟨H,Hz⟩)
      exact ⟨t,ht,by rwa [← hCE] at hte⟩
  obtain ⟨t,ht',htb⟩ := HI
  have hti : t∈C.piece j ∧ t∈D.piece j := Submodule.mem_inf.mp (hE j ▸ ht')
  have hyc : C.contract b (y-t)=0 := by rw [map_sub,htb,sub_self]
  have hzc : D.contract b (z+t)=0 := by
    rw [← hCD,map_add,htb,add_comm]
    exact he
  obtain ⟨p,hp,hpc⟩ := hC b j hj ht _ (mem_cycleSpace.mpr ⟨Submodule.sub_mem _ hy hti.1,hyc⟩)
  obtain ⟨q,hq,hqc⟩ := hD b j hj ht _ (mem_cycleSpace.mpr ⟨Submodule.add_mem _ hz hti.2,hzc⟩)
  refine ⟨p+q,Submodule.mem_sup.mpr ⟨p,hp,q,hq,rfl⟩,?_⟩
  change C.contract b (p+q)=y+z
  rw [map_add,hpc,show C.contract b q=z+t by rwa [hCD]]
  abel

#print axioms GradedContractionSystem.sup_depth_of_inf

end HTTrees.ExactCover
