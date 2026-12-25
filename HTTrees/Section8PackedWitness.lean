module

public import HTTrees.Section8PackBounds
public import HTTrees.Section8AtomRows

@[expose] public section

namespace HTTrees.Section8

open HTTrees.Separation
open scoped BigOperators
set_option exponentiation.threshold 512

def adjusted (gain pen : Int) (v : Fin 16→Int) (h : Fin 16) : Int :=
  10000000*v h-(if h=0 then (10000000*pen+gain) else 0)

def packSlack (c : Fin 16→Int) (b : ℕ) : Int :=
  (laneMask 280 256 : Int) + ∑ h : Fin 16, c h*encodedMoment 281 b h.val

theorem packed_witness_column {c : Fin 16→Int} (hc : ∀ h, |c h|≤(2:Int)^110)
    {b a : ℕ} (hb : b<3) (ha : a<256)
    (ok : (packSlack c b).toNat &&& laneMask 280 256 = laneMask 280 256) :
    0≤∑ h : Fin 16,c h*(momentGrid b h.val)[a]?.getD 0 := by
  let f (h : Fin 16) (i : ℕ) := (momentGrid b h.val)[i]?.getD 0
  let S (i : ℕ) := ∑ h : Fin 16,c h*f h i
  have E : packSlack c b=packInt 281 256 (fun i => (2:Int)^280+S i) := by
    unfold packSlack
    simp only [encodedMoment_packInt]
    exact packed_linear_slack 280 256 f c
  have B (i : ℕ) (H : i<256) : -((2:Int)^279)≤S i ∧ S i≤(2:Int)^279 := by
    have T (h : Fin 16) : |c h*f h i|≤(2:Int)^275 := by
      rw [abs_mul,show (2:Int)^275=(2:Int)^110*(2:Int)^165 by norm_num]
      exact mul_le_mul (hc h) (momentGrid_entry_abs_le b h.val i hb H)
        (abs_nonneg _) (by positivity)
    have U := signed_sum_bounds Finset.univ ((2:Int)^275) (fun h => c h*f h i)
      (fun h _ => abs_le.mp (T h))
    change _ ≤ S i ∧ S i≤_ at U
    simpa [show 16*(2:Int)^275=(2:Int)^279 by norm_num] using U
  have L (i : ℕ) (H : i<256) : -(2:Int)^280≤S i := ((B i H).1.trans' (by norm_num))
  have U (i : ℕ) (H : i<256) : S i<(2:Int)^280 := (B i H).2.trans_lt (by norm_num)
  exact signed_pack_nonneg 280 256 S L U _ E ok a ha

theorem atomColumns_entry_flat (b i : ℕ) (h : Fin 16) (hb : b<3) (hi : i<256) :
    ((atomColumns[256*b+i]?.getD #[])[h.val]?.getD 0) = (momentGrid b h.val)[i]?.getD 0 := by
  have E := atomColumns_entry b (i/16) (i%16) h.val hb (by omega) (by omega) h.isLt
  have F : 16*(i/16)+i%16=i := by omega
  simpa only [chartEntry,F] using E

theorem adjusted_to_slack (gain pen : Int) (v A : Fin 16→Int) :
    (∑ h : Fin 16, adjusted gain pen v h * A h) =
      10000000 * (∑ h : Fin 16, v h * A h) - (10000000*pen+gain)*A 0 := by
  simp only [adjusted,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- Every checked group and every checked chart validates the original
Farkas leaf, with no numerical trust assumptions. -/
theorem leafVerified_of_bitPack (s : System) (rows : Array (Row s))
    (w : Witness) (gain pen : Int) (v : Fin s.groups→Fin 16→Int)
    (hw : ∀ i : Fin w.size, w[i].1<rows.size ∧ 0<leafWeight w i)
    (hgain : gain=leafGain w) (hg : 0<gain)
    (hp : pen=intPenalty (intWeighted (leafWeight w) (leafOrdinary s rows w)))
    (hv : v=compressedMoments s rows w)
    (hsmall : ∀ g h, |adjusted gain pen (v g) h|≤(2:Int)^110)
    (check : ∀ (g : Fin s.groups) (b : Fin 3),
      (packSlack (adjusted gain pen (v g)) b.val).toNat &&& laneMask 280 256 = laneMask 280 256) :
    LeafVerified s atomColumns rows w := by
  apply leafVerified_of_compressed s atomColumns rows w gain pen v hw hgain hg hp hv
    (leafDenom_atomColumns_pos s)
  rintro ⟨g,i⟩
  have hi : i.val<768 := by simpa only [atomColumns_size] using i.isLt
  let b : Fin 3 := ⟨i.val/256,by omega⟩
  let a := i.val%256
  have ha : a<256 := Nat.mod_lt _ (by decide)
  have EA : 256*b.val+a=i.val := by dsimp [b,a]; omega
  have U := packed_witness_column (hsmall g) b.isLt ha (check g b)
  let A (h : Fin 16) := atomEntry i h
  have Z (h : Fin 16) : (momentGrid b.val h.val)[a]?.getD 0 = A h := by
    have H := atomColumns_entry_flat b.val a h b.isLt ha
    rw [EA,Array.getElem?_eq_getElem i.isLt,Option.getD_some] at H
    exact H.symm
  simp only [Z,adjusted_to_slack] at U
  exact sub_nonneg.mp U

#print axioms leafVerified_of_bitPack

end HTTrees.Section8
