module

public import HTTrees.ForestComponentFamily
public import HTTrees.FourVertexArmGraph

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

variable {V : Type*} [DecidableEq V]

/-- Graph data of one outward arm at its natural normalization. -/
structure ForestArmModel (G : SimpleGraph V) (D : Finset V) (v : V)
    (k : ArmKind) (m : ℤ) : Prop where
  root_mem : v ∈ D
  tight_with_root : ∃ t, MaximalIn G D t ∧ v ∈ t ∧ (t.card : ℤ) = m
  series : forestH G D m = k.P
  erase_series : forestH G (D.erase v) m = k.R
  index : (D.card : ℚ)-m = k.rIndex+1

theorem ForestArmModel.of_star {G : SimpleGraph V} {D : Finset V} {v : V}
    (h : StarDomain G D v) {k : ℕ} (hk : (D.erase v).card = k+1) :
    ForestArmModel G D v (.star k) 1 := by
  refine ⟨h.mem_centre,⟨{v},⟨by simpa using h.mem_centre,?_,?_⟩,by simp,by simp⟩,
    StarDomain.forestH_one h hk,?_,?_⟩
  · intro a ha b hb hn
    change a ∈ ({v} : Finset V) at ha
    change b ∈ ({v} : Finset V) at hb
    exact False.elim (hn ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm))
  · intro y hy hyn
    exact ⟨v,Finset.mem_singleton_self _,(h.centre_adj y
      (Finset.mem_erase.mpr ⟨fun e => hyn (Finset.mem_singleton.mpr e),hy⟩)).symm⟩
  · have H := scaleAt_nat 1
    change scaleAt 1 = (1-X : ℚ⟦X⟧)^1 at H
    change forestH G (D.erase v) 1 = geom 1^k
    rw [forestH,H,independenceSeries_edgeless G (D.erase v) h.leaves_edgeless ratio,
      one_add_ratio_eq_geom,hk,pow_one,pow_succ',← mul_assoc,q_mul_geom,one_mul]
  · have hc := Finset.card_erase_add_one h.mem_centre
    rw [hk] at hc
    change (D.card : ℚ)-((1 : ℤ) : ℚ) = (k : ℚ)+1
    rw [← hc,Nat.cast_add,Nat.cast_add]
    norm_num

theorem ForestArmModel.of_path_four {G : SimpleGraph V} {a b c d : V}
    (h : PathFourLabel G a b c d) :
    ForestArmModel G {b,a,c,d} b .path4 2 := by
  obtain ⟨hP,hR⟩ := path_four_attachment_factors h
  obtain ⟨_,_,t,ht,htb,htc⟩ := path_four_attachment_rank h
  refine ⟨Finset.mem_insert_self _ _,⟨t,ht,htb,by exact_mod_cast htc⟩,hP,hR,?_⟩
  have hc : ({b,a,c,d} : Finset V).card = 4 := by
    have H₁ : b ∉ ({a,c,d} : Finset V) := by simp [h.ab.ne.symm,h.bc.ne,h.nb]
    have H₂ : a ∉ ({c,d} : Finset V) := by simp [h.na,h.nc]
    have H₃ : c ∉ ({d} : Finset V) := by simp [h.cd.ne]
    rw [Finset.card_insert_of_notMem H₁,Finset.card_insert_of_notMem H₂,
      Finset.card_insert_of_notMem H₃,Finset.card_singleton]
  rw [hc]
  norm_num [ArmKind.rIndex]

#print axioms ForestArmModel.of_star
#print axioms ForestArmModel.of_path_four

end HTTrees.ForestAnalytic
