module

public import HTTrees.SpectralCoverReplay

@[expose] public section

namespace HTTrees.SpectralCert

open Separation

def check2 (a : Expr (Fin 2)) (B : Box (Fin 2)) : Bool :=
  match a.enclosure B with
  | none => false
  | some A =>
    if 0<A.1.1 then true else decide
      (mag (A.2 0)*radius B 0+mag (A.2 1)*radius B 1 < a.eval (midpoint B))

def check3 (a : Expr (Fin 3)) (B : Box (Fin 3)) : Bool :=
  match a.enclosure B with
  | none => false
  | some A =>
    if 0<A.1.1 then true else decide
      (mag (A.2 0)*radius B 0+mag (A.2 1)*radius B 1+mag (A.2 2)*radius B 2 < a.eval (midpoint B))

theorem check2_eq (a : Expr (Fin 2)) (B : Box (Fin 2)) :
    check2 a B = certifiedPositive a B := by
  unfold check2 certifiedPositive
  split
  · simp_all
  · simp only [Fin.sum_univ_two]
    split <;> simp_all

theorem check3_eq (a : Expr (Fin 3)) (B : Box (Fin 3)) :
    check3 a B = certifiedPositive a B := by
  unfold check3 certifiedPositive
  split
  · simp_all
  · simp only [Fin.sum_univ_three,add_assoc]
    split <;> simp_all

#print axioms check2_eq
#print axioms check3_eq
end HTTrees.SpectralCert
