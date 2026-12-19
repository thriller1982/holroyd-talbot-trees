module

public import HTTrees.Section8Coverage
public import HTTrees.Section8AtomRows

@[expose] public section

namespace HTTrees.Section8

open HTTrees.Separation
open scoped BigOperators

theorem row_get_of (s : System) (f : ℕ → Int) (i : ℕ) (hi : i<s.width) :
    (rowOf s f).get i = f i := by
  simp [rowOf,Row.get,hi]

theorem row_get_add (s : System) (a b : Row s) {i : ℕ} (hi : i<s.width) :
    (a+b).get i = a.get i+b.get i := row_get_of s _ _ hi

theorem row_get_sub (s : System) (a b : Row s) {i : ℕ} (hi : i<s.width) :
    (a-b).get i = a.get i-b.get i := row_get_of s _ _ hi

theorem System.ordinary_index_lt (s : System) (j : Fin s.nvar) :
    j.val<s.width := by
  have H := j.isLt
  simp only [System.width]
  omega

theorem System.moment_index_lt (s : System) (g : Fin s.groups) (h : Fin 16) :
    s.nvar+g.val*16+h.val<s.width := by
  have G := g.isLt
  have H := h.isLt
  simp only [System.width]
  omega

def rowLinear (s : System) (a : Row s) (x : Fin s.nvar → ℚ)
    (L : Fin s.groups → Fin 16 → ℚ) : ℚ :=
  (∑ j, (a.get j.val : ℚ)*x j) +
    ∑ g, ∑ h, (a.get (s.nvar+g.val*16+h.val) : ℚ)*L g h

theorem rowLinear_add (s : System) (a b : Row s) (x : Fin s.nvar → ℚ)
    (L : Fin s.groups → Fin 16 → ℚ) :
    rowLinear s (a+b) x L = rowLinear s a x L + rowLinear s b x L := by
  simp only [rowLinear,row_get_add _ _ _ (s.ordinary_index_lt _),
    row_get_add _ _ _ (s.moment_index_lt _ _),Int.cast_add,add_mul,Finset.sum_add_distrib]
  ring

theorem rowLinear_sub (s : System) (a b : Row s) (x : Fin s.nvar → ℚ)
    (L : Fin s.groups → Fin 16 → ℚ) :
    rowLinear s (a-b) x L = rowLinear s a x L - rowLinear s b x L := by
  simp only [rowLinear,row_get_sub _ _ _ (s.ordinary_index_lt _),
    row_get_sub _ _ _ (s.moment_index_lt _ _),Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  ring

theorem rowLinear_ordinary (s : System) (i : Fin s.nvar)
    (x : Fin s.nvar → ℚ) (L : Fin s.groups → Fin 16 → ℚ) :
    rowLinear s (ordinary s i.val) x L = (scale:ℚ)*x i := by
  unfold rowLinear ordinary
  simp only [row_get_of _ _ _ (s.ordinary_index_lt _),row_get_of _ _ _ (s.moment_index_lt _ _),
    Int.cast_ite,Int.cast_zero,ite_mul,zero_mul,← Fin.ext_iff,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  have H (g : Fin s.groups) (h : Fin 16) : s.nvar+g.val*16+h.val ≠ i.val := by
    have := i.isLt
    omega
  simp [H]

theorem rowLinear_moment (s : System) (j : Fin 16) (c : Int) (g : Option Nat)
    (x : Fin s.nvar → ℚ) (L : Fin s.groups → Fin 16 → ℚ) :
    rowLinear s (moment s j.val c g) x L =
      (c:ℚ)*∑ k : Fin s.groups, if g=none ∨ g=some k.val then L k j else 0 := by
  unfold rowLinear moment
  simp only [row_get_of _ _ _ (s.ordinary_index_lt _),row_get_of _ _ _ (s.moment_index_lt _ _),
    Fin.isLt,ite_true,Int.cast_zero,zero_mul,Finset.sum_const_zero,zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have E (h : Fin 16) :
      s.nvar+k.val*16+h.val-s.nvar=k.val*16+h.val := by omega
  have H (h : Fin 16) : (k.val*16+h.val)%16=h.val := by have := h.isLt; omega
  have D (h : Fin 16) : (k.val*16+h.val)/16=k.val := by have := h.isLt; omega
  have N (h : Fin 16) : ¬s.nvar+k.val*16+h.val<s.nvar := by omega
  simp only [N,ite_false,E,H,D,Int.cast_ite,Int.cast_zero,ite_mul,zero_mul]
  by_cases G : g=none ∨ g=some k.val
  · simp only [G,and_true,← Fin.ext_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  · simp [G]

theorem leafRow_eq_rowLinear (s : System) (rows : Array (Row s))
    (w : Witness) (i : Fin w.size) (r : Row s) (hr : rows[w[i].1]?=some r)
    (x : Fin s.nvar → ℚ) (m : Fin s.groups × AtomIndex → ℚ)
    (L : Fin s.groups → Fin 16 → ℚ)
    (hl : ∀ g h, ∑ a, m (g,a) * normalizedEntry a h = L g h) :
    dot (fun j => (leafOrdinary s rows w i j : ℚ)) x +
        dot m (fun a => (leafAtom s atomColumns rows w i a : ℚ) /
          (leafDenom s atomColumns a : ℚ)) = rowLinear s r x L := by
  rw [atom_row_value s rows w i m L hl]
  change rows[(w[i.val]'i.isLt).1]? = some r at hr
  simp [dot,rowLinear,leafOrdinary,hr]

#print axioms rowLinear_moment
#print axioms leafRow_eq_rowLinear

end HTTrees.Section8
