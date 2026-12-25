module

public import HTTrees.BoxCover
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace HTTrees.SpectralCert

abbrev Ivl := ℚ×ℚ

def In (x : ℚ) (a : Ivl) : Prop := a.1 ≤ x ∧ x ≤ a.2
def point (x : ℚ) : Ivl := (x,x)
def iadd (a b : Ivl) : Ivl := (a.1+b.1,a.2+b.2)
def ineg (a : Ivl) : Ivl := (-a.2,-a.1)
def imul (a b : Ivl) : Ivl :=
  (min (min (a.1*b.1) (a.1*b.2)) (min (a.2*b.1) (a.2*b.2)),
    max (max (a.1*b.1) (a.1*b.2)) (max (a.2*b.1) (a.2*b.2)))
def iinv (a : Ivl) : Ivl := (a.2⁻¹,a.1⁻¹)
def ipos (a : Ivl) : Ivl := (max 0 a.1,max 0 a.2)
def islope (a : Ivl) : Ivl := if a.2 ≤ 0 then point 0 else if 0 ≤ a.1 then point 1 else (0,1)
def sameSign (a : Ivl) : Prop := 0 < a.1 ∨ a.2 < 0

theorem mem_point (x : ℚ) : In x (point x) := ⟨le_rfl,le_rfl⟩
theorem mem_iadd {x y : ℚ} {a b : Ivl} (hx : In x a) (hy : In y b) :
    In (x+y) (iadd a b) := ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩
theorem mem_ineg {x : ℚ} {a : Ivl} (hx : In x a) :
    In (-x) (ineg a) := ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩
theorem mem_ipos {x : ℚ} {a : Ivl} (hx : In x a) : In (max 0 x) (ipos a) :=
  ⟨max_le_max_left 0 hx.1,max_le_max_left 0 hx.2⟩

private theorem fixed_mul_lower {lo hi x y : ℚ} (hl : lo ≤ x) (hh : x ≤ hi) :
    min (lo*y) (hi*y) ≤ x*y := by
  by_cases e : 0 ≤ y
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl e)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hh (le_of_not_ge e))
private theorem fixed_mul_upper {lo hi x y : ℚ} (hl : lo ≤ x) (hh : x ≤ hi) :
    x*y ≤ max (lo*y) (hi*y) := by
  by_cases e : 0 ≤ y
  · exact (mul_le_mul_of_nonneg_right hh e).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right hl (le_of_not_ge e)).trans (le_max_left _ _)

theorem mem_imul {x y : ℚ} {a b : Ivl} (hx : In x a) (hy : In y b) : In (x*y) (imul a b) := by
  have P₁ := fixed_mul_lower hy.1 hy.2 (y:=a.1)
  have P₂ := fixed_mul_lower hy.1 hy.2 (y:=a.2)
  have Q₁ := fixed_mul_upper hy.1 hy.2 (y:=a.1)
  have Q₂ := fixed_mul_upper hy.1 hy.2 (y:=a.2)
  constructor
  · exact (min_le_min (by simpa only [mul_comm] using P₁) (by simpa only [mul_comm] using P₂)).trans
      (fixed_mul_lower hx.1 hx.2)
  · exact (fixed_mul_upper hx.1 hx.2).trans
      (max_le_max (by simpa only [mul_comm] using Q₁) (by simpa only [mul_comm] using Q₂))

theorem mem_iinv {x : ℚ} {a : Ivl} (hx : In x a) (h : sameSign a) : In (x⁻¹) (iinv a) := by
  rcases h with hp|hn
  · exact ⟨inv_anti₀ (hp.trans_le hx.1) hx.2,inv_anti₀ hp hx.1⟩
  · have hh : In (-x) (ineg a) := mem_ineg hx
    have H₁ := inv_anti₀ (neg_pos.mpr (hx.2.trans_lt hn)) hh.2
    have H₂ := inv_anti₀ (neg_pos.mpr hn) hh.1
    change (-x)⁻¹ ≤ (-a.2)⁻¹ at H₂
    change (-a.1)⁻¹ ≤ (-x)⁻¹ at H₁
    simp only [inv_neg,neg_le_neg_iff] at H₁ H₂
    exact ⟨H₂,H₁⟩

theorem sameSign_nonzero {a : Ivl} {x : ℚ} (h : sameSign a) (hx : In x a) : x≠0 := by
  rcases h with ht|ht
  · exact (ht.trans_le hx.1).ne'
  · exact (hx.2.trans_lt ht).ne

theorem sameSign_mul_self_of_point {a : Ivl} {x : ℚ} (h : sameSign a) (hx : In x a) :
    sameSign (imul a a) := by
  left
  change 0<min (min (a.1*a.1) (a.1*a.2)) (min (a.2*a.1) (a.2*a.2))
  have va := hx.1.trans hx.2
  simp only [lt_min_iff]
  rcases h with h|h
  · exact ⟨⟨mul_pos h h,mul_pos h (h.trans_le va)⟩,
      ⟨mul_pos (h.trans_le va) h,mul_pos (h.trans_le va) (h.trans_le va)⟩⟩
  · exact ⟨⟨mul_pos_of_neg_of_neg (va.trans_lt h) (va.trans_lt h),mul_pos_of_neg_of_neg (va.trans_lt h) h⟩,
      ⟨mul_pos_of_neg_of_neg h (va.trans_lt h),mul_pos_of_neg_of_neg h h⟩⟩

theorem secant_pos {a : Ivl} {x y : ℚ} (hx : In x a) (hy : In y a) :
    ∃ c, In c (islope a) ∧ max 0 x-max 0 y=(x-y)*c := by
  by_cases hh : a.2 ≤ 0
  · exact ⟨0,by simp [islope,hh,mem_point],by simp [max_eq_left (hx.2.trans hh),max_eq_left (hy.2.trans hh)]⟩
  by_cases hl : 0 ≤ a.1
  · exact ⟨1,by simp [islope,hh,hl,mem_point],by simp [max_eq_right (hl.trans hx.1),max_eq_right (hl.trans hy.1)]⟩
  have step (u v : ℚ) (h : u ≤ v) : 0 ≤ max 0 v-max 0 u ∧ max 0 v-max 0 u ≤ v-u := by
    constructor
    · exact sub_nonneg.mpr (max_le_max_left 0 h)
    · by_cases hu : 0 ≤ u
      · rw [max_eq_right hu,max_eq_right (hu.trans h)]
      · rw [max_eq_left (le_of_not_ge hu)]
        exact le_trans (sub_zero _).le (by
          rw [max_le_iff]
          constructor <;> linarith)
  have I : islope a=(0,1) := by simp [islope,hh,hl]
  rw [I]
  by_cases H : x=y
  · subst y
    exact ⟨0,⟨le_rfl,by norm_num⟩,by simp⟩
  rcases lt_or_gt_of_ne H with H|H
  · have P := sub_pos.mpr H
    obtain ⟨h0,h1⟩ := step x y H.le
    refine ⟨(max 0 y-max 0 x)/(y-x),⟨div_nonneg h0 P.le,(div_le_iff₀ P).mpr (by simpa using h1)⟩,?_⟩
    field_simp [P.ne']
    ring
  · have P := sub_pos.mpr H
    obtain ⟨h0,h1⟩ := step y x H.le
    refine ⟨(max 0 x-max 0 y)/(x-y),⟨div_nonneg h0 P.le,(div_le_iff₀ P).mpr (by simpa using h1)⟩,?_⟩
    field_simp [P.ne']

#print axioms secant_pos
end HTTrees.SpectralCert
