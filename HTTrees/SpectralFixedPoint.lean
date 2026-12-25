module

public import HTTrees.SpectralFastCheck
public import Mathlib.Data.Rat.Floor

@[expose] public section

namespace HTTrees.SpectralCert

/-- Fixed precision integer representation of rational interval bounds. -/
abbrev Fixed := Int × Int

def precision : ℕ := 1099511627776

def fixedVal (n : Int) : ℚ := (n:ℚ)/precision

def fixedIvl (a : Fixed) : Ivl := (fixedVal a.1,fixedVal a.2)

def fixedLo (x : ℚ) : Int := (x*(precision:ℚ)).floor
def fixedHi (x : ℚ) : Int := ⌈x*(precision:ℚ)⌉

def fixedOut (a : Ivl) : Fixed := (fixedLo a.1,fixedHi a.2)

theorem precision_pos : 0<(precision:ℚ) := by norm_num [precision]

theorem fixedLo_le (x : ℚ) : fixedVal (fixedLo x) ≤ x := by
  apply (div_le_iff₀ precision_pos).mpr
  exact Int.floor_le (x*(precision:ℚ))

theorem fixedHi_ge (x : ℚ) : x ≤ fixedVal (fixedHi x) := by
  apply (le_div_iff₀ precision_pos).mpr
  exact Int.le_ceil (x*(precision:ℚ))

theorem fixedOut_sound {x : ℚ} {a : Ivl} (hx : In x a) :
    In x (fixedIvl (fixedOut a)) :=
  ⟨(fixedLo_le _).trans hx.1,hx.2.trans (fixedHi_ge _)⟩

def fixedAdd (a b : Fixed) : Fixed := (a.1+b.1,a.2+b.2)
def fixedNeg (a : Fixed) : Fixed := (-a.2,-a.1)

theorem fixedAdd_eq (a b : Fixed) : fixedIvl (fixedAdd a b)=iadd (fixedIvl a) (fixedIvl b) := by
  unfold fixedIvl fixedAdd iadd fixedVal
  congr 1 <;> push_cast <;> ring

theorem fixedNeg_eq (a : Fixed) : fixedIvl (fixedNeg a)=ineg (fixedIvl a) := by
  unfold fixedIvl fixedNeg ineg fixedVal
  congr 1 <;> push_cast <;> ring

def fixedProdFloor (a b : Int) : Int := (a*b)/(precision:Int)
def fixedProdCeil (a b : Int) : Int := -((-a*b)/(precision:Int))

theorem fixedProdFloor_eq (a b : Int) :
    fixedProdFloor a b = fixedLo (fixedVal a*fixedVal b) := by
  unfold fixedProdFloor fixedLo fixedVal
  change _ = ⌊(a:ℚ)/precision*((b:ℚ)/precision)*(precision:ℚ)⌋
  have E : (a:ℚ)/precision*((b:ℚ)/precision)*(precision:ℚ)=((a*b:Int):ℚ)/precision := by
    push_cast
    field_simp [precision_pos.ne']
  rw [E,Rat.floor_intCast_div_natCast]

theorem fixedProdCeil_eq (a b : Int) :
    fixedProdCeil a b = fixedHi (fixedVal a*fixedVal b) := by
  unfold fixedProdCeil fixedHi fixedVal
  change _ = ⌈(a:ℚ)/precision*((b:ℚ)/precision)*(precision:ℚ)⌉
  have E : (a:ℚ)/precision*((b:ℚ)/precision)*(precision:ℚ)=((a*b:Int):ℚ)/precision := by
    push_cast
    field_simp [precision_pos.ne']
  rw [E,Rat.ceil_intCast_div_natCast,neg_mul]

def fixedMul (a b : Fixed) : Fixed :=
  (min (min (fixedProdFloor a.1 b.1) (fixedProdFloor a.1 b.2)) (min (fixedProdFloor a.2 b.1) (fixedProdFloor a.2 b.2)),
    max (max (fixedProdCeil a.1 b.1) (fixedProdCeil a.1 b.2)) (max (fixedProdCeil a.2 b.1) (fixedProdCeil a.2 b.2)))

theorem fixedVal_monotone : Monotone fixedVal := by
  intro a b h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) precision_pos.le

theorem fixedMul_sound {x y : ℚ} {a b : Fixed}
    (hx : In x (fixedIvl a)) (hy : In y (fixedIvl b)) :
    In (x*y) (fixedIvl (fixedMul a b)) := by
  have L (p q : Int) : fixedVal (fixedProdFloor p q) ≤ fixedVal p*fixedVal q := by
    rw [fixedProdFloor_eq]; exact fixedLo_le _
  have U (p q : Int) : fixedVal p*fixedVal q ≤ fixedVal (fixedProdCeil p q) := by
    rw [fixedProdCeil_eq]; exact fixedHi_ge _
  have h := mem_imul hx hy
  unfold fixedIvl In imul at h
  unfold fixedIvl fixedMul In
  simp only [fixedVal_monotone.map_min, fixedVal_monotone.map_max]
  exact ⟨(min_le_min (min_le_min (L _ _) (L _ _)) (min_le_min (L _ _) (L _ _))).trans h.1,
    h.2.trans (max_le_max (max_le_max (U _ _) (U _ _)) (max_le_max (U _ _) (U _ _)))⟩

def fixedInv (a : Fixed) : Fixed := fixedOut (iinv (fixedIvl a))

def fixedSign (a : Fixed) : Bool := decide (0<a.1 ∨ a.2<0)

theorem fixedSign_sound {a : Fixed} (h : fixedSign a=true) : sameSign (fixedIvl a) := by
  rcases of_decide_eq_true h with h|h
  · left
    exact div_pos (by exact_mod_cast h) precision_pos
  · right
    exact div_neg_of_neg_of_pos (by exact_mod_cast h) precision_pos

theorem fixedInv_sound {a : Fixed} {x : ℚ} (ha : sameSign (fixedIvl a)) (hx : In x (fixedIvl a)) :
    In x⁻¹ (fixedIvl (fixedInv a)) := fixedOut_sound (mem_iinv hx ha)

def fixedHinge (a : Fixed) : Fixed := (max 0 a.1,max 0 a.2)
def fixedSlope (a : Fixed) : Fixed :=
  if a.2≤0 then (0,0) else if 0≤a.1 then (precision,precision) else (0,precision)

theorem fixedHinge_eq (a : Fixed) : fixedIvl (fixedHinge a)=ipos (fixedIvl a) := by
  unfold fixedIvl fixedHinge ipos
  simp only [fixedVal_monotone.map_max,show fixedVal 0=0 by simp [fixedVal]]

theorem fixedSlope_eq (a : Fixed) : fixedIvl (fixedSlope a)=islope (fixedIvl a) := by
  have E (n : Int) : fixedVal n ≤ 0 ↔ n ≤ 0 := by
    unfold fixedVal
    rw [div_le_iff₀ precision_pos,zero_mul]
    constructor <;> intro h <;> exact_mod_cast h
  have G (n : Int) : 0 ≤ fixedVal n ↔ 0 ≤ n := by
    unfold fixedVal
    rw [le_div_iff₀ precision_pos,zero_mul]
    constructor <;> intro h <;> exact_mod_cast h
  have W : fixedVal (precision:Int)=1 := by
    unfold fixedVal
    rw [Int.cast_natCast,div_self precision_pos.ne']
  have Z : fixedVal 0=0 := by simp [fixedVal]
  by_cases q : a.2≤0
  · simp [fixedSlope,islope,fixedIvl,q,(E _).mpr q,point,Z]
  have q' : ¬fixedVal a.2≤0 := fun h=>q ((E _).mp h)
  by_cases p : 0≤a.1
  · simp [fixedSlope,islope,fixedIvl,q,q',p,(G _).mpr p,point,W]
  have p' : ¬0≤fixedVal a.1 := fun h=>p ((G _).mp h)
  simp [fixedSlope,islope,fixedIvl,q,q',p,p',Z,W]

#print axioms fixedMul_sound
#print axioms fixedInv_sound
#print axioms fixedSlope_eq
end HTTrees.SpectralCert
