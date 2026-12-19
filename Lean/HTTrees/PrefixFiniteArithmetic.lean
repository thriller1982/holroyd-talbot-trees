module

public import HTTrees.PrefixMomentHigh
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace HTTrees.ForestAnalytic

/-- 300000 times the rational coefficients. Integer arithmetic avoids
the large binomial coefficients in the direct checks. -/
def prefixBInt (alt : Bool) : ℤ := if alt then 79500 else 73908
def prefixBThirdInt (alt : Bool) : ℤ := if alt then 26500 else 24636

def prefixFInt (alt : Bool) : ℕ → ℤ
  | 0 => 116298-prefixBInt alt
  | 1 => prefixBInt alt-300000
  | 2 => 13*prefixBThirdInt alt
  | 3 => -2*prefixBThirdInt alt
  | _ => 0

def prefixYInt (alt strong : Bool) (a s i j : ℤ) : ℕ → ℤ
  | 0 => (if strong then 186000 else -6000+61500*a-17400*s)+69000*j-93000*i+prefixBInt alt*i
  | 1 => prefixBInt alt*(3*i-(i+j+a)+s+3)
  | 2 => -prefixBThirdInt alt*(i+11)-prefixBInt alt*(3*(i+j+a)+s)
  | 3 => prefixBThirdInt alt*(i+j+a+2)
  | _ => 0

def prefixJInt (alt strong : Bool) (k K n : ℕ) (a s i j : ℤ) : ℤ :=
  let W := fun l => (k : ℤ)*prefixFInt alt l+prefixYInt alt strong a s i j l
  let N := (n : ℤ)
  let A := (K : ℤ)
  (N*W 0+A*W 1)*(N-1)*(N-2)+W 2*A*(A-1)*(N-2)+W 3*A*(A-1)*(A-2)

theorem prefixFInt_standard (l : ℕ) :
    (prefixFInt false l : ℚ) = 300000*firstMoment_f l := by
  match l with
  | 0 | 1 | 2 | 3 => norm_num [prefixFInt,prefixBInt,prefixBThirdInt,firstMoment_f]
  | l+4 => simp [prefixFInt,firstMoment_f]

theorem prefixYInt_standard (strong : Bool) (a s i j : ℤ) (l : ℕ) :
    (prefixYInt false strong a s i j l : ℚ) = 300000*prefixY strong a s i j l := by
  cases strong <;>
  match l with
  | 0 | 1 | 2 | 3 => norm_num [prefixYInt,prefixY,prefixBInt,prefixBThirdInt] <;> ring
  | l+4 => simp [prefixYInt,prefixY]

theorem prefixJInt_standard (strong : Bool) {k K n : ℕ} (a s i j : ℤ)
    (hn : 0 < n) (hk : (n : ℚ)-(K : ℚ)+a+j=k) :
    (prefixJInt false strong k K n a s i j : ℚ) =
      300000*(n : ℚ)*prefixJ strong a s i j ((K : ℚ)/n) n := by
  let p : ℚ := (K : ℚ)/n
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hnp : (n : ℚ)*p = K := by dsimp [p]; field_simp
  have hk' : (n : ℚ)*(1-p)+(a+j)=k := by linear_combination hk - hnp
  unfold prefixJInt prefixJ momentJ
  push_cast
  simp only [prefixFInt_standard,prefixYInt_standard]
  change _ = 300000*(n : ℚ)*
    ((((n : ℚ)*(1-p)+(a+j))*firstMoment_f 0+prefixY strong a s i j 0+
        p*(((n : ℚ)*(1-p)+(a+j))*firstMoment_f 1+prefixY strong a s i j 1))*(n-1)*(n-2) +
      (((n : ℚ)*(1-p)+(a+j))*firstMoment_f 2+prefixY strong a s i j 2)*p*(n*p-1)*(n-2) +
      (((n : ℚ)*(1-p)+(a+j))*firstMoment_f 3+prefixY strong a s i j 3)*p*(n*p-1)*(n*p-2))
  rw [hk',hnp]
  linear_combination
    -(300000*(((k : ℚ)*firstMoment_f 1+prefixY strong a s i j 1)*(n-1)*(n-2) +
             ((k : ℚ)*firstMoment_f 2+prefixY strong a s i j 2)*(K-1)*(n-2) +
             ((k : ℚ)*firstMoment_f 3+prefixY strong a s i j 3)*(K-1)*(K-2)))*hnp

def prefixCheckModes (finiteExtra : Bool) (a : ℕ) : List (ℤ × Bool) :=
  if finiteExtra then [(0,false)] else
    [(-6,false),(6,false)] ++ (if a==2 then [(-4,true)] else [])

/-- Boolean checker for a fixed base rank, a0 and choice of regime. -/
def prefixRankCheck (k a : ℕ) (finiteExtra : Bool) : Bool :=
  (List.range 10).all fun j =>
    (List.range (k+1)).all fun K =>
      let n := K+(k-a-j)
      let imax := min (9-j) (k-K)
      let alt := finiteExtra && (a==2) && decide (7≤j)
      if !finiteExtra && decide (160≤n) then true
      else
        (prefixCheckModes finiteExtra a).all fun (s,strong) =>
          decide (0 ≤ prefixJInt alt strong k K n a s 0 j) &&
          decide (0 ≤ prefixJInt alt strong k K n a s imax j)

theorem prefixRankCheck_endpoints {k a j K : ℕ} {finiteExtra strong : Bool} {s : ℤ}
    (h : prefixRankCheck k a finiteExtra = true) (hj : j ≤ 9) (hK : K ≤ k)
    (hgate : finiteExtra = true ∨ K+(k-a-j) < 160)
    (hmode : (s,strong) ∈ prefixCheckModes finiteExtra a) :
    let n := K+(k-a-j)
    let alt := finiteExtra && (a==2) && decide (7≤j)
    0 ≤ prefixJInt alt strong k K n a s 0 j ∧
      0 ≤ prefixJInt alt strong k K n a s ((min (9-j) (k-K) : ℕ) : ℤ) j := by
  unfold prefixRankCheck at h
  have Hj := List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
  have HK := List.all_eq_true.mp Hj K (List.mem_range.mpr (by omega))
  dsimp only at HK ⊢
  have hg : (!finiteExtra && decide (160 ≤ K+(k-a-j))) = false := by
    rcases hgate with rfl | hl
    · rfl
    · simp [Nat.not_le.mpr hl]
  simp only [hg] at HK
  have H := List.all_eq_true.mp HK (s,strong) hmode
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using H

theorem affine_int_from_endpoints {f : ℤ → ℤ} {s : ℤ}
    (hf : ∀ i, f i = f 0+s*i) {i m : ℤ} (hi : 0 ≤ i) (him : i ≤ m)
    (h₀ : 0 ≤ f 0) (hm : 0 ≤ f m) : 0 ≤ f i := by
  by_cases hs : 0 ≤ s
  · rw [hf]
    exact add_nonneg h₀ (mul_nonneg hs hi)
  · have H := mul_le_mul_of_nonpos_left him (by omega : s ≤ 0)
    rw [hf i,hf m] at *
    omega

theorem prefixJInt_affine_i (alt strong : Bool) (k K n : ℕ) (a s j i : ℤ) :
    let P := fun i => prefixJInt alt strong k K n a s i j
    P i = P 0 + (P 1-P 0)*i := by
  cases alt <;> cases strong <;>
    norm_num [prefixJInt,prefixFInt,prefixYInt,prefixBInt,prefixBThirdInt] <;> ring

theorem prefixRankCheck_interpolate {k a i j K : ℕ} {finiteExtra strong : Bool} {s : ℤ}
    (h : prefixRankCheck k a finiteExtra = true) (hij : i+j ≤ 9) (hKi : K+i ≤ k)
    (hgate : finiteExtra = true ∨ K+(k-a-j) < 160)
    (hmode : (s,strong) ∈ prefixCheckModes finiteExtra a) :
    let n := K+(k-a-j)
    let alt := finiteExtra && (a==2) && decide (7≤j)
    0 ≤ prefixJInt alt strong k K n a s i j := by
  obtain ⟨H₀,H₁⟩ := prefixRankCheck_endpoints h (show j≤9 by omega)
    (show K≤k by omega) hgate hmode
  have Hi : (i : ℤ) ≤ ((min (9-j) (k-K) : ℕ) : ℤ) := by
    exact_mod_cast (show i ≤ min (9-j) (k-K) by omega)
  exact affine_int_from_endpoints (prefixJInt_affine_i _ strong k K _ a s j)
    (by omega) Hi H₀ H₁

#print axioms prefixJInt_standard
#print axioms prefixRankCheck_interpolate

end HTTrees.ForestAnalytic
