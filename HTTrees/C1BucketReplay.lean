module

public import HTTrees.C1AdjacentBisection

@[expose] public section

namespace HTTrees.ForestAnalytic

def c1ReplayD (n tick : ℕ) : ℚ :=
  (1/2-((tick:ℚ)/1000+1/1000))/(1-c1Rho)-(53/100)/(n:ℚ)

def c1ClipWeight (n : ℕ) (H E : Array ℚ) (j : ℕ) : ℚ :=
  let i := j+3
  (n:ℚ)*(E[i]!/c1SupportRatio (n:ℚ)-1)*H[i]!/((i:ℚ)-2)

def c1WeightBucket (j : ℕ) : ℕ := min 14 ((j+4)/2)

def c1FullWeight (n tick : ℕ) (H E : Array ℚ) : ℚ :=
  if n == 160 then 475/10000 else
  (List.range (2*n-3)).foldl (fun acc j =>
    let i := j+3
    let b := min 14 ((i+1)/2)
    max acc ((n:ℚ)*(E[i]!/c1SupportRatio (n:ℚ)-1)*H[i]!*(1-c1Hit b*c1ReplayD n tick)/((i:ℚ)-2))) 0

def c1BucketWeight (n tick : ℕ) (L U : Array ℚ) : ℚ :=
  (List.range 15).foldl (fun acc j =>
    let f := 1-c1Hit j*c1ReplayD n tick
    max acc (max (L[j]!*f) (U[j]!*f))) 0

private theorem c1_foldl_max_le {α : Type*} (l : List α) (F : α→ℚ)
    (bound : ℚ) (b : ∀ i∈l,F i≤bound) {acc : ℚ} (h : acc≤bound) :
    l.foldl (fun x y=>max x (F y)) acc ≤ bound := by
  induction l generalizing acc with
  | nil => exact h
  | cons i l ih =>
    exact ih (fun y hy=>b y (List.mem_cons_of_mem _ hy)) (max_le h (b i (by simp)))

private theorem c1_le_foldl_max {α : Type*} (l : List α) (F : α→ℚ) (acc : ℚ) :
    acc ≤ l.foldl (fun x y=>max x (F y)) acc := by
  induction l generalizing acc with
  | nil => exact le_rfl
  | cons i l ih => exact (le_max_left _ _).trans (ih _)

private theorem c1_member_le_foldl_max {α : Type*} (l : List α) (F : α→ℚ) (acc : ℚ)
    {i : α} (hi : i∈l) : F i ≤ l.foldl (fun x y=>max x (F y)) acc := by
  induction l generalizing acc with
  | nil => simp at hi
  | cons x l ih =>
    rcases List.mem_cons.mp hi with rfl|hi
    · exact (le_max_right _ _).trans (c1_le_foldl_max l F _)
    · exact ih _ hi

theorem c1FullWeight_le_bucket {n tick : ℕ} (H E L U : Array ℚ) (hn : n≠160)
    (hB : ∀ j<2*n-3,
      L[c1WeightBucket j]! ≤ c1ClipWeight n H E j ∧ c1ClipWeight n H E j ≤ U[c1WeightBucket j]!) :
    c1FullWeight n tick H E ≤ c1BucketWeight n tick L U := by
  unfold c1FullWeight
  rw [if_neg (by simp [hn])]
  apply c1_foldl_max_le
  · intro j hj
    have HJ := hB j (List.mem_range.mp hj)
    let k := c1WeightBucket j
    let f := 1-c1Hit k*c1ReplayD n tick
    have E₀ : (n:ℚ)*(E[j+3]!/c1SupportRatio (n:ℚ)-1)*H[j+3]!*
        (1-c1Hit (min 14 (((j+3)+1)/2))*c1ReplayD n tick)/(((j+3:ℕ):ℚ)-2) =
        c1ClipWeight n H E j*f := by
      unfold c1ClipWeight f k c1WeightBucket
      ring
    simp only [E₀]
    have Q : c1ClipWeight n H E j*f ≤ max (L[k]!*f) (U[k]!*f) := by
      by_cases h : 0≤f
      · exact (mul_le_mul_of_nonneg_right HJ.2 h).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_right HJ.1 (le_of_not_ge h)).trans (le_max_left _ _)
    refine Q.trans ?_
    apply c1_member_le_foldl_max (i:=k)
    apply List.mem_range.mpr
    dsimp [k,c1WeightBucket]
    exact (min_le_left _ _).trans_lt (by decide)
  · exact c1_le_foldl_max _ _ _

def c1IntervalGivenW (n tick : ℕ) (H E : Array ℚ) (tmax W : ℚ) : Bool :=
  let tail := n == 160
  let r : ℚ := n
  let h := if tail then 1/2 else (r-1)/(2*r-1)
  let a := if tail then 1/2 else (r-2)/(2*r-2)
  let v : Array ℚ := #[1,1-a,if tail then 1/4 else (1-a)*(r-1)/(2*r-3)]
  let Rlo := c1SupportRatio r
  let Rhi := if tail then c1Rho else Rlo
  let t : ℚ := (tick : ℚ)/1000
  let top := t+1/1000
  let d := (1/2-top)/(1-c1Rho)-(53/100)/r
  let dplus := (1/2-t)/(1-c1Rho)-(if tail then 0 else (53/100)/r)
  let mlo := (t+(1-Rhi)*d)/2
  let mhi := (top+(1-Rlo)*dplus)/2
  if tmax<t ∨ top<d/(1-d)-1/(4*(r-1)) then true else
  let C9 := decide (1<(1+1/h)*d+(1+v[1]!+v[2]!)*(t-a*d))
  let C10 := [(3,0),(2,1),(1,3)].all (fun (k,l) =>
    (List.range (15-l)).all (fun b =>
      let b := l+b
      let u := if b=14 then h else H[k*b]!
      let e := if b=14 then a else E[k*b]!
      let Q := ((List.range (k-1)).map (fun i => v[i]!)).sum
      decide (1<(1+1/u)*d+Q*max d (t-e*d)+v[k-1]!*c1Hit b*d)))
  C9 && C10 && (
    if H[2]!<d*(1+H[2]!) then true else
    let C13 := decide (W/(t+(1/2-Rhi)*d)<1-top+(88/100)*(1/2-top)/(1-c1Rho)-(106/100)*(1-Rlo))
    let mult : ℕ := if 1<d*(2+1/H[0]!) then 1 else 2
    let cs : Array C1ReplayCase := ((List.range 15).map (fun b =>
      let hB := if b=14 then h else H[mult*b]!
      let eB := if b=14 then a else E[mult*b]!
      ⟨hB,eB,max 1 (eB/Rlo)⟩)).toArray.push ⟨H[2]!,min E[2]! Rhi,1⟩
    C13 && (List.range 16).all (fun j => c1ClipStart cs j d t Rhi mlo mhi))

theorem c1IntervalTest_eq_givenW (n tick : ℕ) (H E : Array ℚ) (tmax : ℚ) :
    c1IntervalTest n tick H E tmax =
      c1IntervalGivenW n tick H E tmax (c1FullWeight n tick H E) := by
  rfl

theorem c1IntervalGivenW_of_upper {n tick : ℕ} (H E : Array ℚ) (tmax : ℚ)
    {W Wup : ℚ} (hW : W ≤ Wup)
    (pos : 0 < (tick:ℚ)/1000 +
      (1/2-(if n == 160 then c1Rho else c1SupportRatio (n:ℚ)))*c1ReplayD n tick)
    (h : c1IntervalGivenW n tick H E tmax Wup = true) :
    c1IntervalGivenW n tick H E tmax W = true := by
  unfold c1IntervalGivenW at h ⊢
  dsimp only at h ⊢
  split
  · rfl
  · rename_i hskip
    rw [if_neg hskip] at h
    obtain ⟨HC,HI⟩ := Bool.and_eq_true_iff.mp h
    apply Bool.and_eq_true_iff.mpr ⟨HC,?_⟩
    split
    · rfl
    · rename_i hArm
      rw [if_neg hArm] at HI
      obtain ⟨H13,HL⟩ := Bool.and_eq_true_iff.mp HI
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true
        (lt_of_le_of_lt (div_le_div_of_nonneg_right hW pos.le) (of_decide_eq_true H13)),HL⟩

theorem c1Bucket_denominator_pos {n tick : ℕ} (hn : 62≤n) (ht : 290≤tick) (ht' : tick≤387) :
    0 < (tick:ℚ)/1000 +
      (1/2-(if n == 160 then c1Rho else c1SupportRatio (n:ℚ)))*c1ReplayD n tick := by
  have P : (0:ℚ) < n := by exact_mod_cast (show 0<n by omega)
  have N : (62:ℚ)≤n := by exact_mod_cast hn
  have Tl : (290:ℚ)≤tick := by exact_mod_cast ht
  have Tu : (tick:ℚ)≤387 := by exact_mod_cast ht'
  have A : (1/10:ℚ) ≤ (1/2-((tick:ℚ)/1000+1/1000))/(1-c1Rho) := by
    apply (le_div_iff₀ (by norm_num [c1Rho])).mpr
    unfold c1Rho
    linarith only [Tu]
  have C : (53/100:ℚ)/(n:ℚ)≤(53/100)/62 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) N
  have D : 0 ≤ c1ReplayD n tick := by
    unfold c1ReplayD
    linarith only [A,C]
  have R : 0≤1/2-(if n == 160 then c1Rho else c1SupportRatio (n:ℚ)) := by
    split
    · norm_num [c1Rho]
    · unfold c1SupportRatio c1Rho
      have U : (0:ℚ)≤(44/100)/(n:ℚ) := by positivity
      linarith only [U]
  exact add_pos_of_pos_of_nonneg (by linarith only [Tl]) (mul_nonneg R D)

theorem c1IntervalTest_of_bucket {n tick : ℕ} (H E L U : Array ℚ) (tmax : ℚ)
    (hn : 62≤n) (hnt : n≠160) (ht : 290≤tick) (ht' : tick≤387)
    (hB : ∀ j<2*n-3,
      L[c1WeightBucket j]! ≤ c1ClipWeight n H E j ∧ c1ClipWeight n H E j ≤ U[c1WeightBucket j]!)
    (ok : c1IntervalGivenW n tick H E tmax (c1BucketWeight n tick L U) = true) :
    c1IntervalTest n tick H E tmax = true := by
  rw [c1IntervalTest_eq_givenW]
  exact c1IntervalGivenW_of_upper H E tmax (c1FullWeight_le_bucket H E L U hnt hB)
    (c1Bucket_denominator_pos hn ht ht') ok

def c1BucketBounds (n : ℕ) (H E L U : Array ℚ) (j : ℕ) : Bool :=
  decide (L[c1WeightBucket j]! ≤ c1ClipWeight n H E j ∧ c1ClipWeight n H E j ≤ U[c1WeightBucket j]!)

theorem c1BucketBounds_sound {n : ℕ} {H E L U : Array ℚ}
    (h : (List.range (2*n-3)).all (c1BucketBounds n H E L U)=true) :
    ∀ j<2*n-3, L[c1WeightBucket j]! ≤ c1ClipWeight n H E j ∧ c1ClipWeight n H E j ≤ U[c1WeightBucket j]! := by
  intro j hj
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr hj))

theorem c1Bucket_listAll {n : ℕ} (H E L U : Array ℚ) (tmax : ℚ) (ids : List Nat)
    (hn : 62≤n) (hnt : n≠160)
    (bounds : (List.range (2*n-3)).all (c1BucketBounds n H E L U)=true)
    (within : ids.all (fun i=>decide (i≤97))=true)
    (ok : ids.all (fun i=>c1IntervalGivenW n (290+i) H E tmax (c1BucketWeight n (290+i) L U))=true) :
    ids.all (fun i=>c1IntervalTest n (290+i) H E tmax)=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have Bi : i≤97 := of_decide_eq_true (List.all_eq_true.mp within i hi)
  exact c1IntervalTest_of_bucket H E L U tmax hn hnt (by omega) (by omega)
    (c1BucketBounds_sound bounds) (List.all_eq_true.mp ok i hi)

#print axioms c1Bucket_listAll
#print axioms c1IntervalTest_of_bucket
#print axioms c1FullWeight_le_bucket
#print axioms c1IntervalGivenW_of_upper
end HTTrees.ForestAnalytic
