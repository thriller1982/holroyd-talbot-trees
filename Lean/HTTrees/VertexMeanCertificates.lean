module

public import HTTrees.MiddleMomentTests

@[expose] public section

namespace HTTrees.ForestAnalytic

def templateA_Y : ℕ → ℚ
  | 0 => (-2591 / 25000)
  | 1 => (6159 / 5000)
  | 2 => (-43113 / 25000)
  | 3 => (6159 / 25000)
  | _ => 0

private theorem templateA_forward0 (p : ℚ) (hp : p ≤ 1/2) :
    0 < forward0 (momentJ firstMoment_f templateA_Y 0 p) 7 := by
  have he : forward0 (momentJ firstMoment_f templateA_Y 0 p) 7 =
      forwardQuartic (103877 / 40000) (-862929 / 50000) (23926 / 3125) (2716119 / 12500) (704179 / 12500) (1/2-p) := by
    norm_num [forward0,momentJ,firstMoment_f,templateA_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := (47852 / 3125)) (z := (14793 / 100000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem templateA_forward1 (p : ℚ) (hp : p ≤ 1/2) :
    0 < forward1 (momentJ firstMoment_f templateA_Y 0 p) 7 := by
  have he : forward1 (momentJ firstMoment_f templateA_Y 0 p) 7 =
      forwardQuartic (206063 / 200000) (-103223 / 10000) (42687 / 3125) (1554121 / 12500) (346957 / 12500) (1/2-p) := by
    norm_num [forward1,momentJ,firstMoment_f,templateA_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := (85374 / 3125)) (z := (13171 / 100000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem templateA_forward2 (p : ℚ) (hp : p ≤ 1/2) :
    0 < forward2 (momentJ firstMoment_f templateA_Y 0 p) 7 := by
  have he : forward2 (momentJ firstMoment_f templateA_Y 0 p) 7 =
      forwardQuartic (24619 / 100000) (-173407 / 50000) (7099 / 1000) (494773 / 12500) (24636 / 3125) (1/2-p) := by
    norm_num [forward2,momentJ,firstMoment_f,templateA_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := (7099 / 500)) (z := (3 / 25))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem templateA_forward3 (p : ℚ) (hp : p ≤ 1/2) :
    0 < forward3 (momentJ firstMoment_f templateA_Y 0 p) 7 := by
  have he : forward3 (momentJ firstMoment_f templateA_Y 0 p) 7 =
      forwardQuartic (813 / 25000) (-25359 / 50000) (32979 / 25000) (67749 / 12500) (6159 / 6250) (1/2-p) := by
    norm_num [forward3,momentJ,firstMoment_f,templateA_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := (32979 / 12500)) (z := (5617 / 50000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

theorem templateA_cubic_certificate (p : ℚ) (hp : p ≤ 1/2) (n : ℕ) (hn : 7 ≤ n) :
    0 < momentJ firstMoment_f templateA_Y 0 p n :=
  momentJ_pos_of_forward firstMoment_f templateA_Y 0 p hn
    (templateA_forward0 p hp) (templateA_forward1 p hp).le
    (templateA_forward2 p hp).le (templateA_forward3 p hp).le

def templateVertex_Y : ℕ → ℚ
  | 0 => (821 / 6250)
  | 1 => (6159 / 25000)
  | 2 => (-18477 / 25000)
  | 3 => (6159 / 25000)
  | _ => 0

private theorem templateVertex_forward0 (p : ℚ) (hp : p ≤ 1/2) :
    0 < forward0 (momentJ firstMoment_f templateVertex_Y 0 p) 13 := by
  have he : forward0 (momentJ firstMoment_f templateVertex_Y 0 p) 13 =
      forwardQuartic (1782517 / 200000) (-441744 / 3125) (9085037 / 25000) (1040871 / 625) (4510441 / 12500) (1/2-p) := by
    norm_num [forward0,momentJ,firstMoment_f,templateVertex_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := (9085037 / 12500)) (z := (10949 / 100000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem templateVertex_forward1 (p : ℚ) (hp : p ≤ 1/2) :
    0 < forward1 (momentJ firstMoment_f templateVertex_Y 0 p) 13 := by
  have he : forward1 (momentJ firstMoment_f templateVertex_Y 0 p) 13 =
      forwardQuartic (495251 / 200000) (-968471 / 25000) (2516931 / 25000) (2769497 / 6250) (1122991 / 12500) (1/2-p) := by
    norm_num [forward1,momentJ,firstMoment_f,templateVertex_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := (2516931 / 12500)) (z := (2201 / 20000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem templateVertex_forward2 (p : ℚ) (hp : p ≤ 1/2) :
    0 < forward2 (momentJ firstMoment_f templateVertex_Y 0 p) 13 := by
  have he : forward2 (momentJ firstMoment_f templateVertex_Y 0 p) 13 =
      forwardQuartic (41859 / 100000) (-325561 / 50000) (424621 / 25000) (901267 / 12500) (43113 / 3125) (1/2-p) := by
    norm_num [forward2,momentJ,firstMoment_f,templateVertex_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := (424621 / 12500)) (z := (111 / 1000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem templateVertex_forward3 (p : ℚ) (hp : p ≤ 1/2) :
    0 < forward3 (momentJ firstMoment_f templateVertex_Y 0 p) 13 := by
  have he : forward3 (momentJ firstMoment_f templateVertex_Y 0 p) 13 =
      forwardQuartic (813 / 25000) (-25359 / 50000) (32979 / 25000) (67749 / 12500) (6159 / 6250) (1/2-p) := by
    norm_num [forward3,momentJ,firstMoment_f,templateVertex_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := (32979 / 12500)) (z := (5617 / 50000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

theorem templateVertex_cubic_certificate (p : ℚ) (hp : p ≤ 1/2) (n : ℕ) (hn : 13 ≤ n) :
    0 < momentJ firstMoment_f templateVertex_Y 0 p n :=
  momentJ_pos_of_forward firstMoment_f templateVertex_Y 0 p hn
    (templateVertex_forward0 p hp) (templateVertex_forward1 p hp).le
    (templateVertex_forward2 p hp).le (templateVertex_forward3 p hp).le

theorem templateA_phi_test {K r : ℕ} (hK : K<r) (hr : 5≤r) :
    0≤phi K (K+r) (momentCubic (fun i => (r : ℚ)*firstMoment_f i+templateA_Y i)) := by
  by_cases hn : 7≤K+r
  · exact middle_phi_of_cubic hK.le (by omega) (fun p hp => templateA_cubic_certificate p hp _ hn)
  · have hl : r < 7 := by omega
    rw [phi_momentCubic (Nat.le_add_right K r)]
    interval_cases r <;> interval_cases K <;> norm_num [chooseMoment,firstMoment_f,templateA_Y,Nat.choose]

theorem templateVertex_phi_test {K r : ℕ} (hK : K<r) (hr : 28≤r) :
    0≤phi K (K+r) (momentCubic (fun i => (r : ℚ)*firstMoment_f i+templateVertex_Y i)) := by
  by_cases hn : 13≤K+r
  · exact middle_phi_of_cubic hK.le (by omega) (fun p hp => templateVertex_cubic_certificate p hp _ hn)
  · have hl : r < 13 := by omega
    rw [phi_momentCubic (Nat.le_add_right K r)]
    interval_cases r <;> interval_cases K <;> norm_num [chooseMoment,firstMoment_f,templateVertex_Y,Nat.choose]

#print axioms templateA_phi_test
#print axioms templateVertex_phi_test

end HTTrees.ForestAnalytic
