module

public import HTTrees.CubicMomentCertificate

@[expose] public section

namespace HTTrees.ForestAnalytic

-- Exact rational versions of cases (I) and (II) of the cubic test.

def firstMoment_f : ℕ → ℚ
  | 0 => (1413 / 10000)
  | 1 => (-18841 / 25000)
  | 2 => (26689 / 25000)
  | 3 => (-2053 / 12500)
  | _ => 0

def firstMoment_Y : ℕ → ℚ
  | 0 => (-1 / 40)
  | 1 => (18477 / 25000)
  | 2 => (-22583 / 25000)
  | 3 => (2053 / 12500)
  | _ => 0

private theorem firstMoment_forward0 (p : ℚ) (hp : p ≤ 1/2) :
    0 < forward0 (momentJ firstMoment_f firstMoment_Y 0 p) 4 := by
  have he : forward0 (momentJ firstMoment_f firstMoment_Y 0 p) 4 =
      forwardQuartic (591 / 1250) (-23971 / 6250) (5198 / 3125) (90332 / 3125) (32848 / 3125) (1/2-p) := by
    norm_num [forward0,momentJ,firstMoment_f,firstMoment_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 2/5) (z := (37 / 200))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem firstMoment_forward1 (p : ℚ) (hp : p ≤ 1/2) :
    0 < forward1 (momentJ firstMoment_f firstMoment_Y 0 p) 4 := by
  have he : forward1 (momentJ firstMoment_f firstMoment_Y 0 p) 4 =
      forwardQuartic (381 / 800) (-462389 / 100000) (258197 / 50000) (971069 / 25000) (125233 / 12500) (1/2-p) := by
    norm_num [forward1,momentJ,firstMoment_f,firstMoment_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 2/5) (z := (39 / 250))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem firstMoment_forward2 (p : ℚ) (hp : p ≤ 1/2) :
    0 < forward2 (momentJ firstMoment_f firstMoment_Y 0 p) 4 := by
  have he : forward2 (momentJ firstMoment_f firstMoment_Y 0 p) 4 =
      forwardQuartic (10163 / 50000) (-124019 / 50000) (113439 / 25000) (293579 / 12500) (6159 / 1250) (1/2-p) := by
    norm_num [forward2,momentJ,firstMoment_f,firstMoment_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 2/5) (z := (33 / 250))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem firstMoment_forward3 (p : ℚ) (hp : p ≤ 1/2) :
    0 < forward3 (momentJ firstMoment_f firstMoment_Y 0 p) 4 := by
  have he : forward3 (momentJ firstMoment_f firstMoment_Y 0 p) 4 =
      forwardQuartic (813 / 25000) (-25359 / 50000) (32979 / 25000) (67749 / 12500) (6159 / 6250) (1/2-p) := by
    norm_num [forward3,momentJ,firstMoment_f,firstMoment_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 2/5) (z := (2247 / 20000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

theorem firstMoment_cubic_certificate (p : ℚ) (hp : p ≤ 1/2) (n : ℕ) (hn : 4 ≤ n) :
    0 < momentJ firstMoment_f firstMoment_Y 0 p n :=
  momentJ_pos_of_forward firstMoment_f firstMoment_Y 0 p hn
    (firstMoment_forward0 p hp) (firstMoment_forward1 p hp).le
    (firstMoment_forward2 p hp).le (firstMoment_forward3 p hp).le
def gMoment_f : ℕ → ℚ
  | 0 => (32331 / 100000)
  | 1 => (-42457 / 25000)
  | 2 => (173059 / 75000)
  | 3 => (-7543 / 37500)
  | _ => 0

def gMoment_Y : ℕ → ℚ
  | 0 => (543 / 25000)
  | 1 => (7543 / 5000)
  | 2 => (-52801 / 25000)
  | 3 => (7543 / 25000)
  | _ => 0

private theorem gMoment_forward0 (p : ℚ) (hp : p ≤ 1/2) :
    0 < forward0 (momentJ gMoment_f gMoment_Y 0 p) 3 := by
  have he : forward0 (momentJ gMoment_f gMoment_Y 0 p) 3 =
      forwardQuartic (62367 / 200000) (-1231 / 625) (3019 / 12500) (45129 / 2500) (67887 / 12500) (1/2-p) := by
    norm_num [forward0,momentJ,gMoment_f,gMoment_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 2/5) (z := (9 / 50))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem gMoment_forward1 (p : ℚ) (hp : p ≤ 1/2) :
    0 < forward1 (momentJ gMoment_f gMoment_Y 0 p) 3 := by
  have he : forward1 (momentJ gMoment_f gMoment_Y 0 p) 3 =
      forwardQuartic (64463 / 120000) (-3068 / 625) (208633 / 37500) (596763 / 12500) (279091 / 37500) (1/2-p) := by
    norm_num [forward1,momentJ,gMoment_f,gMoment_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 2/5) (z := (297 / 2000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem gMoment_forward2 (p : ℚ) (hp : p ≤ 1/2) :
    0 < forward2 (momentJ gMoment_f gMoment_Y 0 p) 3 := by
  have he : forward2 (momentJ gMoment_f gMoment_Y 0 p) 3 =
      forwardQuartic (22727 / 75000) (-304367 / 75000) (614029 / 75000) (1572187 / 37500) (15086 / 3125) (1/2-p) := by
    norm_num [forward2,momentJ,gMoment_f,gMoment_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 2/5) (z := (1 / 8))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem gMoment_forward3 (p : ℚ) (hp : p ≤ 1/2) :
    0 < forward3 (momentJ gMoment_f gMoment_Y 0 p) 3 := by
  have he : forward3 (momentJ gMoment_f gMoment_Y 0 p) 3 =
      forwardQuartic (7767 / 100000) (-3049 / 2500) (81683 / 25000) (157973 / 12500) (7543 / 6250) (1/2-p) := by
    norm_num [forward3,momentJ,gMoment_f,gMoment_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 2/5) (z := (2247 / 20000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

theorem gMoment_cubic_certificate (p : ℚ) (hp : p ≤ 1/2) (n : ℕ) (hn : 3 ≤ n) :
    0 < momentJ gMoment_f gMoment_Y 0 p n :=
  momentJ_pos_of_forward gMoment_f gMoment_Y 0 p hn
    (gMoment_forward0 p hp) (gMoment_forward1 p hp).le
    (gMoment_forward2 p hp).le (gMoment_forward3 p hp).le
def fMoment_f : ℕ → ℚ
  | 0 => (47249 / 100000)
  | 1 => (-247249 / 100000)
  | 2 => (997091 / 300000)
  | 3 => (-34709 / 150000)
  | _ => 0

def fMoment_Y : ℕ → ℚ
  | 0 => (12709 / 100000)
  | 1 => (34709 / 20000)
  | 2 => (-242963 / 100000)
  | 3 => (34709 / 100000)
  | _ => 0

private theorem fMoment_forward0 (p : ℚ) (hp : p ≤ 1/2) :
    0 < forward0 (momentJ fMoment_f fMoment_Y 0 p) 3 := by
  have he : forward0 (momentJ fMoment_f fMoment_Y 0 p) 3 =
      forwardQuartic (269857 / 800000) (-316811 / 100000) (47741 / 20000) (669723 / 25000) (312381 / 50000) (1/2-p) := by
    norm_num [forward0,momentJ,fMoment_f,fMoment_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 2/5) (z := (167 / 1000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem fMoment_forward1 (p : ℚ) (hp : p ≤ 1/2) :
    0 < forward1 (momentJ fMoment_f fMoment_Y 0 p) 3 := by
  have he : forward1 (momentJ fMoment_f fMoment_Y 0 p) 3 =
      forwardQuartic (328393 / 480000) (-30739 / 4000) (3416809 / 300000) (1757793 / 25000) (1284233 / 150000) (1/2-p) := by
    norm_num [forward1,momentJ,fMoment_f,fMoment_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 2/5) (z := (143 / 1000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem fMoment_forward2 (p : ℚ) (hp : p ≤ 1/2) :
    0 < forward2 (momentJ fMoment_f fMoment_Y 0 p) 3 := by
  have he : forward2 (momentJ fMoment_f fMoment_Y 0 p) 3 =
      forwardQuartic (22153 / 48000) (-3722621 / 600000) (4021067 / 300000) (9242021 / 150000) (34709 / 6250) (1/2-p) := by
    norm_num [forward2,momentJ,fMoment_f,fMoment_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 2/5) (z := (31 / 250))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem fMoment_forward3 (p : ℚ) (hp : p ≤ 1/2) :
    0 < forward3 (momentJ fMoment_f fMoment_Y 0 p) 3 := by
  have he : forward3 (momentJ fMoment_f fMoment_Y 0 p) 3 =
      forwardQuartic (11469 / 100000) (-72137 / 40000) (486403 / 100000) (927673 / 50000) (34709 / 25000) (1/2-p) := by
    norm_num [forward3,momentJ,fMoment_f,fMoment_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 2/5) (z := (2247 / 20000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

theorem fMoment_cubic_certificate (p : ℚ) (hp : p ≤ 1/2) (n : ℕ) (hn : 3 ≤ n) :
    0 < momentJ fMoment_f fMoment_Y 0 p n :=
  momentJ_pos_of_forward fMoment_f fMoment_Y 0 p hn
    (fMoment_forward0 p hp) (fMoment_forward1 p hp).le
    (fMoment_forward2 p hp).le (fMoment_forward3 p hp).le

#print axioms firstMoment_cubic_certificate
#print axioms gMoment_cubic_certificate
#print axioms fMoment_cubic_certificate

end HTTrees.ForestAnalytic
