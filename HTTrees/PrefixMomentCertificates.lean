module

public import HTTrees.MiddleMomentCertificates

@[expose] public section

namespace HTTrees.ForestAnalytic

def prefixCorner0_Y : ℕ → ℚ
  | 0 => (41 / 125)
  | 1 => (-18477 / 25000)
  | 2 => (14371 / 25000)
  | 3 => (2053 / 12500)
  | _ => 0

private theorem prefixCorner0_forward0 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward0 (momentJ firstMoment_f prefixCorner0_Y 0 p) 160 := by
  have he : forward0 (momentJ firstMoment_f prefixCorner0_Y 0 p) 160 =
      forwardQuartic (645962547 / 15625) (-1279954332 / 3125) (233599936 / 625) (439900416 / 125) (16818176 / 25) (11/20-p) := by
    norm_num [forward0,momentJ,firstMoment_f,prefixCorner0_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 280000) (z := (81 / 500))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner0_forward1 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward1 (momentJ firstMoment_f prefixCorner0_Y 0 p) 160 := by
  have he : forward1 (momentJ firstMoment_f prefixCorner0_Y 0 p) 160 =
      forwardQuartic (1560298913223 / 2000000000) (-386190709931 / 50000000) (8673948737 / 1250000) (8336376899 / 125000) (158657893 / 12500) (11/20-p) := by
    norm_num [forward1,momentJ,firstMoment_f,prefixCorner0_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 8000) (z := (1621 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner0_forward2 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward2 (momentJ firstMoment_f prefixCorner0_Y 0 p) 160 := by
  have he : forward2 (momentJ firstMoment_f prefixCorner0_Y 0 p) 160 =
      forwardQuartic (9748897469 / 1000000000) (-2412265453 / 25000000) (53321001 / 625000) (52328917 / 62500) (991599 / 6250) (11/20-p) := by
    norm_num [forward2,momentJ,firstMoment_f,prefixCorner0_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 130) (z := (811 / 5000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner0_forward3 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward3 (momentJ firstMoment_f prefixCorner0_Y 0 p) 160 := by
  have he : forward3 (momentJ firstMoment_f prefixCorner0_Y 0 p) 160 =
      forwardQuartic (60505569 / 1000000000) (-14973483 / 25000000) (81399 / 156250) (326427 / 62500) (6159 / 6250) (11/20-p) := by
    norm_num [forward3,momentJ,firstMoment_f,prefixCorner0_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 1) (z := (1623 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

theorem prefixCorner0_certificate (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < momentJ firstMoment_f prefixCorner0_Y 0 p n :=
  momentJ_pos_of_forward firstMoment_f prefixCorner0_Y 0 p hn
    (prefixCorner0_forward0 p hp) (prefixCorner0_forward1 p hp).le
    (prefixCorner0_forward2 p hp).le (prefixCorner0_forward3 p hp).le

def prefixCorner1_Y : ℕ → ℚ
  | 0 => (-6119 / 25000)
  | 1 => (18477 / 5000)
  | 2 => (-170399 / 25000)
  | 3 => (22583 / 25000)
  | _ => 0

private theorem prefixCorner1_forward0 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward0 (momentJ firstMoment_f prefixCorner1_Y 0 p) 160 := by
  have he : forward0 (momentJ firstMoment_f prefixCorner1_Y 0 p) 160 =
      forwardQuartic (8847275691 / 250000) (-4167679041 / 12500) (136115284 / 625) (87507072 / 25) (16818176 / 25) (11/20-p) := by
    norm_num [forward0,momentJ,firstMoment_f,prefixCorner1_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 280000) (z := (1559 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner1_forward1 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward1 (momentJ firstMoment_f prefixCorner1_Y 0 p) 160 := by
  have he : forward1 (momentJ firstMoment_f prefixCorner1_Y 0 p) 160 =
      forwardQuartic (1406548828293 / 2000000000) (-169019962543 / 25000000) (12426825679 / 2500000) (4153360657 / 62500) (158657893 / 12500) (11/20-p) := by
    norm_num [forward1,momentJ,firstMoment_f,prefixCorner1_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 8000) (z := (791 / 5000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner1_forward2 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward2 (momentJ firstMoment_f prefixCorner1_Y 0 p) 160 := by
  have he : forward2 (momentJ firstMoment_f prefixCorner1_Y 0 p) 160 =
      forwardQuartic (9255800339 / 1000000000) (-282628901 / 3125000) (91213707 / 1250000) (13059133 / 15625) (991599 / 6250) (11/20-p) := by
    norm_num [forward2,momentJ,firstMoment_f,prefixCorner1_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 130) (z := (1603 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner1_forward3 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward3 (momentJ firstMoment_f prefixCorner1_Y 0 p) 160 := by
  have he : forward3 (momentJ firstMoment_f prefixCorner1_Y 0 p) 160 =
      forwardQuartic (60505569 / 1000000000) (-14973483 / 25000000) (81399 / 156250) (326427 / 62500) (6159 / 6250) (11/20-p) := by
    norm_num [forward3,momentJ,firstMoment_f,prefixCorner1_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 1) (z := (1623 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

theorem prefixCorner1_certificate (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < momentJ firstMoment_f prefixCorner1_Y 0 p n :=
  momentJ_pos_of_forward firstMoment_f prefixCorner1_Y 0 p hn
    (prefixCorner1_forward0 p hp) (prefixCorner1_forward1 p hp).le
    (prefixCorner1_forward2 p hp).le (prefixCorner1_forward3 p hp).le

def prefixCorner2_Y : ℕ → ℚ
  | 0 => (1199 / 500)
  | 1 => (-18477 / 6250)
  | 2 => (-75961 / 12500)
  | 3 => (22583 / 25000)
  | _ => 0

private theorem prefixCorner2_forward0 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward0 (momentJ firstMoment_f prefixCorner2_Y 9 p) 160 := by
  have he : forward0 (momentJ firstMoment_f prefixCorner2_Y 9 p) 160 =
      forwardQuartic (5061792099 / 250000) (-3105601047 / 12500) (261019804 / 625) (442265472 / 125) (16818176 / 25) (11/20-p) := by
    norm_num [forward0,momentJ,firstMoment_f,prefixCorner2_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 280000) (z := (1173 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner2_forward1 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward1 (momentJ firstMoment_f prefixCorner2_Y 9 p) 160 := by
  have he : forward1 (momentJ firstMoment_f prefixCorner2_Y 9 p) 160 =
      forwardQuartic (1027121402553 / 2000000000) (-35521062397 / 6250000) (18732471469 / 2500000) (2091508121 / 31250) (158657893 / 12500) (11/20-p) := by
    norm_num [forward1,momentJ,firstMoment_f,prefixCorner2_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 8000) (z := (1333 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner2_forward2 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward2 (momentJ firstMoment_f prefixCorner2_Y 9 p) 160 := by
  have he : forward2 (momentJ firstMoment_f prefixCorner2_Y 9 p) 160 =
      forwardQuartic (8074942199 / 1000000000) (-1045663649 / 12500000) (110984097 / 1250000) (26210651 / 31250) (991599 / 6250) (11/20-p) := by
    norm_num [forward2,momentJ,firstMoment_f,prefixCorner2_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 130) (z := (741 / 5000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner2_forward3 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward3 (momentJ firstMoment_f prefixCorner2_Y 9 p) 160 := by
  have he : forward3 (momentJ firstMoment_f prefixCorner2_Y 9 p) 160 =
      forwardQuartic (60505569 / 1000000000) (-14973483 / 25000000) (81399 / 156250) (326427 / 62500) (6159 / 6250) (11/20-p) := by
    norm_num [forward3,momentJ,firstMoment_f,prefixCorner2_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 1) (z := (1623 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

theorem prefixCorner2_certificate (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < momentJ firstMoment_f prefixCorner2_Y 9 p n :=
  momentJ_pos_of_forward firstMoment_f prefixCorner2_Y 9 p hn
    (prefixCorner2_forward0 p hp) (prefixCorner2_forward1 p hp).le
    (prefixCorner2_forward2 p hp).le (prefixCorner2_forward3 p hp).le

def prefixCorner3_Y : ℕ → ℚ
  | 0 => (-46 / 125)
  | 1 => (55431 / 25000)
  | 2 => (-59537 / 25000)
  | 3 => (2053 / 12500)
  | _ => 0

private theorem prefixCorner3_forward0 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward0 (momentJ firstMoment_f prefixCorner3_Y 0 p) 160 := by
  have he : forward0 (momentJ firstMoment_f prefixCorner3_Y 0 p) 160 =
      forwardQuartic (661778031 / 15625) (-1256599404 / 3125) (37378016 / 125) (439900416 / 125) (16818176 / 25) (11/20-p) := by
    norm_num [forward0,momentJ,firstMoment_f,prefixCorner3_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 280000) (z := (1659 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner3_forward1 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward1 (momentJ firstMoment_f prefixCorner3_Y 0 p) 160 := by
  have he : forward1 (momentJ firstMoment_f prefixCorner3_Y 0 p) 160 =
      forwardQuartic (1584460622823 / 2000000000) (-381475379531 / 50000000) (7495116137 / 1250000) (8336376899 / 125000) (158657893 / 12500) (11/20-p) := by
    norm_num [forward1,momentJ,firstMoment_f,prefixCorner3_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 8000) (z := (1647 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner3_forward2 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward2 (momentJ firstMoment_f prefixCorner3_Y 0 p) 160 := by
  have he : forward2 (momentJ firstMoment_f prefixCorner3_Y 0 p) 160 =
      forwardQuartic (9820275869 / 1000000000) (-2397483853 / 25000000) (49625601 / 625000) (52328917 / 62500) (991599 / 6250) (11/20-p) := by
    norm_num [forward2,momentJ,firstMoment_f,prefixCorner3_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 130) (z := (327 / 2000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner3_forward3 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward3 (momentJ firstMoment_f prefixCorner3_Y 0 p) 160 := by
  have he : forward3 (momentJ firstMoment_f prefixCorner3_Y 0 p) 160 =
      forwardQuartic (60505569 / 1000000000) (-14973483 / 25000000) (81399 / 156250) (326427 / 62500) (6159 / 6250) (11/20-p) := by
    norm_num [forward3,momentJ,firstMoment_f,prefixCorner3_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 1) (z := (1623 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

theorem prefixCorner3_certificate (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < momentJ firstMoment_f prefixCorner3_Y 0 p n :=
  momentJ_pos_of_forward firstMoment_f prefixCorner3_Y 0 p hn
    (prefixCorner3_forward0 p hp) (prefixCorner3_forward1 p hp).le
    (prefixCorner3_forward2 p hp).le (prefixCorner3_forward3 p hp).le

def prefixCorner4_Y : ℕ → ℚ
  | 0 => (-23519 / 25000)
  | 1 => (166293 / 25000)
  | 2 => (-244307 / 25000)
  | 3 => (22583 / 25000)
  | _ => 0

private theorem prefixCorner4_forward0 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward0 (momentJ firstMoment_f prefixCorner4_Y 0 p) 160 := by
  have he : forward0 (momentJ firstMoment_f prefixCorner4_Y 0 p) 160 =
      forwardQuartic (1820064687 / 50000) (-4074259329 / 12500) (89405428 / 625) (87507072 / 25) (16818176 / 25) (11/20-p) := by
    norm_num [forward0,momentJ,firstMoment_f,prefixCorner4_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 280000) (z := (1601 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner4_forward1 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward1 (momentJ firstMoment_f prefixCorner4_Y 0 p) 160 := by
  have he : forward1 (momentJ firstMoment_f prefixCorner4_Y 0 p) 160 =
      forwardQuartic (1430710537893 / 2000000000) (-166662297343 / 25000000) (10069160479 / 2500000) (4153360657 / 62500) (158657893 / 12500) (11/20-p) := by
    norm_num [forward1,momentJ,firstMoment_f,prefixCorner4_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 8000) (z := (1609 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner4_forward2 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward2 (momentJ firstMoment_f prefixCorner4_Y 0 p) 160 := by
  have he : forward2 (momentJ firstMoment_f prefixCorner4_Y 0 p) 160 =
      forwardQuartic (9327178739 / 1000000000) (-280781201 / 3125000) (83822907 / 1250000) (13059133 / 15625) (991599 / 6250) (11/20-p) := by
    norm_num [forward2,momentJ,firstMoment_f,prefixCorner4_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 130) (z := (101 / 625))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner4_forward3 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward3 (momentJ firstMoment_f prefixCorner4_Y 0 p) 160 := by
  have he : forward3 (momentJ firstMoment_f prefixCorner4_Y 0 p) 160 =
      forwardQuartic (60505569 / 1000000000) (-14973483 / 25000000) (81399 / 156250) (326427 / 62500) (6159 / 6250) (11/20-p) := by
    norm_num [forward3,momentJ,firstMoment_f,prefixCorner4_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 1) (z := (1623 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

theorem prefixCorner4_certificate (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < momentJ firstMoment_f prefixCorner4_Y 0 p n :=
  momentJ_pos_of_forward firstMoment_f prefixCorner4_Y 0 p hn
    (prefixCorner4_forward0 p hp) (prefixCorner4_forward1 p hp).le
    (prefixCorner4_forward2 p hp).le (prefixCorner4_forward3 p hp).le

def prefixCorner5_Y : ℕ → ℚ
  | 0 => (851 / 500)
  | 1 => 0
  | 2 => (-22583 / 2500)
  | 3 => (22583 / 25000)
  | _ => 0

private theorem prefixCorner5_forward0 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward0 (momentJ firstMoment_f prefixCorner5_Y 9 p) 160 := by
  have he : forward0 (momentJ firstMoment_f prefixCorner5_Y 9 p) 160 =
      forwardQuartic (5314839843 / 250000) (-602436267 / 2500) (214309948 / 625) (442265472 / 125) (16818176 / 25) (11/20-p) := by
    norm_num [forward0,momentJ,firstMoment_f,prefixCorner5_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 280000) (z := (301 / 2500))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner5_forward1 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward1 (momentJ firstMoment_f prefixCorner5_Y 9 p) 160 := by
  have he : forward1 (momentJ firstMoment_f prefixCorner5_Y 9 p) 160 =
      forwardQuartic (1051283112153 / 2000000000) (-34931646097 / 6250000) (16374806269 / 2500000) (2091508121 / 31250) (158657893 / 12500) (11/20-p) := by
    norm_num [forward1,momentJ,firstMoment_f,prefixCorner5_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 8000) (z := (271 / 2000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner5_forward2 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward2 (momentJ firstMoment_f prefixCorner5_Y 9 p) 160 := by
  have he : forward2 (momentJ firstMoment_f prefixCorner5_Y 9 p) 160 =
      forwardQuartic (8146320599 / 1000000000) (-1038272849 / 12500000) (103593297 / 1250000) (26210651 / 31250) (991599 / 6250) (11/20-p) := by
    norm_num [forward2,momentJ,firstMoment_f,prefixCorner5_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 130) (z := (747 / 5000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner5_forward3 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward3 (momentJ firstMoment_f prefixCorner5_Y 9 p) 160 := by
  have he : forward3 (momentJ firstMoment_f prefixCorner5_Y 9 p) 160 =
      forwardQuartic (60505569 / 1000000000) (-14973483 / 25000000) (81399 / 156250) (326427 / 62500) (6159 / 6250) (11/20-p) := by
    norm_num [forward3,momentJ,firstMoment_f,prefixCorner5_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 1) (z := (1623 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

theorem prefixCorner5_certificate (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < momentJ firstMoment_f prefixCorner5_Y 9 p n :=
  momentJ_pos_of_forward firstMoment_f prefixCorner5_Y 9 p hn
    (prefixCorner5_forward0 p hp) (prefixCorner5_forward1 p hp).le
    (prefixCorner5_forward2 p hp).le (prefixCorner5_forward3 p hp).le

def prefixCorner6_Y : ℕ → ℚ
  | 0 => (369 / 500)
  | 1 => (-6159 / 5000)
  | 2 => (-22583 / 25000)
  | 3 => (2053 / 6250)
  | _ => 0

private theorem prefixCorner6_forward0 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward0 (momentJ firstMoment_f prefixCorner6_Y 2 p) 160 := by
  have he : forward0 (momentJ firstMoment_f prefixCorner6_Y 2 p) 160 =
      forwardQuartic (4424731359 / 125000) (-467221371 / 1250) (47938648 / 125) (440425984 / 125) (16818176 / 25) (11/20-p) := by
    norm_num [forward0,momentJ,firstMoment_f,prefixCorner6_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 280000) (z := (191 / 1250))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner6_forward1 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward1 (momentJ firstMoment_f prefixCorner6_Y 2 p) 160 := by
  have he : forward1 (momentJ firstMoment_f prefixCorner6_Y 2 p) 160 =
      forwardQuartic (1410015021963 / 2000000000) (-363519107541 / 50000000) (2206947573 / 312500) (8342967029 / 125000) (158657893 / 12500) (11/20-p) := by
    norm_num [forward1,momentJ,firstMoment_f,prefixCorner6_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 8000) (z := (39 / 250))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner6_forward2 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward2 (momentJ firstMoment_f prefixCorner6_Y 2 p) 160 := by
  have he : forward2 (momentJ firstMoment_f prefixCorner6_Y 2 p) 160 =
      forwardQuartic (9276907409 / 1000000000) (-2340945863 / 25000000) (6725432 / 78125) (52349447 / 62500) (991599 / 6250) (11/20-p) := by
    norm_num [forward2,momentJ,firstMoment_f,prefixCorner6_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 130) (z := (199 / 1250))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner6_forward3 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward3 (momentJ firstMoment_f prefixCorner6_Y 2 p) 160 := by
  have he : forward3 (momentJ firstMoment_f prefixCorner6_Y 2 p) 160 =
      forwardQuartic (60505569 / 1000000000) (-14973483 / 25000000) (81399 / 156250) (326427 / 62500) (6159 / 6250) (11/20-p) := by
    norm_num [forward3,momentJ,firstMoment_f,prefixCorner6_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 1) (z := (1623 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

theorem prefixCorner6_certificate (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < momentJ firstMoment_f prefixCorner6_Y 2 p n :=
  momentJ_pos_of_forward firstMoment_f prefixCorner6_Y 2 p hn
    (prefixCorner6_forward0 p hp) (prefixCorner6_forward1 p hp).le
    (prefixCorner6_forward2 p hp).le (prefixCorner6_forward3 p hp).le

def prefixCorner7_Y : ℕ → ℚ
  | 0 => (4131 / 25000)
  | 1 => (80067 / 25000)
  | 2 => (-207353 / 25000)
  | 3 => (26689 / 25000)
  | _ => 0

private theorem prefixCorner7_forward0 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward0 (momentJ firstMoment_f prefixCorner7_Y 2 p) 160 := by
  have he : forward0 (momentJ firstMoment_f prefixCorner7_Y 2 p) 160 =
      forwardQuartic (7361337657 / 250000) (-3720075423 / 12500) (142208588 / 625) (438060928 / 125) (16818176 / 25) (11/20-p) := by
    norm_num [forward0,momentJ,firstMoment_f,prefixCorner7_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 280000) (z := (91 / 625))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner7_forward1 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward1 (momentJ firstMoment_f prefixCorner7_Y 2 p) 160 := by
  have he : forward1 (momentJ firstMoment_f prefixCorner7_Y 2 p) 160 =
      forwardQuartic (1256264937033 / 2000000000) (-39421040337 / 6250000) (12734508789 / 2500000) (2078327861 / 31250) (158657893 / 12500) (11/20-p) := by
    norm_num [forward1,momentJ,firstMoment_f,prefixCorner7_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 8000) (z := (379 / 2500))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner7_forward2 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward2 (momentJ firstMoment_f prefixCorner7_Y 2 p) 160 := by
  have he : forward2 (momentJ firstMoment_f prefixCorner7_Y 2 p) 160 =
      forwardQuartic (8783810279 / 1000000000) (-1094855809 / 12500000) (92178617 / 1250000) (26128531 / 31250) (991599 / 6250) (11/20-p) := by
    norm_num [forward2,momentJ,firstMoment_f,prefixCorner7_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 130) (z := (393 / 2500))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner7_forward3 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward3 (momentJ firstMoment_f prefixCorner7_Y 2 p) 160 := by
  have he : forward3 (momentJ firstMoment_f prefixCorner7_Y 2 p) 160 =
      forwardQuartic (60505569 / 1000000000) (-14973483 / 25000000) (81399 / 156250) (326427 / 62500) (6159 / 6250) (11/20-p) := by
    norm_num [forward3,momentJ,firstMoment_f,prefixCorner7_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 1) (z := (1623 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

theorem prefixCorner7_certificate (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < momentJ firstMoment_f prefixCorner7_Y 2 p n :=
  momentJ_pos_of_forward firstMoment_f prefixCorner7_Y 2 p hn
    (prefixCorner7_forward0 p hp) (prefixCorner7_forward1 p hp).le
    (prefixCorner7_forward2 p hp).le (prefixCorner7_forward3 p hp).le

def prefixCorner8_Y : ℕ → ℚ
  | 0 => (351 / 125)
  | 1 => (-43113 / 12500)
  | 2 => (-47219 / 6250)
  | 3 => (26689 / 25000)
  | _ => 0

private theorem prefixCorner8_forward0 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward0 (momentJ firstMoment_f prefixCorner8_Y 11 p) 160 := by
  have he : forward0 (momentJ firstMoment_f prefixCorner8_Y 11 p) 160 =
      forwardQuartic (715170813 / 50000) (-2657997429 / 12500) (267113108 / 625) (88558208 / 25) (16818176 / 25) (11/20-p) := by
    norm_num [forward0,momentJ,firstMoment_f,prefixCorner8_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 280000) (z := (529 / 5000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner8_forward1 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward1 (momentJ firstMoment_f prefixCorner8_Y 11 p) 160 := by
  have he : forward1 (momentJ firstMoment_f prefixCorner8_Y 11 p) 160 =
      forwardQuartic (876837511293 / 2000000000) (-130748448393 / 25000000) (19040154579 / 2500000) (4186311307 / 62500) (158657893 / 12500) (11/20-p) := by
    norm_num [forward1,momentJ,firstMoment_f,prefixCorner8_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 8000) (z := (1263 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner8_forward2 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward2 (momentJ firstMoment_f prefixCorner8_Y 11 p) 160 := by
  have he : forward2 (momentJ firstMoment_f prefixCorner8_Y 11 p) 160 =
      forwardQuartic (7602952139 / 1000000000) (-505001927 / 6250000) (111949007 / 1250000) (13110458 / 15625) (991599 / 6250) (11/20-p) := by
    norm_num [forward2,momentJ,firstMoment_f,prefixCorner8_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 130) (z := (29 / 200))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner8_forward3 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward3 (momentJ firstMoment_f prefixCorner8_Y 11 p) 160 := by
  have he : forward3 (momentJ firstMoment_f prefixCorner8_Y 11 p) 160 =
      forwardQuartic (60505569 / 1000000000) (-14973483 / 25000000) (81399 / 156250) (326427 / 62500) (6159 / 6250) (11/20-p) := by
    norm_num [forward3,momentJ,firstMoment_f,prefixCorner8_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 1) (z := (1623 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

theorem prefixCorner8_certificate (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < momentJ firstMoment_f prefixCorner8_Y 11 p n :=
  momentJ_pos_of_forward firstMoment_f prefixCorner8_Y 11 p hn
    (prefixCorner8_forward0 p hp) (prefixCorner8_forward1 p hp).le
    (prefixCorner8_forward2 p hp).le (prefixCorner8_forward3 p hp).le

def prefixCorner9_Y : ℕ → ℚ
  | 0 => (21 / 500)
  | 1 => (43113 / 25000)
  | 2 => (-96491 / 25000)
  | 3 => (2053 / 6250)
  | _ => 0

private theorem prefixCorner9_forward0 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward0 (momentJ firstMoment_f prefixCorner9_Y 2 p) 160 := by
  have he : forward0 (momentJ firstMoment_f prefixCorner9_Y 2 p) 160 =
      forwardQuartic (4551255231 / 125000) (-2289396999 / 6250) (192983384 / 625) (440425984 / 125) (16818176 / 25) (11/20-p) := by
    norm_num [forward0,momentJ,firstMoment_f,prefixCorner9_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 280000) (z := (783 / 5000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner9_forward1 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward1 (momentJ firstMoment_f prefixCorner9_Y 2 p) 160 := by
  have he : forward1 (momentJ firstMoment_f prefixCorner9_Y 2 p) 160 =
      forwardQuartic (1434176731563 / 2000000000) (-358803777141 / 50000000) (1912239423 / 312500) (8342967029 / 125000) (158657893 / 12500) (11/20-p) := by
    norm_num [forward1,momentJ,firstMoment_f,prefixCorner9_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 8000) (z := (317 / 2000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner9_forward2 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward2 (momentJ firstMoment_f prefixCorner9_Y 2 p) 160 := by
  have he : forward2 (momentJ firstMoment_f prefixCorner9_Y 2 p) 160 =
      forwardQuartic (9348285809 / 1000000000) (-2326164263 / 25000000) (6263507 / 78125) (52349447 / 62500) (991599 / 6250) (11/20-p) := by
    norm_num [forward2,momentJ,firstMoment_f,prefixCorner9_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 130) (z := (801 / 5000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner9_forward3 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward3 (momentJ firstMoment_f prefixCorner9_Y 2 p) 160 := by
  have he : forward3 (momentJ firstMoment_f prefixCorner9_Y 2 p) 160 =
      forwardQuartic (60505569 / 1000000000) (-14973483 / 25000000) (81399 / 156250) (326427 / 62500) (6159 / 6250) (11/20-p) := by
    norm_num [forward3,momentJ,firstMoment_f,prefixCorner9_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 1) (z := (1623 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

theorem prefixCorner9_certificate (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < momentJ firstMoment_f prefixCorner9_Y 2 p n :=
  momentJ_pos_of_forward firstMoment_f prefixCorner9_Y 2 p hn
    (prefixCorner9_forward0 p hp) (prefixCorner9_forward1 p hp).le
    (prefixCorner9_forward2 p hp).le (prefixCorner9_forward3 p hp).le

def prefixCorner10_Y : ℕ → ℚ
  | 0 => (-13269 / 25000)
  | 1 => (6159 / 1000)
  | 2 => (-281261 / 25000)
  | 3 => (26689 / 25000)
  | _ => 0

private theorem prefixCorner10_forward0 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward0 (momentJ firstMoment_f prefixCorner10_Y 2 p) 160 := by
  have he : forward0 (momentJ firstMoment_f prefixCorner10_Y 2 p) 160 =
      forwardQuartic (7614385401 / 250000) (-3626655711 / 12500) (95498732 / 625) (438060928 / 125) (16818176 / 25) (11/20-p) := by
    norm_num [forward0,momentJ,firstMoment_f,prefixCorner10_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 280000) (z := (187 / 1250))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner10_forward1 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward1 (momentJ firstMoment_f prefixCorner10_Y 2 p) 160 := by
  have he : forward1 (momentJ firstMoment_f prefixCorner10_Y 2 p) 160 =
      forwardQuartic (1280426646633 / 2000000000) (-38831624037 / 6250000) (10376843589 / 2500000) (2078327861 / 31250) (158657893 / 12500) (11/20-p) := by
    norm_num [forward1,momentJ,firstMoment_f,prefixCorner10_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 8000) (z := (771 / 5000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner10_forward2 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward2 (momentJ firstMoment_f prefixCorner10_Y 2 p) 160 := by
  have he : forward2 (momentJ firstMoment_f prefixCorner10_Y 2 p) 160 =
      forwardQuartic (8855188679 / 1000000000) (-1087465009 / 12500000) (84787817 / 1250000) (26128531 / 31250) (991599 / 6250) (11/20-p) := by
    norm_num [forward2,momentJ,firstMoment_f,prefixCorner10_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 130) (z := (317 / 2000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner10_forward3 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward3 (momentJ firstMoment_f prefixCorner10_Y 2 p) 160 := by
  have he : forward3 (momentJ firstMoment_f prefixCorner10_Y 2 p) 160 =
      forwardQuartic (60505569 / 1000000000) (-14973483 / 25000000) (81399 / 156250) (326427 / 62500) (6159 / 6250) (11/20-p) := by
    norm_num [forward3,momentJ,firstMoment_f,prefixCorner10_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 1) (z := (1623 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

theorem prefixCorner10_certificate (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < momentJ firstMoment_f prefixCorner10_Y 2 p n :=
  momentJ_pos_of_forward firstMoment_f prefixCorner10_Y 2 p hn
    (prefixCorner10_forward0 p hp) (prefixCorner10_forward1 p hp).le
    (prefixCorner10_forward2 p hp).le (prefixCorner10_forward3 p hp).le

def prefixCorner11_Y : ℕ → ℚ
  | 0 => (264 / 125)
  | 1 => (-6159 / 12500)
  | 2 => (-32848 / 3125)
  | 3 => (26689 / 25000)
  | _ => 0

private theorem prefixCorner11_forward0 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward0 (momentJ firstMoment_f prefixCorner11_Y 11 p) 160 := by
  have he : forward0 (momentJ firstMoment_f prefixCorner11_Y 11 p) 160 =
      forwardQuartic (3828901809 / 250000) (-2564577717 / 12500) (220403252 / 625) (88558208 / 25) (16818176 / 25) (11/20-p) := by
    norm_num [forward0,momentJ,firstMoment_f,prefixCorner11_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 280000) (z := (217 / 2000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner11_forward1 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward1 (momentJ firstMoment_f prefixCorner11_Y 11 p) 160 := by
  have he : forward1 (momentJ firstMoment_f prefixCorner11_Y 11 p) 160 =
      forwardQuartic (900999220893 / 2000000000) (-128390783193 / 25000000) (16682489379 / 2500000) (4186311307 / 62500) (158657893 / 12500) (11/20-p) := by
    norm_num [forward1,momentJ,firstMoment_f,prefixCorner11_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 8000) (z := (321 / 2500))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner11_forward2 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward2 (momentJ firstMoment_f prefixCorner11_Y 11 p) 160 := by
  have he : forward2 (momentJ firstMoment_f prefixCorner11_Y 11 p) 160 =
      forwardQuartic (7674330539 / 1000000000) (-501306527 / 6250000) (104558207 / 1250000) (13110458 / 15625) (991599 / 6250) (11/20-p) := by
    norm_num [forward2,momentJ,firstMoment_f,prefixCorner11_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 130) (z := (73 / 500))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner11_forward3 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward3 (momentJ firstMoment_f prefixCorner11_Y 11 p) 160 := by
  have he : forward3 (momentJ firstMoment_f prefixCorner11_Y 11 p) 160 =
      forwardQuartic (60505569 / 1000000000) (-14973483 / 25000000) (81399 / 156250) (326427 / 62500) (6159 / 6250) (11/20-p) := by
    norm_num [forward3,momentJ,firstMoment_f,prefixCorner11_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 1) (z := (1623 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

theorem prefixCorner11_certificate (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < momentJ firstMoment_f prefixCorner11_Y 11 p n :=
  momentJ_pos_of_forward firstMoment_f prefixCorner11_Y 11 p hn
    (prefixCorner11_forward0 p hp) (prefixCorner11_forward1 p hp).le
    (prefixCorner11_forward2 p hp).le (prefixCorner11_forward3 p hp).le

def prefixCorner12_Y : ℕ → ℚ
  | 0 => (31 / 50)
  | 1 => (-18477 / 25000)
  | 2 => (-34901 / 25000)
  | 3 => (2053 / 6250)
  | _ => 0

private theorem prefixCorner12_forward0 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward0 (momentJ firstMoment_f prefixCorner12_Y 2 p) 160 := by
  have he : forward0 (momentJ firstMoment_f prefixCorner12_Y 2 p) 160 =
      forwardQuartic (4439538171 / 125000) (-2328321879 / 6250) (231908264 / 625) (440425984 / 125) (16818176 / 25) (11/20-p) := by
    norm_num [forward0,momentJ,firstMoment_f,prefixCorner12_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 280000) (z := (307 / 2000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner12_forward1 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward1 (momentJ firstMoment_f prefixCorner12_Y 2 p) 160 := by
  have he : forward1 (momentJ firstMoment_f prefixCorner12_Y 2 p) 160 =
      forwardQuartic (1412769973563 / 2000000000) (-362733219141 / 50000000) (539457387 / 78125) (8342967029 / 125000) (158657893 / 12500) (11/20-p) := by
    norm_num [forward1,momentJ,firstMoment_f,prefixCorner12_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 8000) (z := (391 / 2500))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner12_forward2 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward2 (momentJ firstMoment_f prefixCorner12_Y 2 p) 160 := by
  have he : forward2 (momentJ firstMoment_f prefixCorner12_Y 2 p) 160 =
      forwardQuartic (9284803809 / 1000000000) (-2338482263 / 25000000) (13296889 / 156250) (52349447 / 62500) (991599 / 6250) (11/20-p) := by
    norm_num [forward2,momentJ,firstMoment_f,prefixCorner12_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 130) (z := (797 / 5000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner12_forward3 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward3 (momentJ firstMoment_f prefixCorner12_Y 2 p) 160 := by
  have he : forward3 (momentJ firstMoment_f prefixCorner12_Y 2 p) 160 =
      forwardQuartic (60505569 / 1000000000) (-14973483 / 25000000) (81399 / 156250) (326427 / 62500) (6159 / 6250) (11/20-p) := by
    norm_num [forward3,momentJ,firstMoment_f,prefixCorner12_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 1) (z := (1623 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

theorem prefixCorner12_certificate (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < momentJ firstMoment_f prefixCorner12_Y 2 p n :=
  momentJ_pos_of_forward firstMoment_f prefixCorner12_Y 2 p hn
    (prefixCorner12_forward0 p hp) (prefixCorner12_forward1 p hp).le
    (prefixCorner12_forward2 p hp).le (prefixCorner12_forward3 p hp).le

def prefixCorner13_Y : ℕ → ℚ
  | 0 => (1181 / 25000)
  | 1 => (18477 / 5000)
  | 2 => (-219671 / 25000)
  | 3 => (26689 / 25000)
  | _ => 0

private theorem prefixCorner13_forward0 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward0 (momentJ firstMoment_f prefixCorner13_Y 2 p) 160 := by
  have he : forward0 (momentJ firstMoment_f prefixCorner13_Y 2 p) 160 =
      forwardQuartic (7390951281 / 250000) (-3704505471 / 12500) (134423612 / 625) (438060928 / 125) (16818176 / 25) (11/20-p) := by
    norm_num [forward0,momentJ,firstMoment_f,prefixCorner13_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 280000) (z := (1463 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner13_forward1 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward1 (momentJ firstMoment_f prefixCorner13_Y 2 p) 160 := by
  have he : forward1 (momentJ firstMoment_f prefixCorner13_Y 2 p) 160 =
      forwardQuartic (1259019888633 / 2000000000) (-39322804287 / 6250000) (12341564589 / 2500000) (2078327861 / 31250) (158657893 / 12500) (11/20-p) := by
    norm_num [forward1,momentJ,firstMoment_f,prefixCorner13_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 8000) (z := (19 / 125))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner13_forward2 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward2 (momentJ firstMoment_f prefixCorner13_Y 2 p) 160 := by
  have he : forward2 (momentJ firstMoment_f prefixCorner13_Y 2 p) 160 =
      forwardQuartic (8791706679 / 1000000000) (-1093624009 / 12500000) (90946817 / 1250000) (26128531 / 31250) (991599 / 6250) (11/20-p) := by
    norm_num [forward2,momentJ,firstMoment_f,prefixCorner13_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 130) (z := (787 / 5000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner13_forward3 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward3 (momentJ firstMoment_f prefixCorner13_Y 2 p) 160 := by
  have he : forward3 (momentJ firstMoment_f prefixCorner13_Y 2 p) 160 =
      forwardQuartic (60505569 / 1000000000) (-14973483 / 25000000) (81399 / 156250) (326427 / 62500) (6159 / 6250) (11/20-p) := by
    norm_num [forward3,momentJ,firstMoment_f,prefixCorner13_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 1) (z := (1623 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

theorem prefixCorner13_certificate (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < momentJ firstMoment_f prefixCorner13_Y 2 p n :=
  momentJ_pos_of_forward firstMoment_f prefixCorner13_Y 2 p hn
    (prefixCorner13_forward0 p hp) (prefixCorner13_forward1 p hp).le
    (prefixCorner13_forward2 p hp).le (prefixCorner13_forward3 p hp).le

def prefixCorner14_Y : ℕ → ℚ
  | 0 => (269 / 100)
  | 1 => (-18477 / 6250)
  | 2 => (-100597 / 12500)
  | 3 => (26689 / 25000)
  | _ => 0

private theorem prefixCorner14_forward0 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward0 (momentJ firstMoment_f prefixCorner14_Y 11 p) 160 := by
  have he : forward0 (momentJ firstMoment_f prefixCorner14_Y 11 p) 160 =
      forwardQuartic (3605467689 / 250000) (-2642427477 / 12500) (259328132 / 625) (88558208 / 25) (16818176 / 25) (11/20-p) := by
    norm_num [forward0,momentJ,firstMoment_f,prefixCorner14_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 280000) (z := (1063 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner14_forward1 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward1 (momentJ firstMoment_f prefixCorner14_Y 11 p) 160 := by
  have he : forward1 (momentJ firstMoment_f prefixCorner14_Y 11 p) 160 =
      forwardQuartic (879592462893 / 2000000000) (-130355504193 / 25000000) (18647210379 / 2500000) (4186311307 / 62500) (158657893 / 12500) (11/20-p) := by
    norm_num [forward1,momentJ,firstMoment_f,prefixCorner14_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 8000) (z := (633 / 5000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner14_forward2 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward2 (momentJ firstMoment_f prefixCorner14_Y 11 p) 160 := by
  have he : forward2 (momentJ firstMoment_f prefixCorner14_Y 11 p) 160 =
      forwardQuartic (7610848539 / 1000000000) (-504386027 / 6250000) (110717207 / 1250000) (13110458 / 15625) (991599 / 6250) (11/20-p) := by
    norm_num [forward2,momentJ,firstMoment_f,prefixCorner14_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 130) (z := (363 / 2500))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

private theorem prefixCorner14_forward3 (p : ℚ) (hp : p ≤ 11/20) :
    0 < forward3 (momentJ firstMoment_f prefixCorner14_Y 11 p) 160 := by
  have he : forward3 (momentJ firstMoment_f prefixCorner14_Y 11 p) 160 =
      forwardQuartic (60505569 / 1000000000) (-14973483 / 25000000) (81399 / 156250) (326427 / 62500) (6159 / 6250) (11/20-p) := by
    norm_num [forward3,momentJ,firstMoment_f,prefixCorner14_Y,forwardQuartic] <;> ring
  rw [he]
  apply forwardQuartic_pos (b := 1) (z := (1623 / 10000))
  all_goals first | exact sub_nonneg.mpr hp | norm_num [forwardQuartic,forwardQuarticDeriv]

theorem prefixCorner14_certificate (p : ℚ) (hp : p ≤ 11/20) (n : ℕ) (hn : 160 ≤ n) :
    0 < momentJ firstMoment_f prefixCorner14_Y 11 p n :=
  momentJ_pos_of_forward firstMoment_f prefixCorner14_Y 11 p hn
    (prefixCorner14_forward0 p hp) (prefixCorner14_forward1 p hp).le
    (prefixCorner14_forward2 p hp).le (prefixCorner14_forward3 p hp).le

#print axioms prefixCorner0_certificate
#print axioms prefixCorner14_certificate

end HTTrees.ForestAnalytic
