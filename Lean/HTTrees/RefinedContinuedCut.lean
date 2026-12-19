module

public import HTTrees.ContinuedHeadGrid
public import HTTrees.TerminalRunGain

@[expose] public section

namespace HTTrees

open Finset ForestAnalytic

theorem terminalRun_eq_nearRun {n : ℕ} (A : Finset (Fin n)) (ha : A.card<n) :
    terminalRun A=nearRun (toNatFace A) n := by
  obtain ⟨l,hl,hf,ht⟩ := exists_last_failure_of_card_lt ha
  have E : l+1+(n-(l+1))=n := by omega
  have T := faceWord_terminal_last_failure (d:=n-(l+1)) hf (by simpa only [E] using ht)
  rw [E] at T
  have H (t : ℕ) (ht' : t≤n) : t≤terminalRun A ↔ t≤n-(l+1) := by
    rw [le_terminalRun_iff A ht',← show toNatFace ((lowerBlock n t)ᶜ)⊆toNatFace A ↔
      (lowerBlock n t)ᶜ⊆A from Finset.map_subset_map, toNatFace_upperBlock]
    exact highBlock_subset_iff_last_failure hl hf ht
  change terminalRun A=terminalSuccesses (faceWord (toNatFace A) n)
  rw [T]
  exact le_antisymm ((H _ (terminalRun_le A)).mp le_rfl) ((H _ (by omega)).mpr le_rfl)

noncomputable def continuedWeight {n : ℕ} (k : ℕ) (w : ℕ→ℚ) (s : ℚ) : ℚ :=
  ∑ A∈continuedHeadLayer (n:=n) k s, w (terminalRun A)

noncomputable def continuedBadCount {n : ℕ} (k I : ℕ) (s : ℚ) : ℕ :=
  #((continuedHeadLayer (n:=n) k s).filter (fun A => I≤terminalRun A))

theorem continuedWeight_mono {n k : ℕ} {w : ℕ→ℚ} (h : ∀ i≤k,0≤w i) :
    Monotone (continuedWeight (n:=n) k w) := by
  intro s t H
  exact sum_le_sum_of_subset_of_nonneg (continuedHeadLayer_mono H)
    (fun A ha _ => h _ ((terminalRun_le_card A).trans_eq (mem_continuedHeadLayer.mp ha).1))

theorem continuedBadCount_mono {n k I : ℕ} :
    Monotone (continuedBadCount (n:=n) k I) :=
  fun _ _ H => card_le_card (filter_subset_filter _ (continuedHeadLayer_mono H))

theorem continuedWeight_zero {n k : ℕ} (w : ℕ→ℚ) : continuedWeight (n:=n) k w 0=0 := by
  simp [continuedWeight,continuedHeadLayer_zero]

theorem continuedWeight_gap_bound {n k I : ℕ} {U : Finset (Finset (Fin n))}
    (hk : k<n) (hI : I≤k+1) (hU : (U : Set (Finset (Fin n))).Sized k)
    (hShift : ShiftedFaces (U.image toNatFace))
    (w : ℕ→ℚ) (w0 : 0<I → 1≤w 0) (hMon : ∀ t, t+1<I → w t≤w (t+1))
    (hNon : ∀ i≤k,0≤w i) (s : ℚ) :
    let a := continuedWeight (n:=n) k w s - ∑ A∈U,w (terminalRun A)
    let g : ℤ := (continuedHeadLayer (n:=n) k s).card-U.card
    let B := continuedBadCount (n:=n) k I s
    0≤a → (g : ℚ)-a≤B := by
  let L := continuedHeadLayer (n:=n) k s
  let R := L.filter (fun A => terminalRun A<I)
  let B := L.filter (fun A => I≤terminalRun A)
  have E : R.card+B.card=L.card := by
    change #(L.filter (fun A => terminalRun A<I))+
      #(L.filter (fun A => I≤terminalRun A))=L.card
    simpa only [not_lt] using card_filter_add_card_filter_not
      (s:=L) (p:=fun A => terminalRun A<I)
  dsimp only
  intro ha
  have E' : ((R.card : ℕ) : ℚ)+B.card=L.card := by exact_mod_cast E
  change ((↑((L.card : ℤ)-(U.card : ℤ)) : ℚ) -
    (continuedWeight (n:=n) k w s-∑ A∈U,w (terminalRun A)))≤(B.card : ℚ)
  push_cast
  by_cases H : U.card≤R.card
  · have K := lexInitial_terminalRun_gain hk.le hI hU hShift (continuedHeadLayer_lexInitial hk s)
      w w0 hMon hNon H
    change (R.card : ℚ)-U.card≤continuedWeight (n:=n) k w s-∑ A∈U,w (terminalRun A) at K
    linarith only [K,E']
  · have F : (R.card : ℚ)<U.card := by exact_mod_cast (lt_of_not_ge H)
    linarith only [ha,E',F]

theorem continuedWeight_infeasible_gap {n k I : ℕ} {U : Finset (Finset (Fin n))}
    (hk : k<n) (hI : I≤k+1) (hU : (U : Set (Finset (Fin n))).Sized k)
    (hShift : ShiftedFaces (U.image toNatFace))
    (w : ℕ→ℚ) (w0 : 0<I → 1≤w 0) (hMon : ∀ t, t+1<I → w t≤w (t+1))
    (hNon : ∀ i≤k,0≤w i) (s : ℚ)
    (hfail : continuedWeight (n:=n) k w s < ∑ A∈U,w (terminalRun A)) :
    ((continuedHeadLayer (n:=n) k s).card : ℤ)-U.card≤continuedBadCount (n:=n) k I s := by
  let L := continuedHeadLayer (n:=n) k s
  let R := L.filter (fun A => terminalRun A<I)
  let B := L.filter (fun A => I≤terminalRun A)
  have E : R.card+B.card=L.card := by
    change #(L.filter (fun A => terminalRun A<I))+
      #(L.filter (fun A => I≤terminalRun A))=L.card
    simpa only [not_lt] using card_filter_add_card_filter_not
      (s:=L) (p:=fun A => terminalRun A<I)
  have F : R.card<U.card := by
    by_contra! h
    have K := lexInitial_terminalRun_gain hk.le hI hU hShift (continuedHeadLayer_lexInitial hk s)
      w w0 hMon hNon h
    have g : (U.card : ℚ)≤R.card := by exact_mod_cast h
    change (R.card : ℚ)-U.card≤continuedWeight (n:=n) k w s-∑ A∈U,w (terminalRun A) at K
    linarith only [g,K,hfail]
  change ((L.card : ℤ)-(U.card : ℤ))≤(B.card : ℤ)
  omega

theorem continuedGrid_first_feasible {n k I t : ℕ} {U : Finset (Finset (Fin n))}
    (hk : k<n) (hI : I≤k+1) (hU : (U : Set (Finset (Fin n))).Sized k)
    (hShift : ShiftedFaces (U.image toNatFace))
    (w : ℕ→ℚ) (w0 : 0<I → 1≤w 0) (hMon : ∀ q, q+1<I → w q≤w (q+1))
    (hNon : ∀ i≤k,0≤w i)
    (hfail : continuedWeight (n:=n) k w (continuedGrid n t) < ∑ A∈U,w (terminalRun A))
    (hsucc : (∑ A∈U,w (terminalRun A)) ≤ continuedWeight (n:=n) k w (continuedGrid n (t+1))) :
    let s := continuedGrid n (t+1)
    continuedHeadGap (n:=n) k s=∅ ∧
      ((continuedHeadLayer (n:=n) k s).card : ℤ)-U.card≤(continuedBadCount (n:=n) k I s : ℤ)+1 := by
  let P := continuedHeadLayer (n:=n) k (continuedGrid n t)
  let Q := continuedHeadLayer (n:=n) k (continuedGrid n (t+1))
  have sub : P⊆Q := continuedHeadLayer_mono (continuedGrid_mono n (Nat.le_succ _))
  have hne : (Q\P).Nonempty := by
    by_contra! h
    have same := Finset.sdiff_eq_empty_iff_subset.mp h
    have E := Finset.Subset.antisymm sub same
    unfold continuedWeight at hfail hsucc
    change (∑ A∈P,w (terminalRun A))<_ at hfail
    change _≤∑ A∈Q,w (terminalRun A) at hsucc
    linarith only [hfail,hsucc.trans_eq (congrArg (fun T => ∑ A∈T,w (terminalRun A)) E.symm)]
  obtain ⟨A,hA⟩ := hne
  have hEntry := (continuedGrid_entering_endpoint hk hA).1
  have aCard := (mem_continuedHeadLayer.mp (mem_sdiff.mp hA).1).1
  have eGap := continuedHeadLayer_at_entry_gap_empty hk aCard
  rw [hEntry] at eGap
  refine ⟨eGap,?_⟩
  have cj : #(Q\P)≤1 := continuedGrid_entering_card_le_one hk
  rw [card_sdiff_of_subset sub] at cj
  have cg := continuedWeight_infeasible_gap hk hI hU hShift w w0 hMon hNon _ hfail
  have bm : continuedBadCount (n:=n) k I (continuedGrid n t)≤
      continuedBadCount (n:=n) k I (continuedGrid n (t+1)) :=
    continuedBadCount_mono (continuedGrid_mono n (Nat.le_succ _))
  have c := card_le_card sub
  change (P.card : ℤ)-U.card≤_ at cg
  change (Q.card : ℤ)-U.card≤_
  omega

theorem refined_continued_balance {n k j I J : ℕ} {U V : Finset (Finset (Fin n))}
    (hk : k<n) (hj : j<n) (hI : I≤k+1) (hJ : J≤j+1)
    (hU : (U : Set (Finset (Fin n))).Sized k) (hV : (V : Set (Finset (Fin n))).Sized j)
    (hsU : ShiftedFaces (U.image toNatFace)) (hsV : ShiftedFaces (V.image toNatFace))
    (w z : ℕ→ℚ)
    (w0 : 0<I → 1≤w 0) (wm : ∀ i, i+1<I → w i≤w (i+1)) (wp : ∀ i≤k,0≤w i)
    (z0 : 0<J → 1≤z 0) (zm : ∀ i, i+1<J → z i≤z (i+1)) (zp : ∀ i≤j,0≤z i)
    (x y : ℚ→ℚ)
    (hx : ∀ s, x s≤
      ((continuedHeadLayer (n:=n) j (1-s)).card : ℚ)-V.card+
      (continuedHeadGap (n:=n) j (1-s)).card-
      (continuedWeight (n:=n) k w s-∑ A∈U,w (terminalRun A)))
    (hy : ∀ s, y s≤
      ((continuedHeadLayer (n:=n) k s).card : ℚ)-U.card+
      (continuedHeadGap (n:=n) k s).card-
      (continuedWeight (n:=n) j z (1-s)-∑ A∈V,z (terminalRun A)))
    (common : ∃ t≤2^(n+1),
      (∑ A∈U,w (terminalRun A))≤continuedWeight (n:=n) k w (continuedGrid n t) ∧
      (∑ A∈V,z (terminalRun A))≤continuedWeight (n:=n) j z (1-continuedGrid n t)) :
    ∃ s : ℚ, 0≤s ∧ s≤1 ∧
      RefinedNearError (continuedBadCount (n:=n) k I s) (continuedBadCount (n:=n) j J (1-s)) (x s) (y s) := by
  let D := 2^(n+1)
  let c := continuedGrid n
  let ax := ∑ A∈U,w (terminalRun A)
  let aw := ∑ A∈V,z (terminalRun A)
  let TX := continuedWeight (n:=n) k w
  let TW := continuedWeight (n:=n) j z
  let fX (t : ℕ) := ax≤TX (c t)
  let fW (t : ℕ) := aw≤TW (c t)
  obtain ⟨tt,ht,htx,htw⟩ := common
  have E (t : ℕ) (h : t≤D) : 1-c t=c (D-t) := continuedGrid_reflect h
  change fX tt at htx
  change aw≤TW (1-c tt) at htw
  rw [E tt ht] at htw
  have exX : ∃ t,fX t := ⟨tt,htx⟩
  have exW : ∃ t,fW t := ⟨D-tt,htw⟩
  let lo := Nat.find exX
  let rr := Nat.find exW
  let hi := D-rr
  have elo : lo≤tt := Nat.find_min' exX htx
  have err : rr≤D-tt := Nat.find_min' exW htw
  have hhi : hi≤D := Nat.sub_le ..
  have H : lo≤hi := by dsimp only [hi]; have htD : tt≤D := ht; omega
  have F (t : ℕ) (hl : lo≤t) (hh : t≤hi) :
      0≤TX (c t)-ax ∧ 0≤TW (1-c t)-aw := by
    refine ⟨sub_nonneg.mpr ((Nat.find_spec exX).trans (continuedWeight_mono wp (continuedGrid_mono n hl))),?_⟩
    rw [E t (hh.trans hhi)]
    exact sub_nonneg.mpr ((Nat.find_spec exW).trans (continuedWeight_mono zp
      (continuedGrid_mono n (by dsimp [hi] at hh; omega))))
  let LX (t : ℕ) := continuedHeadLayer (n:=n) k (c t)
  let LW (t : ℕ) := continuedHeadLayer (n:=n) j (1-c t)
  let gx (t : ℕ) : ℤ := (LX t).card-U.card
  let gw (t : ℕ) : ℤ := (LW t).card-V.card
  let g (t : ℕ) := gx t-gw t
  have gm : Monotone g := by
    intro a b hab
    dsimp [g,gx,gw]
    have X := card_le_card (continuedHeadLayer_mono (n:=n) (k:=k) (continuedGrid_mono n hab))
    have W := card_le_card (continuedHeadLayer_mono (n:=n) (k:=j)
      (sub_le_sub_left (continuedGrid_mono n hab) 1))
    change (LX a).card≤(LX b).card at X
    change (LW b).card≤(LW a).card at W
    omega
  have gs (t : ℕ) (_ : lo≤t) (hh : t<hi) : g (t+1)≤g t+1 := by
    have H := continuedGrid_opposed_card_change hk hj (hh.trans_le hhi)
    change (↑(LX (t+1)).card : ℤ)-↑(LW (t+1)).card≤↑(LX t).card-↑(LW t).card+1 at H
    dsimp [g,gx,gw]
    omega
  have bounds (t : ℕ) (hh : t≤D) : 0≤c t ∧ c t≤1 := by
    exact ⟨by simpa only [continuedGrid_zero] using continuedGrid_mono n (Nat.zero_le t),
      by simpa only [D,continuedGrid_end] using continuedGrid_mono n hh⟩
  have xx (t : ℕ) : x (c t)≤(gw t : ℚ)+
      (continuedHeadGap (n:=n) j (1-c t)).card-(TX (c t)-ax) := by
    have E := hx (c t)
    dsimp [gw,LW,TX,ax,c]
    push_cast
    exact E
  have yy (t : ℕ) : y (c t)≤(gx t : ℚ)+
      (continuedHeadGap (n:=n) k (c t)).card-(TW (1-c t)-aw) := by
    have E := hy (c t)
    dsimp [gx,LX,TW,aw,c]
    push_cast
    exact E
  have zx (t : ℕ) : ((continuedHeadGap (n:=n) k (c t)).card : ℚ)≤1 := by
    exact_mod_cast continuedHeadGap_card_le_one hk (c t)
  have zw (t : ℕ) : ((continuedHeadGap (n:=n) j (1-c t)).card : ℚ)≤1 := by
    exact_mod_cast continuedHeadGap_card_le_one hj (1-c t)
  rcases discrete_balance_cases lo hi H g gm gs with eq | pos | neg
  · obtain ⟨t,hl,hh,eq⟩ := eq
    obtain ⟨X,W⟩ := F t hl hh
    have e : gx t=gw t := by dsimp [g] at eq; omega
    refine ⟨c t,(bounds t (hh.trans hhi)).1,(bounds t (hh.trans hhi)).2,?_⟩
    exact refinedNearError_equal (by positivity) (by positivity) (e ▸ xx t) (yy t)
      (continuedWeight_gap_bound hk hI hU hsU w w0 wm wp _ X)
      (by rw [e]; exact continuedWeight_gap_bound hj hJ hV hsV z z0 zm zp _ W) (zx t) (zw t)
  · obtain ⟨X,W⟩ := F lo le_rfl H
    have loPos : 0<lo := by
      by_contra! h
      have L : lo=0 := by omega
      have M : (LW lo).card≥V.card := by
        rw [L]
        change #(continuedHeadLayer (n:=n) j (1-continuedGrid n 0))≥V.card
        rw [continuedGrid_zero,sub_zero,continuedHeadLayer_one]
        exact card_le_card (fun A hA => mem_powersetCard.mpr ⟨subset_univ _,hV hA⟩)
      have N : (LX lo).card=0 := by
        rw [L]
        change #(continuedHeadLayer (n:=n) k (continuedGrid n 0))=0
        rw [continuedGrid_zero,continuedHeadLayer_zero,card_empty]
      dsimp [g,gx,gw] at pos
      omega
    have fail : TX (c (lo-1))<ax := lt_of_not_ge (Nat.find_min exX (by omega : lo-1<lo))
    have succ' : ax≤TX (c (lo-1+1)) := by
      rw [show lo-1+1=lo by omega]
      exact Nat.find_spec exX
    have K := continuedGrid_first_feasible hk hI hU hsU w w0 wm wp fail succ'
    rw [show lo-1+1=lo by omega] at K
    have e : gw lo<gx lo := by dsimp [g] at pos; omega
    have zc : (continuedHeadGap (n:=n) k (c lo)).card=0 := by rw [show continuedHeadGap (n:=n) k (c lo)=∅ from K.1,card_empty]
    have Y := yy lo
    rw [zc,Nat.cast_zero,add_zero] at Y
    refine ⟨c lo,(bounds lo (H.trans hhi)).1,(bounds lo (H.trans hhi)).2,?_⟩
    apply refinedNearError_left (by positivity) (by positivity) e X W (zw lo) (xx lo) Y
    · have R : gx lo≤(continuedBadCount (n:=n) k I (c lo) : ℤ)+1 := K.2
      exact_mod_cast R
    · exact continuedWeight_gap_bound hj hJ hV hsV z z0 zm zp _ W
  · obtain ⟨X,W⟩ := F hi H le_rfl
    have rrD : rr≤D := err.trans (Nat.sub_le ..)
    have rrPos : 0<rr := by
      by_contra! h
      have R : rr=0 := by omega
      have L : hi=D := by simp [hi,R]
      have M : (LX hi).card≥U.card := by
        rw [L]
        change #(continuedHeadLayer (n:=n) k (continuedGrid n (2^(n+1))))≥U.card
        rw [continuedGrid_end,continuedHeadLayer_one]
        exact card_le_card (fun A hA => mem_powersetCard.mpr ⟨subset_univ _,hU hA⟩)
      have N : (LW hi).card=0 := by
        rw [L]
        change #(continuedHeadLayer (n:=n) j (1-continuedGrid n (2^(n+1))))=0
        rw [continuedGrid_end,sub_self,continuedHeadLayer_zero,card_empty]
      dsimp [g,gx,gw] at neg
      omega
    have fail : TW (c (rr-1))<aw := lt_of_not_ge (Nat.find_min exW (by omega : rr-1<rr))
    have succ' : aw≤TW (c (rr-1+1)) := by
      rw [show rr-1+1=rr by omega]
      exact Nat.find_spec exW
    have K := continuedGrid_first_feasible hj hJ hV hsV z z0 zm zp fail succ'
    rw [show rr-1+1=rr by omega,← show D-hi=rr by dsimp [hi]; omega] at K
    dsimp only at K
    rw [← show 1-c hi=continuedGrid n (D-hi) from E hi hhi] at K
    have e : gx hi<gw hi := by dsimp [g] at neg; omega
    have zc : (continuedHeadGap (n:=n) j (1-c hi)).card=0 := by rw [show continuedHeadGap (n:=n) j (1-c hi)=∅ from K.1,card_empty]
    have Y := xx hi
    rw [zc,Nat.cast_zero,add_zero] at Y
    refine ⟨c hi,(bounds hi hhi).1,(bounds hi hhi).2,?_⟩
    apply refinedNearError_right (by positivity) (by positivity) e X W (zx hi) Y (yy hi)
    · have R : gw hi≤(continuedBadCount (n:=n) j J (1-c hi) : ℤ)+1 := K.2
      exact_mod_cast R
    · exact continuedWeight_gap_bound hk hI hU hsU w w0 wm wp _ X

theorem continuedBadCount_le_choose {n k I : ℕ} (hk : k≤n) (s : ℚ) :
    continuedBadCount (n:=n) k I s ≤ if I≤k then (n-I).choose (k-I) else 0 := by
  classical
  by_cases hI : I≤k
  · rw [if_pos hI]
    let B := lowerBlock n I
    let L := (continuedHeadLayer (n:=n) k s).filter (fun A => I≤terminalRun A)
    let G := B.powersetCard (k-I)
    have hBn : B.card=n-I := by
      have E := upperBlock_card (hI.trans hk)
      rw [show (lowerBlock n I)ᶜ=Bᶜ from rfl,card_compl,Fintype.card_fin] at E
      have C : B.card≤n := by simpa using card_le_univ B
      omega
    let f (A : Finset (Fin n)) := A \ Bᶜ
    have H (A : Finset (Fin n)) (h : A∈L) : Bᶜ⊆A :=
      (le_terminalRun_iff A (hI.trans hk)).mp (mem_filter.mp h).2
    have S : L.image f⊆G := by
      intro A hA
      obtain ⟨C,hC,rfl⟩ := mem_image.mp hA
      refine mem_powersetCard.mpr ⟨?_,?_⟩
      · intro x hx
        exact Finset.notMem_compl.mp (mem_sdiff.mp hx).2
      · have R := (mem_continuedHeadLayer.mp (mem_filter.mp hC).1).1
        dsimp only [f]
        rw [card_sdiff_of_subset (H C hC),R,
          show (Bᶜ).card=I from upperBlock_card (hI.trans hk)]
    have inj : Set.InjOn f ↑L := by
      intro A hA C hC e
      have X := sdiff_union_of_subset (H A hA)
      have Y := sdiff_union_of_subset (H C hC)
      exact X.symm.trans ((congrArg (fun W => W∪Bᶜ) e).trans Y)
    have E := card_le_card S
    rw [card_image_of_injOn inj] at E
    simpa [continuedBadCount,L,G,hBn] using E
  · rw [if_neg hI]
    apply Nat.le_of_eq
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro A hA
    obtain ⟨h,h'⟩ := mem_filter.mp hA
    exact hI (h'.trans ((terminalRun_le_card A).trans_eq (mem_continuedHeadLayer.mp h).1))

#print axioms continuedGrid_first_feasible
#print axioms refined_continued_balance
#print axioms continuedBadCount_le_choose

end HTTrees
