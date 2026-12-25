module

public import HTTrees.PivotalPairSelection
public import HTTrees.PivotalRetention
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HTTrees

def pivotalRanks (r v : ℕ) : Finset ℕ :=
  (Finset.range (v+1)).filter (fun i => 1≤ i ∧ i ≤ r ∧ v+1≤r+i)

theorem mem_pivotalRanks {r v i : ℕ} :
    i∈pivotalRanks r v ↔ 1≤ i ∧ i ≤ v ∧ i ≤ r ∧ v+1≤r+i := by
  simp only [pivotalRanks,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  tauto

def pivotalMirror (v i : ℕ) : ℕ := v+1-i

def pivotalCap (r v i : ℕ) : ℚ := ((r : ℚ)-i)/(2*r-v-1)

theorem pivotalMirror_mem {r v i : ℕ} (hi : i∈pivotalRanks r v) :
    pivotalMirror v i ∈ pivotalRanks r v := by
  obtain ⟨h0,h1,h2,h3⟩ := mem_pivotalRanks.mp hi
  apply mem_pivotalRanks.mpr
  unfold pivotalMirror
  omega

theorem pivotalMirror_involution {r v i : ℕ} (hi : i∈pivotalRanks r v) :
    pivotalMirror v (pivotalMirror v i)=i := by
  have H := (mem_pivotalRanks.mp hi).2.1
  unfold pivotalMirror
  omega

theorem pivotalCap_bounds {r v i : ℕ} (hv : v+1<2*r) (hi : i∈pivotalRanks r v) :
    0≤pivotalCap r v i ∧ pivotalCap r v i ≤ 1 := by
  have Hpos : 0<(2 : ℚ)*r-v-1 := by
    have H : ((v : ℚ)+1)<2*r := by exact_mod_cast hv
    linarith
  obtain ⟨h0,h1,h2,h3⟩ := mem_pivotalRanks.mp hi
  have Ha : (i : ℚ)≤r := by exact_mod_cast h2
  have Hb : (v : ℚ)+1≤r+(i : ℚ) := by exact_mod_cast h3
  exact ⟨div_nonneg (sub_nonneg.mpr Ha) Hpos.le,
    (div_le_iff₀ Hpos).mpr (by linarith)⟩

theorem pivotalCap_sum {r v i : ℕ} (hv : v+1<2*r) (hi : i∈pivotalRanks r v) :
    pivotalCap r v i+pivotalCap r v (pivotalMirror v i)=1 := by
  have Hp : (0:ℚ)<2*r-v-1 := by
    have H : ((v : ℚ)+1)<2*r := by exact_mod_cast hv
    linarith
  unfold pivotalCap pivotalMirror
  rw [Nat.cast_sub (by have H := (mem_pivotalRanks.mp hi).2.1; omega),Nat.cast_add,Nat.cast_one]
  rw [← add_div,show (r : ℚ)-i+(r-(v+1-i))=2*r-v-1 by ring,div_self (ne_of_gt Hp)]

def pivotalRankClass (F : Finset (Finset ℕ)) (i : ℕ) : Finset (Finset ℕ) :=
  F.filter (fun S => S.card=i)

theorem pivotalRankClass_sum (F : Finset (Finset ℕ)) (I : Finset ℕ)
    (hI : ∀ S∈F,S.card∈I) (f : Finset ℕ→ℚ) :
    (∑ i ∈ I,∑ S ∈ pivotalRankClass F i,f S)=∑ S ∈ F,f S :=
  Finset.sum_fiberwise_of_maps_to hI f

/-- Choose pivotal rank classes (and a common missing point at the
central rank) to dominate the contribution from next successes.
The chosen endpoint class is kept whole. -/
theorem exists_pivotal_rank_selection {F : Finset (Finset ℕ)} {r v : ℕ}
    (hv0 : 4≤v) (hv : v+1<2*r)
    (hbox : ∀ S∈F,S⊆Finset.range v) (hr : ∀ S∈F,S.card∈pivotalRanks r v)
    (f g : Finset ℕ → ℚ) (hf : ∀ S∈F,0≤f S)
    (hg : ∀ S∈F,g S≤pivotalCap r v S.card*f S)
    (hc : ∀ S∈F,2*S.card=v+1 → g S≤(2/5 : ℚ)*f S) :
    ∃ Q : Finset (Finset ℕ), Q⊆F ∧
      (∀ D∈Q,∀ E∈Q,D.card≠E.card → D.card+E.card≠v+1) ∧
      (∃ x<v,∀ D∈Q,2*D.card=v+1 → x∉D) ∧
      (∀ D∈F, v+1=r+D.card → D∈Q) ∧
      (∑ S ∈ F,g S)≤∑ S ∈ Q,f S := by
  classical
  let I := pivotalRanks r v
  let σ := pivotalMirror v
  let p := pivotalCap r v
  let M := F.filter (fun S => 2*S.card=v+1)
  let a (i : ℕ) := ∑ S ∈ pivotalRankClass F i,f S
  let G (i : ℕ) := ∑ S ∈ pivotalRankClass F i,g S
  have hmid : ∃ x ∈ Finset.range v, (2/5 : ℚ)*(∑ S ∈ M,f S) ≤
      ∑ S ∈ M.filter (fun S => x∉S),f S := by
    by_cases h : M.Nonempty
    · obtain ⟨D,hD⟩ := h
      have hd := (Finset.mem_filter.mp hD).2
      have Hbox (S : Finset ℕ) (hS : S∈M) : ((Finset.range v)\S).card=D.card-1 := by
        obtain ⟨hSF,hSc⟩ := Finset.mem_filter.mp hS
        rw [Finset.card_sdiff_of_subset (hbox _ hSF),Finset.card_range]
        omega
      exact pivotal_middle_keep_fraction _ M (D.card-1) (by omega)
        (by rw [Finset.card_range]; omega) f (fun S hS => hf _ (Finset.mem_filter.mp hS).1) Hbox
    · have hM := Finset.not_nonempty_iff_eq_empty.mp h
      exact ⟨0,Finset.mem_range.mpr (by omega),by simp [hM]⟩
  obtain ⟨x,hx,Hmid⟩ := hmid
  let Q := F.filter (fun S => if σ S.card=S.card then x∉S else retainPivotalRank σ a p S.card)
  let c (i : ℕ) := ∑ S ∈ (pivotalRankClass F i).filter (fun S => x∉S),f S
  have hQ : Q⊆F := Finset.filter_subset _ _
  have Heq (i : ℕ) (hi : i∈I) : σ i=i ↔ 2*i=v+1 := by
    have H := (mem_pivotalRanks.mp hi).2.1
    unfold σ pivotalMirror
    omega
  have hRankSum (i : ℕ) (hi : i∈I) :
      ∑ S ∈ pivotalRankClass Q i,f S = pivotalSelectedMass σ a p c i := by
    unfold pivotalSelectedMass
    by_cases hz : σ i=i
    · rw [ite_eq_left hz]
      congr 1
      ext S
      simp only [pivotalRankClass,Q,Finset.mem_filter]
      constructor
      · rintro ⟨⟨hS,H⟩,hK⟩
        rw [hK,ite_eq_left hz] at H
        exact ⟨⟨hS,hK⟩,H⟩
      · rintro ⟨⟨hS,hK⟩,H⟩
        exact ⟨⟨hS,by rwa [hK,ite_eq_left hz]⟩,hK⟩
    · rw [ite_eq_right hz]
      by_cases hh : retainPivotalRank σ a p i
      · rw [ite_eq_left hh]
        change (∑ S ∈ pivotalRankClass Q i,f S) = ∑ S ∈ pivotalRankClass F i,f S
        congr 1
        ext S
        simp only [pivotalRankClass,Q,Finset.mem_filter]
        constructor
        · rintro ⟨⟨hS,_⟩,hK⟩
          exact ⟨hS,hK⟩
        · rintro ⟨hS,hK⟩
          exact ⟨⟨hS,by rwa [hK,ite_eq_right hz]⟩,hK⟩
      · rw [ite_eq_right hh]
        apply Finset.sum_eq_zero
        intro S hS
        obtain ⟨hS,hK⟩ := Finset.mem_filter.mp hS
        have H := (Finset.mem_filter.mp hS).2
        rw [hK,ite_eq_right hz] at H
        exact (hh H).elim
  have Hbound (i : ℕ) (hi : i∈I) : G i ≤ p i*a i := by
    unfold G a
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun S hS => by
      obtain ⟨hF,hK⟩ := Finset.mem_filter.mp hS
      simpa only [hK] using hg S hF)
  have Hcent (i : ℕ) (hi : i∈I) (hz : σ i=i) : G i ≤ c i := by
    have HM : M=pivotalRankClass F i := by
      ext S
      simp only [M,pivotalRankClass,Finset.mem_filter,and_congr_right_iff]
      intro hS
      have HH := (Heq i hi).mp hz
      omega
    have HE : G i ≤ (2/5 : ℚ)*a i := by
      unfold G a
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun S hS => hc _ (Finset.mem_filter.mp hS).1
        (by rw [(Finset.mem_filter.mp hS).2]; exact (Heq i hi).mp hz))
    rw [HM] at Hmid
    exact HE.trans Hmid
  have Hmass := pivotalSelectedMass_sum (I:=I) (σ:=σ) (a:=a) (p:=p) (c:=c) (g:=G)
    (fun _ hi => pivotalMirror_mem hi) (fun _ hi => pivotalMirror_involution hi)
    (fun _ hi => pivotalCap_sum hv hi) (fun _ hi => (pivotalCap_bounds hv hi).1)
    (fun _ hi => (pivotalCap_bounds hv hi).2) Hbound Hcent
  refine ⟨Q,hQ,?_,⟨x,Finset.mem_range.mp hx,?_⟩,?_,?_⟩
  · intro D hD E hE hne Hsum
    obtain ⟨hDF,hDq⟩ := Finset.mem_filter.mp hD
    obtain ⟨hEF,hEq⟩ := Finset.mem_filter.mp hE
    have hm : σ D.card=E.card := by dsimp [σ,pivotalMirror]; omega
    have hz : σ D.card≠D.card := hm.trans_ne (Ne.symm hne)
    have hz' : σ E.card≠E.card := by dsimp [σ,pivotalMirror]; omega
    rw [ite_eq_right hz] at hDq
    rw [ite_eq_right hz',← hm] at hEq
    exact retainPivotalRank_excludes_partner hz (pivotalMirror_involution (hr _ hDF))
      (pivotalCap_sum hv (hr _ hDF)) hDq hEq
  · intro D hD H
    obtain ⟨hDF,hDq⟩ := Finset.mem_filter.mp hD
    rwa [ite_eq_left ((Heq D.card (hr _ hDF)).mpr H)] at hDq
  · intro D hDF hDr
    apply Finset.mem_filter.mpr
    refine ⟨hDF,?_⟩
    have hne : σ D.card≠D.card := by
      intro H
      have HE := (Heq D.card (hr _ hDF)).mp H
      omega
    rw [ite_eq_right hne,retainPivotalRank]
    have Hp : p D.card=1 := by
      dsimp [p,pivotalCap]
      have HH : ((v : ℚ)+1)=(r : ℚ)+D.card := by exact_mod_cast hDr
      have Hd : (2*(r : ℚ)-v-1)≠0 := by
        have HG : ((v : ℚ)+1)<2*r := by exact_mod_cast hv
        linarith
      exact (div_eq_iff Hd).mpr (by linarith)
    simp [Hp]
  · have Hq := Finset.sum_congr (s₁:=I) rfl hRankSum
    rw [← Hq,pivotalRankClass_sum _ _ (fun S hS => hr S (hQ hS)),
      show (∑ i ∈ I,G i)=∑ S ∈ F,g S from pivotalRankClass_sum _ _ hr g] at Hmass
    exact Hmass

#print axioms exists_pivotal_rank_selection

end HTTrees
