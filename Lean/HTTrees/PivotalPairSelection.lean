module

public import HTTrees.PivotalSections

@[expose] public section

namespace HTTrees

variable {ι : Type*} [LinearOrder ι]

/-- Retain the heavier class, breaking ties on the lower index.
At a deterministic endpoint retain the whole forced class. -/
def retainPivotalRank (mirror : ι → ι) (a p : ι → ℚ) (i : ι) : Prop :=
  if p i=1 then True else if p i=0 then False
  else if i<mirror i then a (mirror i)≤a i else a (mirror i)<a i

noncomputable def pivotalSelectedMass (mirror : ι → ι) (a p c : ι → ℚ) (i : ι) : ℚ := by
  classical
  exact if mirror i=i then c i else if retainPivotalRank mirror a p i then a i else 0

theorem retainPivotalRank_excludes_partner {σ : ι → ι} {a p : ι → ℚ} {i : ι}
    (hi : σ i≠i) (hm : σ (σ i)=i) (hp : p i+p (σ i)=1)
    (H : retainPivotalRank σ a p i) : ¬ retainPivotalRank σ a p (σ i) := by
  unfold retainPivotalRank at H ⊢
  by_cases h0 : p i=0
  · have H' : p i≠1 := by linarith
    simp [H',h0] at H
  by_cases h1 : p i=1
  · have H' : p (σ i)=0 := by linarith
    simp [H']
  have hp0 : p (σ i)≠0 := by intro h; exact h1 (by linarith)
  have hp1 : p (σ i)≠1 := by intro h; exact h0 (by linarith)
  simp only [ite_eq_right h0,ite_eq_right h1,ite_eq_right hp0,ite_eq_right hp1,hm] at *
  intro HH
  rcases lt_or_gt_of_ne hi with h | h
  · have hn := not_lt_of_ge h.le
    simp only [ite_eq_right hn,ite_eq_left h] at H HH
    exact (not_lt_of_ge HH) H
  · have hn := not_lt_of_ge h.le
    simp only [ite_eq_right hn,ite_eq_left h] at H HH
    exact (not_lt_of_ge H) HH

theorem pivotalSelectedMass_pair {σ : ι → ι} {a p c g : ι → ℚ} {i : ι}
    (hm : σ (σ i)=i) (hp : p i+p (σ i)=1)
    (h0 : 0≤p i) (h1 : p i≤1)
    (hg : g i≤p i*a i) (hg' : g (σ i)≤p (σ i)*a (σ i))
    (hcent : σ i=i → g i≤c i) :
    g i+g (σ i)≤pivotalSelectedMass σ a p c i+pivotalSelectedMass σ a p c (σ i) := by
  by_cases hz : σ i=i
  · rw [hz,pivotalSelectedMass,ite_eq_left hz]
    exact add_le_add (hcent hz) (hcent hz)
  have hz' : σ (σ i)≠σ i := hm.trans_ne (Ne.symm hz)
  simp only [pivotalSelectedMass,ite_eq_right hz,ite_eq_right hz']
  by_cases hzero : p i=0
  · have hone' : p (σ i)=1 := by linarith
    have HN : ¬retainPivotalRank σ a p i := by
      unfold retainPivotalRank
      simp [hzero]
    have HS : retainPivotalRank σ a p (σ i) := by simp [retainPivotalRank,hone']
    rw [ite_eq_right HN,ite_eq_left HS,zero_add]
    rw [hzero,zero_mul] at hg
    rw [hone',one_mul] at hg'
    linarith
  by_cases hone : p i=1
  · have hzero' : p (σ i)=0 := by linarith
    have HS : retainPivotalRank σ a p i := by simp [retainPivotalRank,hone]
    have HN : ¬retainPivotalRank σ a p (σ i) := by simp [retainPivotalRank,hzero']
    rw [ite_eq_left HS,ite_eq_right HN,add_zero]
    rw [hone,one_mul] at hg
    rw [hzero',zero_mul] at hg'
    linarith
  have hp0 : p (σ i)≠0 := by intro h; exact hone (by linarith)
  have hp1 : p (σ i)≠1 := by intro h; exact hzero (by linarith)
  have hp' : p (σ i)=1-p i := by linarith
  have H : g i+g (σ i)≤max (a i) (a (σ i)) := (add_le_add hg hg').trans
    (by rw [hp']; exact pivotal_disjoint_rank_mass h0 h1)
  apply H.trans_eq
  simp only [retainPivotalRank,ite_eq_right hzero,ite_eq_right hone,ite_eq_right hp0,ite_eq_right hp1,hm]
  rcases lt_or_gt_of_ne hz with h | h
  · by_cases ha : a i≤a (σ i)
    · rw [max_eq_right ha]
      simp [h,not_lt_of_ge h.le,ha,not_lt_of_ge ha]
    · have ha' : a (σ i)<a i := lt_of_not_ge ha
      rw [max_eq_left ha'.le]
      simp [h,not_lt_of_ge h.le,ha',ha'.le]
  · by_cases ha : a (σ i)≤a i
    · rw [max_eq_left ha]
      simp [h,not_lt_of_ge h.le,ha,not_lt_of_ge ha]
    · have ha' : a i<a (σ i) := lt_of_not_ge ha
      rw [max_eq_right ha'.le]
      simp [h,not_lt_of_ge h.le,ha',ha'.le]

theorem pivotalSelectedMass_sum {I : Finset ι} {σ : ι → ι} {a p c g : ι → ℚ}
    (hI : ∀ i∈I, σ i∈I) (hm : ∀ i∈I, σ (σ i)=i)
    (hp : ∀ i∈I,p i+p (σ i)=1) (h0 : ∀ i∈I,0≤p i) (h1 : ∀ i∈I,p i≤1)
    (hg : ∀ i∈I,g i≤p i*a i) (hcent : ∀ i∈I,σ i=i → g i≤c i) :
    (∑ i ∈ I,g i)≤∑ i ∈ I,pivotalSelectedMass σ a p c i := by
  have H (f : ι → ℚ) : (∑ i ∈ I,f (σ i))=∑ i ∈ I,f i := by
    apply Finset.sum_bij (fun i _ => σ i) hI
    · intro i hi j hj he
      rw [← hm i hi,← hm j hj,he]
    · intro i hi
      exact ⟨σ i,hI i hi,hm i hi⟩
    · intros
      rfl
  have HC : (∑ i ∈ I,(g i+g (σ i)))≤
      ∑ i ∈ I,(pivotalSelectedMass σ a p c i+pivotalSelectedMass σ a p c (σ i)) := by
    apply Finset.sum_le_sum
    intro i hi
    exact pivotalSelectedMass_pair (hm i hi) (hp i hi) (h0 i hi) (h1 i hi) (hg i hi)
      (hg _ (hI i hi)) (hcent i hi)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,H g,H (pivotalSelectedMass σ a p c)] at HC
  linarith

#print axioms pivotalSelectedMass_sum

end HTTrees
