module

public import HTTrees.TreeJ2BracketFunctional

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 PowerSeries
open scoped PowerSeries

variable {n : ℕ}

noncomputable def j2QuotaA (G : SimpleGraph (Fin n)) (v : Fin n) (k : ℕ) (s : ℚ) : ℚ :=
  atomicQuotaMass (forestH G (outsideClosed G Finset.univ v) (2*(k:ℤ)+3)) k (k+2) s

noncomputable def j2QuotaB (G : SimpleGraph (Fin n)) (v : Fin n) (k : ℕ) (s : ℚ) : ℚ :=
  atomicQuotaMass (forestH G (outsideClosed G Finset.univ v) (2*(k:ℤ)+3)) (k+1) (k+1) s

noncomputable def j2QuotaC (G : SimpleGraph (Fin n)) (v : Fin n) (k : ℕ)
    (l : List (Fin n)) (s : ℚ) : ℚ :=
  ((branchDeletingDomains G (Finset.univ.erase v) l).map (fun E =>
    atomicQuotaMass (forestH G E (2*(k:ℤ)+3)) k (k+2) s)).sum

noncomputable def j2QuotaD (G : SimpleGraph (Fin n)) (v : Fin n) (k : ℕ) (s : ℚ) : ℚ :=
  atomicQuotaMass (forestH G (Finset.univ.erase v) (2*(k:ℤ)+3)) (k+2) k s

noncomputable def j2QuotaS (G : SimpleGraph (Fin n)) (v : Fin n) (k : ℕ) (s : ℚ) : ℚ :=
  atomicQuotaMass (forestH G (Finset.univ.erase v) (2*(k:ℤ)+3)) (k+1) (k+1) s


theorem j2_quota_bracket_values (G : SimpleGraph (Fin n)) (v : Fin n) {k i : ℕ}
    (hk : 60≤k) (hi : i≤4096) (l : List (Fin n)) (hl : l.Nodup)
    (hD : ∀ u∈l,u∈(Finset.univ : Finset (Fin n)).erase v)
    (hJ : Finset.univ.erase v \ l.toFinset=outsideClosed G Finset.univ v)
    (hP : 0≤momentL G Finset.univ (k+2) X)
    (H : momentL G Finset.univ (k+2) 1≤5*momentL G Finset.univ (k+2) X) :
    let P := momentL G Finset.univ (k+2) X
    let s := (i:ℚ)/4096
    let b := j2BracketMass G Finset.univ v (k+2)
    j2QuotaA G v k s/P=b j2f₀ i ∧
    j2QuotaB G v k s/P=b j2f₁ i ∧
    j2QuotaC G v k l s/P=b j2f₂ i ∧
    j2QuotaD G v k s/P≤b j2f₃ i ∧
    j2QuotaS G v k s/P=b j2f₁ i+b j2f₂ i := by
  have K : 62≤k+2 := by omega
  have HD : (12:ℕ)≤12 := by decide
  have e14 : 2*(↑(k+2):ℤ)-1=2*(k:ℤ)+3 := by push_cast; ring
  have e12 : k+2-2=k := by omega
  have e13 : k+2-1=k+1 := by omega
  have A := j2_link_dyadic G Finset.univ v K HD (d:=12) (i:=i) hi
  have C := j2_branch_dyadic l hl hD hJ K HD (d:=12) (i:=i) hi
  have S := j2_delete_one_dyadic G Finset.univ v K HD (d:=12) (i:=i) hi
  have DD := j2BracketMass_f₃ (G:=G) (Finset.mem_univ v) K hi hP H
  dsimp only at A C S ⊢
  simp only [e14,e12,e13,show (2:ℚ)^12=4096 by decide] at A C S DD
  rw [j2BracketMass_f₀,j2BracketMass_f₁,j2BracketMass_f₂,← add_div]
  exact ⟨congrArg (· / momentL G Finset.univ (k+2) X) A.1,
    congrArg (· / momentL G Finset.univ (k+2) X) A.2,
    congrArg (· / momentL G Finset.univ (k+2) X) C, DD,
    congrArg (· / momentL G Finset.univ (k+2) X) (S.trans (add_comm _ _))⟩

theorem j2_quotas_mono {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic) (v : Fin n)
    {k : ℕ} (hm : IsAdmissible G Finset.univ (2*k+4:ℤ)) (l : List (Fin n))
    (hB : ∀ E ∈ branchDeletingDomains G (Finset.univ.erase v) l, IsAdmissible G E (2*k+3:ℤ)) :
    Monotone (j2QuotaA G v k) ∧ Monotone (j2QuotaB G v k) ∧ Monotone (j2QuotaC G v k l) ∧
      Monotone (j2QuotaD G v k) ∧ Monotone (j2QuotaS G v k) := by
  have J := coeffNN_forestH hG (hm.outsideClosed (Finset.mem_univ v))
  have H := coeffNN_forestH hG (hm.erase v)
  have e : (2*(k:ℤ)+4)-1=2*(k:ℤ)+3 := by ring
  rw [e] at J H
  refine ⟨atomicQuotaMass_mono J _ _,atomicQuotaMass_mono J _ _,?_,
    atomicQuotaMass_mono H _ _,atomicQuotaMass_mono H _ _⟩
  intro s t Hst
  unfold j2QuotaC
  generalize hs : branchDeletingDomains G (Finset.univ.erase v) l = L at hB ⊢
  clear hs
  induction L with
  | nil => simp
  | cons E L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (atomicQuotaMass_mono (coeffNN_forestH hG (hB E List.mem_cons_self)) _ _ Hst)
      (ih (fun u hu => hB u (List.mem_cons_of_mem _ hu)))

#print axioms j2_quota_bracket_values
#print axioms j2_quotas_mono

end HTTrees.Exterior
