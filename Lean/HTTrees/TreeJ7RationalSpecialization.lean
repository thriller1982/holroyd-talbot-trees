module

public import HTTrees.TreeJ7RankPencilField
public import HTTrees.ExteriorScalarSup

@[expose] public section

namespace HTTrees.Exterior

variable {V K : Type*} [Fintype V] [LinearOrder V] [Field K] [Algebra ℚ K]

/-- Every contraction rank over a rational field extension is attained
or exceeded at a rational covector. Specialize one coordinate at a
time, using the finite exceptional set of a determinant pencil. -/
theorem contraction_rank_rational_specialization (U : Submodule K (E K V)) (b : V→K) :
    ∃ a : V→ℚ, Module.finrank K (U.map (contraction b))≤
      Module.finrank K (U.map (contraction (fun v=>algebraMap ℚ K (a v)))) := by
  classical
  letI : Module.Finite K (E K V) := Module.Finite.of_basis faceBasis
  let rk (c : V→K) := Module.finrank K (U.map (contraction c))
  have next (c : V→K) (v : V) :
      ∃ s : ℚ, rk c≤rk (Function.update c v (algebraMap ℚ K s)) := by
    let F := (contraction c).domRestrict U
    let G := (coordinate K v).domRestrict U
    obtain ⟨B,hB⟩ := rank_pencil_field_finite_exceptions F G
    let E : ℚ→K := fun s=>algebraMap ℚ K s-c v
    have eI : Function.Injective E := fun u w e =>
      FaithfulSMul.algebraMap_injective ℚ K (sub_left_injective e)
    have hBf : (E ⁻¹' (↑B : Set K)).Finite := B.finite_toSet.preimage eI.injOn
    obtain ⟨s,hs⟩ := Set.Infinite.exists_notMem_finite (Set.infinite_univ : (Set.univ : Set ℚ).Infinite) hBf
    have H := hB (E s) hs.2
    have up : Function.update c v (algebraMap ℚ K s) =
        c+E s • (fun x=>if x=v then (1:K) else 0) := by
      funext x
      by_cases h : x=v
      · subst x; simp [E,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      · simp [Function.update_of_ne h,h,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have eq : F+E s • G=(contraction (Function.update c v (algebraMap ℚ K s))).domRestrict U := by
      rw [up]
      change _=(contractionLinear (K:=K) (V:=V) (c+E s • (fun x=>if x=v then 1 else 0))).domRestrict U
      rw [map_add,map_smul]
      rfl
    rw [eq] at H
    change Module.finrank K (LinearMap.range ((contraction c).domRestrict U))≤
      Module.finrank K (LinearMap.range ((contraction (Function.update c v (algebraMap ℚ K s))).domRestrict U)) at H
    rw [LinearMap.range_domRestrict U (contraction c),
      LinearMap.range_domRestrict U (contraction (Function.update c v (algebraMap ℚ K s)))] at H
    exact ⟨s,H⟩
  have I (S : Finset V) :
      ∃ c : V→K, rk b≤rk c ∧ ∀ v∈S, ∃ t : ℚ, c v=algebraMap ℚ K t := by
    induction S using Finset.induction_on with
    | empty => exact ⟨b,le_rfl,by simp⟩
    | insert v S hv ih =>
      obtain ⟨c,hc,hS⟩ := ih
      obtain ⟨s,hs⟩ := next c v
      refine ⟨Function.update c v (algebraMap ℚ K s),hc.trans hs,?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact ⟨s,Function.update_self _ _ _⟩
      · obtain ⟨t,ht⟩ := hS w hw
        exact ⟨t,(Function.update_of_ne (show w≠v from fun h=>hv (h ▸ hw)) ..).trans ht⟩
  obtain ⟨c,hc,h⟩ := I Finset.univ
  choose a ha using fun v=>h v (Finset.mem_univ v)
  have E : c=(fun v=>algebraMap ℚ K (a v)) := funext ha
  exact ⟨a,E ▸ hc⟩

/-- The extension ranks are therefore bounded by any uniform bound on
the rational contractions, without an extra genericity hypothesis. -/
theorem contraction_rank_scalar_le_of_all_rational (U : Submodule ℚ (E ℚ V))
    (b : V→K) {m : ℕ} (h : ∀ a : V→ℚ, Module.finrank ℚ (U.map (contraction a))≤m) :
    Module.finrank K ((scalarGroundSpan (Q:=K) U).map (contraction b))≤m := by
  obtain ⟨a,ha⟩ := contraction_rank_rational_specialization (scalarGroundSpan (Q:=K) U) b
  rw [scalarGroundSpan_map _ _ (fun x=>(exteriorScalarEmbed_contraction a x).symm),
    finrank_scalarGroundSpan] at ha
  exact ha.trans (h a)

#print axioms contraction_rank_scalar_le_of_all_rational

end HTTrees.Exterior
