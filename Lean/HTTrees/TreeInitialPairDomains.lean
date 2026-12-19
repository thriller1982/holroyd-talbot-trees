module

public import HTTrees.ForestDoubleSupport
public import HTTrees.ExteriorPairCover

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic

variable {V R : Type*} [LinearOrder V] [CommRing R]

/-- The two adjacent leaf supports give exactly the three residual polynomial
terms used to control the initial pair traces. -/
theorem initial_pair_polynomials {G : SimpleGraph V} {D : Finset V} {p q x y : V}
    (h : SupportEdge G D p q x y) (hp : p∈D) (hq : q∈D)
    (hx : G.Adj x p) (hy : G.Adj y q) (z : R) :
    let E := (D.erase x).erase y
    let A := outsideClosed G E p
    let B := outsideClosed G E q
    let U := (E.erase p).erase q
    independenceSeries G D z=(1+z)^2*independenceSeries G U z+
       z*(1+z)*(independenceSeries G A z+independenceSeries G B z) ∧
    independenceSeries G E z=independenceSeries G U z+
       z*(independenceSeries G A z+independenceSeries G B z) := by
  let E := (D.erase x).erase y
  let A := outsideClosed G E p
  let B := outsideClosed G E q
  let U := (E.erase p).erase q
  have xD := Finset.mem_of_mem_erase h.isolated₁.1
  have yD := Finset.mem_of_mem_erase h.isolated₂.1
  have xy : x≠y := by
    intro e
    exact h.isolated₂.2 p (Finset.mem_erase.mpr ⟨h.adj.ne,hp⟩) (e ▸ hx)
  have pE : p∈E := by simp [E,hx.ne.symm,h.y_ne_p.symm,hp]
  have qE : q∈E := by simp [E,hy.ne.symm,h.x_ne_q.symm,hq]
  have ux (w : V) (hw : w∈D) (ha : G.Adj x w) : w=p := by
    by_contra hn
    exact h.isolated₁.2 w (Finset.mem_erase.mpr ⟨hn,hw⟩) ha
  have uy (w : V) (hw : w∈D) (ha : G.Adj y w) : w=q := by
    by_contra hn
    exact h.isolated₂.2 w (Finset.mem_erase.mpr ⟨hn,hw⟩) ha
  have X₁ := independenceSeries_leaf_neighbor G D xD hp hx ux z
  have yF : y∈(D.erase p).erase x := by simp [xy.symm,h.y_ne_p,yD]
  have qF : q∈(D.erase p).erase x := by simp [hq,h.adj.ne.symm,h.x_ne_q.symm]
  have X₂ := independenceSeries_leaf_neighbor G ((D.erase p).erase x) yF qF hy
    (fun w hw => uy w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))) z
  have E₀ : ((((D.erase p).erase x).erase q).erase y)=U := by
    ext w
    simp only [U,E,Finset.mem_erase]
    tauto
  have E₁ : outsideClosed G ((D.erase p).erase x) q=B := by
    dsimp only [B,E]
    rw [outsideClosed_erase_of_adj G _ hy.symm,Finset.erase_right_comm (s:=D) (a:=p) (b:=x),
      outsideClosed_erase_of_adj G _ h.adj.symm]
  have yA : y∈outsideClosed G D p :=
    mem_outsideClosed.mpr ⟨yD,h.y_ne_p,fun bad => h.adj.ne (uy p hp bad.symm)⟩
  have X₃ := independenceSeries_isolated G (outsideClosed G D p) yA
    (fun w hw ha => (mem_outsideClosed.mp hw).2.2 (uy w (mem_outsideClosed.mp hw).1 ha ▸ h.adj)) z
  have E₂ : (outsideClosed G D p).erase y=A := by
    dsimp only [A,E]
    rw [outsideClosed_erase_commute,outsideClosed_erase_of_adj G D hx.symm]
  have X₄ := independenceSeries_delete G E pE z
  have X₅ := independenceSeries_delete G (E.erase p) (Finset.mem_erase.mpr ⟨h.adj.ne.symm,qE⟩) z
  rw [outsideClosed_erase_of_adj G E h.adj.symm] at X₅
  change independenceSeries G D z=(1+z)^2*independenceSeries G U z+z*(1+z)*(independenceSeries G A z+independenceSeries G B z) ∧
    independenceSeries G E z=independenceSeries G U z+z*(independenceSeries G A z+independenceSeries G B z)
  constructor
  · rw [X₁,X₂,E₀,E₁,X₃,E₂]
    ring
  · change independenceSeries G E z=independenceSeries G ((E.erase p).erase q) z+z*(independenceSeries G (outsideClosed G E p) z+independenceSeries G (outsideClosed G E q) z)
    rw [X₄,X₅]
    ring

#print axioms initial_pair_polynomials

theorem minRankOn_insert_isolated {G : SimpleGraph V} {D : Finset V} {x : V} {m : ℕ}
    (hm : MinRankOn G D m) (hx : x∉D) (hi : ∀ w∈D, ¬G.Adj x w) :
    MinRankOn G (insert x D) (m+1) := by
  intro S hS
  have xS : x∈S := by
    by_contra hn
    obtain ⟨y,hy,ha⟩ := hS.2.2 x (Finset.mem_insert_self _ _) hn
    rcases Finset.mem_insert.mp (hS.1 hy) with rfl|hyD
    · exact ha.ne rfl
    · exact hi y hyD ha
  have hSE : MaximalIn G D (S.erase x) := by
    refine ⟨?_,hS.2.1.mono (Finset.erase_subset _ _),?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp (hS.1 (Finset.mem_of_mem_erase hw)) with he|hD
      · exact (Finset.ne_of_mem_erase hw he).elim
      · exact hD
    · intro w hw hwn
      have hws : w∉S := fun p => hwn (Finset.mem_erase.mpr ⟨fun e => hx (e ▸ hw),p⟩)
      obtain ⟨u,hu,ha⟩ := hS.2.2 w (Finset.mem_insert_of_mem hw) hws
      exact ⟨u,Finset.mem_erase.mpr ⟨fun he => hi w hw (he ▸ ha.symm),hu⟩,ha⟩
  have N := hm _ hSE
  rw [Finset.card_erase_of_mem xS] at N
  have P := Finset.card_pos.mpr ⟨x,xS⟩
  omega

theorem initial_pair_domains {G : SimpleGraph V} {D : Finset V} {p q x y : V}
    (h : SupportEdge G D p q x y) (hp : p∈D) (hq : q∈D) (hx : G.Adj x p) (hy : G.Adj y q)
    {m : ℕ} (hm : MinRankOn G D m) (hm2 : 2≤m) :
    let E := (D.erase x).erase y
    let A := outsideClosed G E p
    let B := outsideClosed G E q
    let U := (E.erase p).erase q
    MinRankOn G E (m-2) ∧ MinRankOn G A (m-2) ∧ MinRankOn G B (m-2) ∧
      MinRankOn G U (m-2) ∧ MinRankOn G (insert x U) (m-1) := by
  let E := (D.erase x).erase y
  let A := outsideClosed G E p
  let B := outsideClosed G E q
  let U := (E.erase p).erase q
  have xD := Finset.mem_of_mem_erase h.isolated₁.1
  have yD := Finset.mem_of_mem_erase h.isolated₂.1
  have ux (w : V) (hw : w∈D) (ha : G.Adj x w) : w=p := by
    by_contra hn
    exact h.isolated₁.2 w (Finset.mem_erase.mpr ⟨hn,hw⟩) ha
  have uy (w : V) (hw : w∈D) (ha : G.Adj y w) : w=q := by
    by_contra hn
    exact h.isolated₂.2 w (Finset.mem_erase.mpr ⟨hn,hw⟩) ha
  have xy : x≠y := by
    intro e
    exact h.adj.ne (uy p hp (e ▸ hx))
  have hF := hm.erase_leaf_and_neighbor xD hx ux
  have hU := hF.erase_leaf_and_neighbor (Finset.mem_erase.mpr ⟨xy.symm,Finset.mem_erase.mpr ⟨h.y_ne_p,yD⟩⟩) hy
    (fun w hw => uy w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)))
  have EU : ((((D.erase p).erase x).erase q).erase y)=U := by
    ext w
    simp only [U,E,Finset.mem_erase]
    tauto
  rw [EU,show m-1-1=m-2 by omega] at hU
  have EA : A=(outsideClosed G D p).erase y := by
    dsimp only [A,E]
    rw [outsideClosed_erase_commute,outsideClosed_erase_of_adj G D hx.symm]
  have EB : B=(outsideClosed G D q).erase x := by
    dsimp only [B,E]
    rw [Finset.erase_right_comm,outsideClosed_erase_commute,outsideClosed_erase_of_adj G D hy.symm]
  have Hi : MinRankOn G (insert x U) (m-2+1) := by
    apply minRankOn_insert_isolated hU (by simp [U,E])
    intro w hw ha
    have H := Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)
    exact H.1 (ux w ((Finset.mem_of_mem_erase (Finset.mem_of_mem_erase H.2))) ha)
  rw [show m-2+1=m-1 by omega] at Hi
  change MinRankOn G E _ ∧ MinRankOn G A _ ∧ MinRankOn G B _ ∧ MinRankOn G U _ ∧ _
  refine ⟨?_,?_,?_,hU,Hi⟩
  · simpa only [E,show m-1-1=m-2 by omega] using (hm.erase x).erase y
  · rw [EA,← show m-1-1=m-2 by omega]
    exact (hm.outsideClosed hp).erase y
  · rw [EB,← show m-1-1=m-2 by omega]
    exact (hm.outsideClosed hq).erase x

#print axioms initial_pair_domains

open PowerSeries
open scoped PowerSeries

theorem initial_pair_forestH {G : SimpleGraph V} {D : Finset V} {p q x y : V}
    (h : SupportEdge G D p q x y) (hp : p∈D) (hq : q∈D)
    (hx : G.Adj x p) (hy : G.Adj y q) (m : ℤ) :
    let E := (D.erase x).erase y
    let A := outsideClosed G E p
    let B := outsideClosed G E q
    let U := (E.erase p).erase q
    forestH G D m=forestH G U (m-2)+X*(forestH G A (m-2)+forestH G B (m-2)) ∧
    forestH G E (m-1)=(1-X)*forestH G U (m-2)+X*(forestH G A (m-2)+forestH G B (m-2)) ∧
    forestH G (insert x U) (m-1)=forestH G U (m-2) := by
  let E := (D.erase x).erase y
  let U := (E.erase p).erase q
  obtain ⟨eqD,eqE⟩ := initial_pair_polynomials h hp hq hx hy (ratio:ℚ⟦X⟧)
  have e₁ : scaleAt m*(1+ratio)^2=scaleAt (m-2) := by
    rw [pow_two,← mul_assoc,scaleAt_mul_one_add_ratio,scaleAt_mul_one_add_ratio]
    congr 1
    omega
  have e₂ : scaleAt m*(ratio*(1+ratio))=X*scaleAt (m-2) := by
    rw [mul_comm ratio,← mul_assoc,scaleAt_mul_one_add_ratio,scaleAt_mul_ratio]
    congr 2
    omega
  have e₃ : scaleAt (m-1)*ratio=X*scaleAt (m-2) := by
    rw [scaleAt_mul_ratio]
    congr 2
    omega
  have e₄ : scaleAt (m-1)=(1-X)*scaleAt (m-2) := by
    rw [← show m-2+1=m-1 by omega,scaleAt_add_one,mul_comm]
  have xU : x∉U := by simp [U,E]
  have xI : ∀ w∈insert x U, ¬G.Adj x w := by
    intro w hw ha
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact ha.ne rfl
    · exact h.isolated₁.2 w
        (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw),
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)))⟩) ha
  have eqU := independenceSeries_isolated G (insert x U) (Finset.mem_insert_self _ _) xI (ratio:ℚ⟦X⟧)
  rw [Finset.erase_insert xU] at eqU
  dsimp only
  constructor
  · simp only [forestH]
    rw [eqD,mul_add,← mul_assoc,e₁,← mul_assoc,e₂,mul_add,mul_assoc,mul_assoc]
    ring
  constructor
  · simp only [forestH]
    rw [eqE,mul_add,← mul_assoc,e₃,e₄,mul_add,mul_assoc,mul_assoc]
    ring
  · simp only [forestH]
    rw [eqU,← mul_assoc,scaleAt_mul_one_add_ratio,show m-1-1=m-2 by omega]

#print axioms initial_pair_forestH

theorem initial_pair_domain_card {G : SimpleGraph V} {D : Finset V} {p q x y : V}
    (h : SupportEdge G D p q x y) (hp : p∈D) (hq : q∈D)
    (hx : G.Adj x p) (hy : G.Adj y q) :
    let E := (D.erase x).erase y
    let U := (E.erase p).erase q
    E.card=D.card-2 ∧ U.card=D.card-4 ∧ (insert x U).card=D.card-3 := by
  let E := (D.erase x).erase y
  let U := (E.erase p).erase q
  have xD := Finset.mem_of_mem_erase h.isolated₁.1
  have yD := Finset.mem_of_mem_erase h.isolated₂.1
  have xy : x≠y := by
    intro e
    exact h.isolated₂.2 p (Finset.mem_erase.mpr ⟨h.adj.ne,hp⟩) (e ▸ hx)
  have pE : p∈E := by simp [E,hx.ne.symm,h.y_ne_p.symm,hp]
  have qE : q∈E := by simp [E,hy.ne.symm,h.x_ne_q.symm,hq]
  have EC : E.card=D.card-2 := by
    dsimp only [E]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨xy.symm,yD⟩),Finset.card_erase_of_mem xD]
    omega
  have UC : U.card=D.card-4 := by
    dsimp only [U]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.adj.ne.symm,qE⟩),Finset.card_erase_of_mem pE,EC]
    omega
  have xU : x∉U := by simp [U,E]
  change E.card=D.card-2 ∧ U.card=D.card-4 ∧ (insert x U).card=D.card-3
  have D4 : 4≤D.card := by
    have H := Finset.card_pos.mpr ⟨q,Finset.mem_erase.mpr ⟨h.adj.ne.symm,qE⟩⟩
    rw [Finset.card_erase_of_mem pE,EC] at H
    omega
  refine ⟨EC,UC,?_⟩
  rw [Finset.card_insert_of_notMem xU,UC]
  omega

#print axioms initial_pair_domain_card

end HTTrees.Exterior
