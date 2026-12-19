module

public import HTTrees.TreeInitialPairGraphEnvelope

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Raw graph-side P4/P5 rows at the chosen dyadic cut. -/
theorem initial_pair_cut_rows {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {D : Finset (Fin n)} {x y p q : Fin n} (xy : x≠y)
    (edge : SupportEdge G D p q x y) (hp : p∈D) (hq : q∈D)
    (hl : ∀ w∈D, G.Adj x w → w=p) (hx : G.Adj x p) (hy : G.Adj y q)
    (hr : 62≤r) (hm : MinRankOn G D (2*r)) (hn : 4*r≤D.card)
    {F : Finset (Finset (Fin n))} (hF : F⊆degreeFaces G D r) (hI : Intersecting F) :
    let E := (D.erase x).erase y
    let U := (E.erase p).erase q
    let P := momentL G D r X
    let a := momentL G D r (X^2)
    let a₃ := momentL G D r (X^3)
    let j := momentL G U (r-2) 1
    let l := momentL G U (r-2) X
    let l₂ := momentL G U (r-2) (X^2)
    let w := ((initialPairLifted F x y p q).card:ℚ)
    let h := ((initialPairBoth F x y).card:ℚ)
    let m := ((initialPairNone F x y).card:ℚ)
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ 256 ∧
      let u := pairGridU false i
      let v := pairGridV false i
      w≤j+(j-l)*u+pairEps*P ∧ h≤l+(l-l₂)*u ∧
        (2 < i → m≤P-a-j+l-(P-2*a-j+2*l+a₃-l₂)*v+pairEps*P)) ∨
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ 256 ∧
      let u := pairGridU true i
      let v := pairGridV true i
      h≤2*l-l₂+(j-2*l+l₂)*u ∧ m≤(a-a₃-l+l₂)*(1-v)+pairEps*P) := by
  let E := (D.erase x).erase y
  let U := (E.erase p).erase q
  let H := insert x U
  let P := momentL G D r X
  let a := momentL G D r (X^2)
  let a₃ := momentL G D r (X^3)
  let j := momentL G U (r-2) 1
  let l := momentL G U (r-2) X
  let l₂ := momentL G U (r-2) (X^2)
  obtain ⟨de,_,_,du,dh⟩ := initial_pair_domains edge hp hq hx hy hm (by omega)
  obtain ⟨ec,uc,hc⟩ := initial_pair_domain_card edge hp hq hx hy
  have Ecard : 4*r-2≤E.card := by change E.card=D.card-2 at ec; omega
  have Ucard : 4*(r-2)≤U.card := by change U.card=D.card-4 at uc; omega
  have Hcard : 4*(r-1)≤H.card := by change H.card=D.card-3 at hc; omega
  have Ead : IsAdmissible G E (2*r-2:ℤ) := by
    change MinRankOn G E (2*r-2:ℤ).toNat
    simpa only [show (2*r-2:ℤ).toNat=2*r-2 by omega] using de
  have Uad : IsAdmissible G U (2*(r-2:ℕ):ℤ) := by
    change MinRankOn G U (2*(r-2:ℕ):ℤ).toNat
    rw [show (2*(r-2:ℕ):ℤ).toNat=2*(r-2) by omega]
    exact fun S hs => (show 2*(r-2)≤2*r-2 by omega).trans (du S hs)
  have Had : IsAdmissible G H (2*(r-1:ℕ):ℤ) := by
    change MinRankOn G H (2*(r-1:ℕ):ℤ).toNat
    rw [show (2*(r-1:ℕ):ℤ).toNat=2*(r-1) by omega]
    exact fun S hs => (show 2*(r-1)≤2*r-1 by omega).trans (dh S hs)
  have NF (S : Finset (Fin n)) (k : ℕ) {M : ℕ} (h : k≤M) (f : ℚ⟦X⟧) :=
    initial_pair_moment_at (G:=G) S h f
  have Isol (f : ℚ⟦X⟧) : momentL G H (r-1) (X*f)=momentL G U (r-2) f := by
    rw [NF H (r-1) (M:=2*r-1) (by omega),NF U (r-2) (M:=2*r-2) (by omega),
      show ((2*r-1:ℕ):ℤ)=2*r-1 by omega,show ((2*r-2:ℕ):ℤ)=2*r-2 by omega]
    exact initial_pair_isolate_moment edge hp hq hx hy (by omega) f
  have J := Isol (1:ℚ⟦X⟧)
  rw [mul_one] at J
  have L := Isol (X:ℚ⟦X⟧)
  rw [← pow_two X] at L
  have ⟨Ie,Ie2⟩ := initial_pair_deleted_moments edge hp hq hx hy (r:=r) (by omega)
  change momentL G E r X=P-a-j+l at Ie
  change momentL G E r (X^2)=a-a₃-l+l₂ at Ie2
  obtain ⟨i,i0,i1,⟨wi,hi⟩,mi⟩ := initial_pair_graph_selected_cut hG xy edge hp hq hl hx hy hr hm hn hF hI
  let w := ((initialPairLifted F x y p q).card:ℚ)
  let h := ((initialPairBoth F x y).card:ℚ)
  let m := ((initialPairNone F x y).card:ℚ)
  change w≤momentL G H (r-1) (initialGridPoly 10 i)+pairEps*P at wi
  change h≤momentL G U (r-2) (initialGridPoly 10 i) at hi
  change 513 < i → m≤momentL G E r (initialGridPoly 10 (1024-(i-1)))+pairEps*P at mi
  change (∃ i : ℕ, 1 ≤ i ∧ i ≤ 256 ∧
      w≤j+(j-l)*pairGridU false i+pairEps*P ∧ h≤l+(l-l₂)*pairGridU false i ∧
        (2 < i → m≤P-a-j+l-(P-2*a-j+2*l+a₃-l₂)*pairGridV false i+pairEps*P)) ∨
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ 256 ∧
      h≤2*l-l₂+(j-2*l+l₂)*pairGridU true i ∧ m≤(a-a₃-l+l₂)*(1-pairGridV true i)+pairEps*P)
  by_cases ib : i≤768
  · let t := i-512
    have te : 512+t=i := by dsimp [t]; omega
    have t0 : 1≤t := by dsimp [t]; omega
    have t1 : t≤256 := by dsimp [t]; omega
    have wu := (initial_pair_graph_lower_envelope hG (by omega : 60≤r-1) t0 t1 Had Hcard).1
    have hu := (initial_pair_graph_lower_envelope hG (by omega : 60≤r-2) t0 t1 Uad Ucard).1
    rw [te,J,L] at wu
    rw [te] at hu
    have WH : w≤j+(j-l)*pairGridU false t+pairEps*P := by
      rw [mul_comm (j-l)]
      exact wi.trans (add_le_add_left wu (pairEps*P))
    have HH : h≤l+(l-l₂)*pairGridU false t := by
      apply hi.trans
      exact hu.trans_eq (by ring)
    have MH : 2 < t → m≤P-a-j+l-(P-2*a-j+2*l+a₃-l₂)*pairGridV false t+pairEps*P := by
      intro tt
      have mi' := mi (by dsimp [t] at tt; omega : 513 < i)
      have F := (initial_pair_graph_upper_envelope hG hr t0 t1 Ead Ecard).1 tt
      rw [show 513-t=1024-(i-1) by dsimp [t]; omega,Ie,Ie2] at F
      have EQ : (P-a-j+l)-(a-a₃-l+l₂)=P-2*a-j+2*l+a₃-l₂ := by ring
      rw [EQ] at F
      have Q := mi'.trans (add_le_add_left F (pairEps*P))
      exact Q.trans_eq (by ring)
    exact Or.inl ⟨t,t0,t1,WH,HH,MH⟩
  · let t := i-768
    have te : 768+t=i := by dsimp [t]; omega
    have t0 : 1≤t := by dsimp [t]; omega
    have t1 : t≤256 := by dsimp [t]; omega
    have hu := (initial_pair_graph_lower_envelope hG (by omega : 60≤r-2) t0 t1 Uad Ucard).2
    rw [te] at hu
    have mi' := mi (by omega : 513 < i)
    have F := (initial_pair_graph_upper_envelope hG hr t0 t1 Ead Ecard).2
    rw [show 257-t=1024-(i-1) by dsimp [t]; omega,Ie2] at F
    have HH : h≤2*l-l₂+(j-2*l+l₂)*pairGridU true t := by
      apply hi.trans
      exact hu.trans_eq (by ring)
    have MH : m≤(a-a₃-l+l₂)*(1-pairGridV true t)+pairEps*P := by
      rw [mul_comm (a-a₃-l+l₂)]
      have Q := mi'.trans (add_le_add_left F (pairEps*P))
      exact Q.trans_eq (by ring)
    exact Or.inr ⟨t,t0,t1,HH,MH⟩

#print axioms initial_pair_cut_rows

end HTTrees.Exterior
