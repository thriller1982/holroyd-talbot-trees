module

public import HTTrees.TreeInitialPairMomentBridge
public import HTTrees.TreeInitialPairCenteredBound

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

variable {V : Type*} [LinearOrder V]

theorem initial_pair_p3_transforms {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {p q x y : V} (e : SupportEdge G D p q x y) (hp : p∈D) (hq : q∈D)
    (hx : G.Adj x p) (hy : G.Adj y q) (xy : x≠y)
    {r : ℕ} (hr : 2≤r) (hm : MinRankOn G D (2*r)) :
    let E := (D.erase x).erase y
    let A := outsideClosed G E p
    let B := outsideClosed G E q
    let U := (E.erase p).erase q
    let m (S : Finset V) := momentL G S (r-2)
    let g (S : Finset V) := momentL G S (r-1)
    let a := momentL G D r (X^2)
    g (E.erase p) X+g (E.erase q) X=a+m U 1-2*m U X ∧
    m A X+m B X=a-m U 1 ∧
    g (E.erase p) momentX-g (E.erase q) momentX=m B momentX-m A momentX ∧
    g (E.erase p) (X^2)≤m U X ∧ g (E.erase q) (X^2)≤m U X ∧
    m A (X^2)≤m U (X^2) ∧ m B (X^2)≤m U (X^2) := by
  let E := (D.erase x).erase y
  let A := outsideClosed G E p
  let B := outsideClosed G E q
  let U := (E.erase p).erase q
  let m (S : Finset V) := momentL G S (r-2)
  let g (S : Finset V) := momentL G S (r-1)
  have PE : p∈E := by simp [E,hx.ne.symm,e.y_ne_p.symm,hp]
  have QE : q∈E := by simp [E,hy.ne.symm,e.x_ne_q.symm,hq]
  have EA (f : ℚ⟦X⟧) : g (E.erase p) f=g U f+m B f :=
    initial_pair_deleted_support_moment e.adj QE (by omega) f
  have EB (f : ℚ⟦X⟧) : g (E.erase q) f=g U f+m A f := by
    have H := initial_pair_deleted_support_moment e.adj.symm PE (r:=r-1) (by omega) f
    rw [Finset.erase_right_comm (s:=E) (a:=q) (b:=p)] at H
    exact H
  have ⟨_,ra,rb,ru,_⟩ := initial_pair_domains e hp hq hx hy hm (by omega)
  have Ad {S : Finset V} (hS : MinRankOn G S (2*r-2)) :
      IsAdmissible G S ((2*r-2:ℕ):ℤ) := by simpa only [IsAdmissible,Int.toNat_natCast] using hS
  have aU : A⊆U := by
    intro w hw
    obtain ⟨we,wp,wap⟩ := mem_outsideClosed.mp hw
    exact Finset.mem_erase.mpr ⟨fun he => wap (he ▸ e.adj),Finset.mem_erase.mpr ⟨wp,we⟩⟩
  have bU : B⊆U := by
    intro w hw
    obtain ⟨we,wq,waq⟩ := mem_outsideClosed.mp hw
    exact Finset.mem_erase.mpr ⟨wq,Finset.mem_erase.mpr ⟨fun he => waq (he ▸ e.adj.symm),we⟩⟩
  have u2A : m A (X^2)≤m U (X^2) := initial_pair_second_moment_subdomain hG aU (by omega) (Ad ra) (Ad ru)
  have u2B : m B (X^2)≤m U (X^2) := initial_pair_second_moment_subdomain hG bU (by omega) (Ad rb) (Ad ru)
  have ⟨GX,GX2⟩ := initial_pair_residual_moments (G:=G) U hr
  change g U X=m U 1-m U X at GX
  change g U (X^2)=m U X-m U (X^2) at GX2
  have xi : ∀ w∈U, ¬G.Adj x w := by
    intro w hw ha
    have W := Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)
    exact e.isolated₁.2 w (Finset.mem_erase.mpr ⟨W.1,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase W.2)⟩) ha
  have xu : x∉U := by simp [U,E]
  have S := initial_pair_insert_isolate_moment (G:=G) xu xi (r:=r-1) (by omega) X
  change g (insert x U) X=g U X+m U X at S
  have J : g (insert x U) X=m U 1 := by linarith only [S,GX]
  have norm (S : Finset V) (f : ℚ⟦X⟧) : m S f=phi (r-2) (2*r-2) (f*forestH G S (2*r-2:ℤ)) := by
    rw [initial_pair_moment_at (G:=G) S (M:=2*r-2) (by omega),show ((2*r-2:ℕ):ℤ)=2*r-2 by omega]
  have norm' : g (insert x U) X=phi (r-1) (2*r-1) (X*forestH G (insert x U) (2*r-1:ℤ)) := by
    rw [initial_pair_moment_at (G:=G) _ (M:=2*r-1) (by omega),show ((2*r-1:ℕ):ℤ)=2*r-1 by omega]
  have V := initial_pair_moment_identity e hp hq hx hy hr (X:ℚ⟦X⟧)
  change momentL G D r (X*X)=phi (r-1) (2*r-1) (X*forestH G (insert x U) (2*r-1:ℤ))+
    phi (r-2) (2*r-2) (X*forestH G A (2*r-2:ℤ))+phi (r-2) (2*r-2) (X*forestH G B (2*r-2:ℤ)) at V
  rw [← norm',J,← norm A,← norm B,← pow_two X] at V
  change g (E.erase p) X+g (E.erase q) X=_ ∧ _ ∧
     g (E.erase p) momentX-g (E.erase q) momentX=_ ∧
     g (E.erase p) (X^2)≤_ ∧ g (E.erase q) (X^2)≤_ ∧ _
  rw [EA X,EB X,EA momentX,EB momentX,EA (X^2),EB (X^2),GX,GX2]
  exact ⟨by linarith only [V],by linarith only [V],by ring,
    by linarith only [u2B],by linarith only [u2A],u2A,u2B⟩

#print axioms initial_pair_p3_transforms

theorem initial_pair_p3_raw {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {D : Finset (Fin n)} {x y p q : Fin n} (e : SupportEdge G D p q x y)
    (hp : p∈D) (hq : q∈D) (hx : G.Adj x p) (hy : G.Adj y q) (xy : x≠y)
    (hr : 62≤r) (hn : 2*r≤n) (hm : MinRankOn G D (2*r))
    {F : Finset (Finset (Fin n))} (hF : F⊆degreeFaces G D r) (hI : Intersecting F)
    (sx : LeafStable F p x) (sy : LeafStable F q y)
    {K : ℚ} (hK : ∀ v,((F.filter (v∈ ·)).card:ℚ)≤K) :
    let E := (D.erase x).erase y
    let A := outsideClosed G E p
    let B := outsideClosed G E q
    let U := (E.erase p).erase q
    let m (S : Finset (Fin n)) := momentL G S (r-2)
    let a := momentL G D r (X^2)
    let h := ((initialPairBoth F x y).card:ℚ)
    let t := |m B momentX-m A momentX|
    ((initialPairOneTrace F x y).card:ℚ)+(initialPairOneTrace F y x).card≤
      max (a+m U 1-2*m U X+t) (K-h+m U X) ∧
    ((initialPairCentered F x y q).card:ℚ)+(initialPairCentered F y x p).card≤
      max (a-m U 1+t) (h+m U (X^2)) := by
  have xd := Finset.mem_of_mem_erase e.isolated₁.1
  have yd := Finset.mem_of_mem_erase e.isolated₂.1
  have ux : ∀ w∈D, G.Adj x w → w=p := by
    intro w hw ha
    by_contra hn
    exact e.isolated₁.2 w (Finset.mem_erase.mpr ⟨hn,hw⟩) ha
  have uy : ∀ w∈D, G.Adj y w → w=q := by
    intro w hw ha
    by_contra hn
    exact e.isolated₂.2 w (Finset.mem_erase.mpr ⟨hn,hw⟩) ha
  have M := initial_pair_one_bound hG hx hy ux uy xd yd hr hn hm hF hI hK
  have N := initial_pair_centered_bound hG e hp hq hx hy xy hr hn hm hF hI sx sy
  obtain ⟨U1,U2,T,C,D1,A1,B1⟩ := initial_pair_p3_transforms hG e hp hq hx hy xy (r:=r) (by omega) hm
  dsimp only at M N
  rw [U1,T] at M
  rw [U2,abs_sub_comm] at N
  exact ⟨M.trans (max_le_max le_rfl (add_le_add_right (max_le C D1) _)),
    N.trans (max_le_max le_rfl (add_le_add_right (max_le A1 B1) _))⟩

#print axioms initial_pair_p3_raw

end HTTrees.Exterior
