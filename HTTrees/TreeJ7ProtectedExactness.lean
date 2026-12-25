module

public import HTTrees.TreeJ7OrdinaryImage
public import HTTrees.TreeJ7OrdinaryAmbient
public import HTTrees.ExteriorPairRestriction
public import HTTrees.TreeJ2ProtectedDomains

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic ExactCover

variable {V : Type*} [LinearOrder V]

/-- At an ordinary step both protected pairs persist as an edge or
as an isolated surviving leaf in each local domain. -/
theorem j7_ordinary_available_pairs {G : SimpleGraph V} {D : Finset V}
    {p q x y v : V} (h : SupportEdge G D p q x y) (hv : v∈D) (hx : v≠x) (hy : v≠y) :
    (SupportEdge G (outsideClosed G D v) p q x y ∨
      IsolatedOn G (outsideClosed G D v) x ∨ IsolatedOn G (outsideClosed G D v) y) ∧
    (SupportEdge G (D.erase v) p q x y ∨ IsolatedOn G (D.erase v) x ∨ IsolatedOn G (D.erase v) y) :=
  ⟨h.outsideClosed hv hx hy,Or.inl (h.erase hx.symm hy.symm)⟩

/-- Derive the first and second exactness simultaneously over the
coefficient extension from rational nonzero coordinates and minors. -/
theorem j7_available_exactness {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    {p₁ q₁ x₁ y₁ p₂ q₂ x₂ y₂ : Fin n}
    (h₁ : SupportEdge G D p₁ q₁ x₁ y₁ ∨ IsolatedOn G D x₁ ∨ IsolatedOn G D y₁)
    (h₂ : SupportEdge G D p₂ q₂ x₂ y₂ ∨ IsolatedOn G D x₂ ∨ IsolatedOn G D y₂)
    (dis : Disjoint ({p₁,q₁,x₁,y₁}:Finset (Fin n)) {p₂,q₂,x₂,y₂})
    (a b : Fin n→ℚ) (ax : a x₁≠0) (ay : a y₁≠0)
    (mxx : minor a b x₁ x₂≠0) (myx : minor a b y₁ x₂≠0)
    (mxy : minor a b x₁ y₂≠0) (myy : minor a b y₁ y₂≠0) :
    let a' : Fin n→CovectorField (Fin n) := fun x=>algebraMap ℚ _ (a x)
    let b' : Fin n→CovectorField (Fin n) := fun x=>algebraMap ℚ _ (b x)
    ExactOn (contraction a) (forestSpan G D) ∧
    ExactOn (contraction a') (forestSpan G D) ∧
    ExactOn (contraction b') (CycleSpace (contraction a') (forestSpan G D)) := by
  let L := CovectorField (Fin n)
  let a' : Fin n→L := fun x=>algebraMap ℚ L (a x)
  let b' : Fin n→L := fun x=>algebraMap ℚ L (b x)
  have nx : a' x₁≠0 := by simpa [a'] using ax
  have ny : a' y₁≠0 := by simpa [a'] using ay
  have ne {u w : Fin n} (hu : u∈({p₁,q₁,x₁,y₁}:Finset (Fin n))) (hw : w∈({p₂,q₂,x₂,y₂}:Finset (Fin n))) :
      u≠w := fun e => Finset.disjoint_left.mp dis hu (e.symm ▸ hw)
  have m {u w} (h : minor a b u w≠0) : minor a' b' u w≠0 := by
    change a' u*b' w-a' w*b' u≠0
    simpa only [a',b',← map_mul,← map_sub,map_ne_zero] using h
  exact ⟨exact_first_of_available_pair h₁ a ax ay,
    exact_first_of_available_pair h₁ a' nx ny,
    exact_second_of_available_pairs h₁ h₂
      (ne (by simp) (by simp)) (ne (by simp) (by simp)) (ne (by simp) (by simp)) (ne (by simp) (by simp))
      (ne (by simp) (by simp)).symm (ne (by simp) (by simp)).symm
      (ne (by simp) (by simp)).symm (ne (by simp) (by simp)).symm
      a' b' nx ny (m mxx) (m myx) (m mxy) (m myy)⟩

#print axioms j7_available_exactness

end HTTrees.Exterior
