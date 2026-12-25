module

public import HTTrees.EligibleShift

@[expose] public section

namespace HTTrees

open Finset Finset.Colex UV
open scoped FinsetFamily

variable {α : Type*} [LinearOrder α]

/-- Every reversed pair disagrees at a coordinate whose two sections
are already initial. -/

-- We use an explicit coordinate statement because it works after any
-- order-preserving relabelling of the remaining vertices.
def EligibleSectionsFixed (D B : Finset α) (F : Finset (Finset α)) (r : ℕ) (a : α) : Prop :=
  ∀ x∈F,∀ y∈eligibleSets D B r,
    toColex y<toColex x → (a∈x ↔ a∈y) → y∈F

theorem eligible_colex_lt_of_top {x y : Finset α} {a : α}
    (hy : a∈y) (hx : a∉x) (ha : ∀ z∈x,z≤a) : toColex x<toColex y := by
  rw [toColex_lt_toColex_iff_exists_forall_lt]
  exact ⟨a,hy,hx,fun z hz _ => (ha z hz).lt_of_ne (fun he => hx (he ▸ hz))⟩

theorem eligible_reversed_pair_split_top {D B : Finset α} {F : Finset (Finset α)}
    {r : ℕ} {a : α} (ha : ∀ z∈D,z≤a) (hF : F⊆eligibleSets D B r)
    (hFix : EligibleSectionsFixed D B F r a)
    {x y : Finset α} (hx : x∈F) (hy : y∈eligibleSets D B r) (hy' : y∉F)
    (hxy : toColex y<toColex x) : a∈x ∧ a∉y := by
  have xD := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hF hx)).1).1
  by_cases h : a∈x
  · exact ⟨h,fun Y => hy' (hFix x hx y hy hxy (iff_of_true h Y))⟩
  · have H : a∈y := by
      by_contra Y
      exact hy' (hFix x hx y hy hxy (iff_of_false h Y))
    exact False.elim (not_lt_of_ge (eligible_colex_lt_of_top H h (fun z hz => ha z (xD hz))).le hxy)

theorem eligible_missing_excludes_anchor_block
    {D B : Finset α} {F : Finset (Finset α)} {r : ℕ} {a : α} {A S : Finset α}
    (ha : ∀ z∈D,z≤a) (hFix : ∀ z∈B, EligibleSectionsFixed D B F r z)
    (hA : A∈F) (haA : a∈A) (hS : S∈eligibleSets D B r) (hs : S∉F) (hSa : a∉S) :
    ∀ z∈B, z∈A ↔ z∉S := by
  have SD := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
  have L := eligible_colex_lt_of_top haA hSa (fun z hz => ha z (SD hz))
  intro z hz
  constructor
  · intro hmem hmem'
    exact hs (hFix z hz A hA S hS L (iff_of_true hmem hmem'))
  · intro hmem
    by_contra H
    exact hs (hFix z hz A hA S hS L (iff_of_false H hmem))

/-- If all initial low positions are in the block and the first allowed
higher position is also in the block, each missing set omitting the
maximum contains that first higher position and excludes all lower ones. -/
theorem eligible_missing_has_first_position
    {D B : Finset α} {F : Finset (Finset α)} {r : ℕ} {a p : α}
    (ha : ∀ z∈D,z≤a) (hpa : p<a) (hpB : p∈B)
    (hLow : ∀ z∈D,z<p → z∈B)
    (hFix : ∀ z∈B, EligibleSectionsFixed D B F r z)
    {A S : Finset α} (hA : A∈F) (haA : a∈A)
    (hAlo : ∀ z∈D,z<p → z∈A) (hpA : p∉A)
    (hS : S∈eligibleSets D B r) (hs : S∉F) (hSa : a∉S) :
    p∈S ∧ ∀ z∈S,p≤z := by
  have SD := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
  have L := eligible_missing_excludes_anchor_block ha hFix hA haA hS hs hSa
  refine ⟨?_,?_⟩
  · by_contra H
    exact hpA ((L p hpB).mpr H)
  · intro z hz
    by_contra! h
    exact ((L z (hLow z (SD hz) h)).mp (hAlo z (SD hz) h)) hz

/-- Two missing sets of a fixed layer cannot both omit the maximum in
the exceptional configuration. Replacing the first position of the
later one by a lower block position produces a separating present set. -/
theorem eligible_missing_omitting_top_unique
    {D B : Finset α} {F : Finset (Finset α)} {r : ℕ} {a p d : α}
    (ha : ∀ z∈D,z≤a) (hda : d<a) (hdp : d<p) (hdD : d∈D) (hdB : d∈B)
    (hFix : ∀ z∈B,EligibleSectionsFixed D B F r z)
    (hMax : EligibleSectionsFixed D B F r a)
    {A x y : Finset α} (hA : A∈F) (haA : a∈A) (hdA : d∈A)
    (hx : x∈eligibleSets D B r) (hy : y∈eligibleSets D B r)
    (hx' : x∉F) (hy' : y∉F) (hax : a∉x) (hay : a∉y)
    (hpx : p∈x) (hpy : p∈y) (hminX : ∀ z∈x,p≤z) (hminY : ∀ z∈y,p≤z) :
    x=y := by
  have H (X Y : Finset α) (hX : X∈eligibleSets D B r) (hY : Y∈eligibleSets D B r)
      (hx' : X∉F) (hax : a∉X) (hay : a∉Y)
      (hpx : p∈X) (hpy : p∈Y) (hminY : ∀ z∈Y,p≤z)
      (hxy : toColex X<toColex Y) : False := by
    let Z := insert d (Y.erase p)
    have YD := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hY).1).1
    have dY : d∉Y := fun e => (not_le_of_gt hdp) (hminY _ e)
    have ZD : Z⊆D := Finset.insert_subset_iff.mpr ⟨hdD,(Finset.erase_subset _ _).trans YD⟩
    have aZ : a∉Z := fun e => (Finset.mem_insert.mp e).elim hda.ne' (fun g => hay (mem_of_mem_erase g))
    have Zs : Z.card=r := by
      have K := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hY).1).2
      have N := Finset.card_pos.mpr ⟨p,hpy⟩
      change (insert d (Y.erase p)).card=r
      rw [Finset.card_insert_of_notMem (fun g => dY (mem_of_mem_erase g)),
        Finset.card_erase_of_mem hpy]
      omega
    have ZB : Z∈eligibleSets D B r := Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨ZD,Zs⟩,
      ⟨d,mem_inter.mpr ⟨mem_insert_self _ _,hdB⟩⟩⟩
    have Zlt : toColex Z<toColex A := eligible_colex_lt_of_top haA aZ (fun z hz => ha z (ZD hz))
    have ZF := hFix d hdB A hA Z ZB Zlt (iff_of_true hdA (mem_insert_self _ _))
    have XLZ : toColex X<toColex Z := by
      rw [toColex_lt_toColex_iff_exists_forall_lt] at hxy ⊢
      obtain ⟨t,tY,tX,h⟩ := hxy
      have tp : t≠p := fun e => tX (e.symm ▸ hpx)
      have PT : p<t := lt_of_le_of_ne (hminY _ tY) tp.symm
      refine ⟨t,mem_insert_of_mem (mem_erase.mpr ⟨tp,tY⟩),tX,?_⟩
      intro c cX cZ
      by_cases cy : c∈Y
      · have P : c=p := (by by_contra cp; exact cZ (mem_insert_of_mem (mem_erase.mpr ⟨cp,cy⟩)))
        exact P ▸ PT
      · exact h c cX cy
    exact hx' (hMax Z ZF X hX XLZ (iff_of_false aZ hax))
  rcases lt_trichotomy (toColex x) (toColex y) with l|e|l
  · exact False.elim (H x y hx hy hx' hax hay hpx hpy hminY l)
  · exact toColex_inj.mp e
  · exact False.elim (H y x hy hx hy' hay hax hpy hpx hminX l)

theorem eligible_present_at_top_unique
    {D B : Finset α} {F : Finset (Finset α)} {r : ℕ} {a p : α}
    (hF : F⊆eligibleSets D B r) (ha : ∀ z∈D,z≤a)
    (hpB : p∈B) (hpD : p∈D) (hpa : p<a)
    (hFix : EligibleSectionsFixed D B F r p)
    (hShift : ∀ i∈D,∀ j,i<j → IsCompressed {i} {j} F)
    {A X T : Finset α} (hA : A∈F) (haA : a∈A) (hT : T∈F) (haT : a∈T)
    (hAlo : ∀ z∈D,z<p → z∈A)
    (hX : X∈eligibleSets D B r) (hx : X∉F) (haX : a∉X) (hpX : p∈X) :
    T=A := by
  have XD := (mem_powersetCard.mp (mem_filter.mp hX).1).1
  have forbid (Y : Finset α) (hY : Y∈F) (hay : a∈Y) (hpy : p∈Y) : False := by
    have H := eligible_colex_lt_of_top hay haX (fun z hz => ha z (XD hz))
    exact hx (hFix Y hY X hX H (iff_of_true hpy hpX))
  have pT : p∉T := forbid T hT haT
  obtain ⟨TD,Tr⟩ := mem_powersetCard.mp (mem_filter.mp (hF hT)).1
  have Ar := (mem_powersetCard.mp (mem_filter.mp (hF hA)).1).2
  by_contra H
  have hsub : ¬T⊆A := fun e => H (Finset.eq_of_subset_of_card_le e (by omega))
  obtain ⟨z,hz,hzA⟩ := Finset.not_subset.mp hsub
  have za : z≠a := fun e => hzA (e.symm ▸ haA)
  have pz : p<z := by
    apply lt_of_le_of_ne (le_of_not_gt (fun e => hzA (hAlo _ (TD hz) e)))
    exact fun e => pT (e.symm ▸ hz)
  have compressE : compress ({p} : Finset α) ({z} : Finset α) T=(T∪{p})\{z} :=
    compress_of_disjoint_of_le (by simpa using pT) (Finset.singleton_subset_iff.mpr hz)
  have H := compress_mem_compression (u:=({p} : Finset α)) (v:=({z} : Finset α)) hT
  rw [(hShift p hpD z pz).eq,compressE] at H
  exact forbid _ H (mem_sdiff.mpr ⟨mem_union.mpr (Or.inl haT),by simpa using za.symm⟩)
    (mem_sdiff.mpr ⟨mem_union.mpr (Or.inr (mem_singleton_self _)),by simpa using pz.ne⟩)

theorem eligible_shadow_erase_eq_of_two_extensions {D B : Finset α} {r : ℕ}
    (hB : B⊆D) (hB2 : 2≤B.card) (hD : r+1≤D.card) (X : Finset α) :
    shadow ((eligibleSets D B r).erase X)=shadow (eligibleSets D B r) := by
  apply Subset.antisymm (shadow_monotone (erase_subset _ _))
  intro S hS
  obtain ⟨Y,hY,hSY,hc⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hS
  obtain ⟨YD,YC⟩ := mem_powersetCard.mp (mem_filter.mp hY).1
  have SD := hSY.trans YD
  have c : S.card+1=r := hc.symm.trans YC
  let Pool := if (S∩B).Nonempty then D\S else B
  have P2 : 2≤Pool.card := by
    unfold Pool
    split
    · rw [card_sdiff_of_subset SD]
      omega
    · exact hB2
  have plus (t : α) (ht : t∈Pool) : t∉S ∧ insert t S∈eligibleSets D B r := by
    unfold Pool at ht
    split at ht
    · rename_i h
      obtain ⟨td,ts⟩ := Finset.mem_sdiff.mp ht
      refine ⟨ts,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨td,SD⟩,
        (card_insert_of_notMem ts).trans c⟩,?_⟩⟩
      obtain ⟨z,hz⟩ := h
      obtain ⟨zs,zb⟩ := mem_inter.mp hz
      exact ⟨z,mem_inter.mpr ⟨mem_insert_of_mem zs,zb⟩⟩
    · rename_i h
      have ts : t∉S := fun tS => h ⟨t,mem_inter.mpr ⟨tS,ht⟩⟩
      exact ⟨ts,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hB ht,SD⟩,
        (card_insert_of_notMem ts).trans c⟩,⟨t,mem_inter.mpr ⟨mem_insert_self _ _,ht⟩⟩⟩⟩
  obtain ⟨t,ht,u,hu,htu⟩ := Finset.one_lt_card.mp (show 1<Pool.card by omega)
  obtain ⟨tn,tE⟩ := plus t ht
  obtain ⟨un,uE⟩ := plus u hu
  by_cases e : insert t S=X
  · have F : insert u S≠X := by
      intro G
      have E : t∈insert u S := (e.trans G.symm) ▸ mem_insert_self _ _
      exact htu ((mem_insert.mp E).resolve_right tn)
    exact mem_shadow_iff_insert_mem.mpr ⟨u,un,mem_erase.mpr ⟨F,uE⟩⟩
  · exact mem_shadow_iff_insert_mem.mpr ⟨t,tn,mem_erase.mpr ⟨e,tE⟩⟩

#print axioms eligible_missing_omitting_top_unique

end HTTrees
