import Merge
noncomputable section
namespace Polygon
open Finset

-- β indexes blocks, γ the copies within each block. Each requested slot
-- carries a prescribed column label. Different slots may use the same label.
abbrev Row (β γ : Type) := β × γ
abbrev Claim (β γ Λ : Type) := Edge (Row β γ) × Λ
def key {β γ Λ : Type} (p : Claim β γ Λ) := (p.1.1,p.2)
def rows {β γ : Type} [Fintype γ] (I : Finset β) : Finset (Row β γ) := I ×ˢ univ
def columns {β γ : Type} (I : Finset β) (y : γ) := I ×ˢ ({y} : Finset γ)

structure Valid {β γ Λ : Type} [Fintype γ] (col : Λ → γ)
    (I : Finset β) (T : Finset (Claim β γ Λ)) : Prop where
  member : ∀ p ∈ T, p.1.1 ∈ rows I ∧ p.1.2 ∈ columns I (col p.2)
  edges : Set.InjOn Prod.fst (T : Set (Claim β γ Λ))
  slots : Set.InjOn key (T : Set (Claim β γ Λ))

def Has {β γ Λ : Type} (a : Board) (f : Sites (Row β γ)) (T : Finset (Claim β γ Λ)) :=
  ∀ p ∈ T, mid f p.1 ∈ a.maker

variable {β γ Λ : Type} [Fintype γ] [DecidableEq γ] [DecidableEq β] [DecidableEq Λ]
  {col : Λ → γ} {I J : Finset β} {T U : Finset (Claim β γ Λ)}
  {a b : Board} {f g : Sites (Row β γ)}

omit [DecidableEq γ] [DecidableEq β] [DecidableEq Λ] in
theorem Valid.square (v : Valid col I T) (p) (hp : p ∈ T) :
    p.1.1 ∈ rows I ∧ p.1.2 ∈ rows I :=
  ⟨(v.member p hp).1,mem_product.mpr ⟨(mem_product.mp (v.member p hp).2).1,mem_univ _⟩⟩

omit [DecidableEq γ] [DecidableEq β] [DecidableEq Λ] in
theorem rows_ne (ne : Disjoint I J) : Disjoint (rows I : Finset (Row β γ)) (rows J) :=
  disjoint_left.mpr fun _ h k => disjoint_left.mp ne (mem_product.mp h).1 (mem_product.mp k).1

omit [DecidableEq γ] [DecidableEq β] [DecidableEq Λ] in
theorem Valid.preserve (v : Valid col I T) (h : Has a f T) (sub : a.maker ⊆ b.maker)
    (ne : Disjoint I J) (same : Agrees (rows J) f g) : Has b g T := by
  intro p hp
  obtain ⟨l,r⟩ := v.square p hp
  apply sub
  unfold mid left right
  rw [← (same _ (disjoint_left.mp (rows_ne ne) l)).1,
    ← (same _ (disjoint_left.mp (rows_ne ne) r)).2]
  exact h p hp

omit [DecidableEq Λ] in
theorem Valid.translate (v : Valid col I T) (h : Has a f T) (t : P) :
    Has a (moveBlock f (rows I) t) T := by
  intro p hp
  obtain ⟨l,r⟩ := v.square p hp
  have e : mid (moveBlock f (rows I) t) p.1 = mid f p.1 := by
    simp [mid,left,right,moveBlock,l,r]
  rw [e]; exact h p hp

theorem join_inj {α δ : Type} [DecidableEq α] {S R : Finset α} {u : α → δ}
    (h : Set.InjOn u ↑S) (k : Set.InjOn u ↑R) (p : ∀ a ∈ S, ∀ b ∈ R, u a ≠ u b) :
    Set.InjOn u (↑(S ∪ R) : Set α) := by
  rw [coe_union]
  rintro a (x|x) b (y|y) e
  · exact h x y e
  · exact (p a x b y e).elim
  · exact (p b y a x e.symm).elim
  · exact k x y e

theorem Valid.union (v : Valid col I T) (w : Valid col J U) (ne : Disjoint I J) :
    Valid col (I ∪ J) (T ∪ U) ∧ (T ∪ U).card = T.card+U.card := by
  have diff (p) (hp : p ∈ T) (q) (hq : q ∈ U) : p.1.1 ≠ q.1.1 := by
    intro e
    exact disjoint_left.mp (rows_ne ne) (v.square p hp).1 (e.symm ▸ (w.square q hq).1)
  refine ⟨⟨?_,join_inj v.edges w.edges (fun p hp q hq e => diff p hp q hq (congrArg Prod.fst e)),
    join_inj v.slots w.slots (fun p hp q hq e => diff p hp q hq ((Prod.mk.inj e).1))⟩,
    card_union_of_disjoint (disjoint_left.mpr fun p hp hq => diff p hp p hq rfl)⟩
  intro p hp
  rcases mem_union.mp hp with h|h
  · exact ⟨product_subset_product (subset_union_left ..) Subset.rfl (v.member _ h).1,
      product_subset_product (subset_union_left ..) Subset.rfl (v.member _ h).2⟩
  · exact ⟨product_subset_product (subset_union_right ..) Subset.rfl (w.member _ h).1,
      product_subset_product (subset_union_right ..) Subset.rfl (w.member _ h).2⟩

def Missing (I : Finset β) (T : Finset (Claim β γ Λ)) (x : Λ) :=
  (rows I).filter fun i => (i,x) ∉ T.image key

theorem Valid.fill (v : Valid col I T) (w : Valid col J U) (ne : Disjoint I J)
    {x : Λ} {R : Finset (Row β γ)} (miss : R ⊆ Missing I T x)
    {F : Finset (Edge (Row β γ))} (sub : F ⊆ R ×ˢ columns J (col x))
    (inj : Set.InjOn Prod.fst (F : Set (Edge (Row β γ)))) (h : Has a f T) (k : Has a f U) (own : Owned a f F) :
    ∃ V, Valid col (I ∪ J) V ∧ Has a f V ∧ V.card = T.card+U.card+F.card := by
  let Y := F.image (fun e => (e,x))
  have y (q) (hq : q ∈ Y) : q.1 ∈ F ∧ q.2 = x ∧ q.1.1 ∈ Missing I T x ∧
      q.1.2 ∈ columns J (col x) := by
    obtain ⟨e,m,rfl⟩ := mem_image.mp hq
    exact ⟨m,rfl,miss (mem_product.mp (sub m)).1,(mem_product.mp (sub m)).2⟩
  have de (p) (hp : p ∈ T ∪ U) (q) (hq : q ∈ Y) : p.1 ≠ q.1 := by
    obtain ⟨_,_,l,r⟩ := y _ hq
    intro e
    rcases mem_union.mp hp with m|m
    · exact disjoint_left.mp ne (mem_product.mp (v.square p m).2).1
        (by rw [e]; exact (mem_product.mp r).1)
    · exact disjoint_left.mp (rows_ne ne.symm) (w.square _ m).1
        (by rw [e]; exact (mem_filter.mp l).1)
  have ds (p) (hp : p ∈ T ∪ U) (q) (hq : q ∈ Y) : key p ≠ key q := by
    obtain ⟨_,e,l,_⟩ := y _ hq
    intro eq
    rcases mem_union.mp hp with m|m
    · exact (mem_filter.mp l).2 (mem_image.mpr ⟨p,m,eq.trans (Prod.ext rfl e)⟩)
    · have u : p.1.1 = q.1.1 := (Prod.mk.inj eq).1
      exact disjoint_left.mp (rows_ne ne.symm) (w.square _ m).1
        (by rw [u]; exact (mem_filter.mp l).1)
  have ye : Set.InjOn Prod.fst (Y : Set (Claim β γ Λ)) :=
    fun p hp q hq e => Prod.ext e ((y p hp).2.1.trans (y q hq).2.1.symm)
  have ys : Set.InjOn key (Y : Set (Claim β γ Λ)) := fun p hp q hq e =>
    ye hp hq (inj (y p hp).1 (y q hq).1 ((Prod.mk.inj e).1))
  obtain ⟨vu,card⟩ := v.union w ne
  refine ⟨T ∪ U ∪ Y,⟨?_,join_inj vu.edges ye de,join_inj vu.slots ys ds⟩,?_,?_⟩
  · intro q hq
    rcases mem_union.mp hq with p|p
    · exact vu.member _ p
    obtain ⟨_,e,l,r⟩ := y _ p
    rw [e]
    exact ⟨product_subset_product (subset_union_left ..) Subset.rfl (mem_filter.mp l).1,
      product_subset_product (subset_union_right ..) Subset.rfl r⟩
  · intro q hq
    rcases mem_union.mp hq with p|p
    · exact (mem_union.mp p).elim (h q) (k q)
    · exact own _ (y _ p).1
  · rw [card_union_of_disjoint (disjoint_left.mpr fun p hp hq => de p hp p hq rfl),card]
    unfold Y; rw [card_image_of_injective _ (fun _ _ eq => (Prod.mk.inj eq).1)]

#print axioms Valid.fill
end Polygon
