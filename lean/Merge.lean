import Sites
noncomputable section
namespace Polygon
open Finset Filter Topology
variable {ι : Type} {s k : ℕ} {D : Defense s k}

def Owned (a : Board) (f : Sites ι) (E : Finset (Edge ι)) :=
  ∀ e ∈ E, mid f e ∈ a.maker

def Agrees (I : Finset ι) (f g : Sites ι) :=
  ∀ i ∉ I, f (.inl i) = g (.inl i) ∧ f (.inr i) = g (.inr i)

variable [DecidableEq ι] {I J : Finset ι} {a b : Board} {E F : Finset (Edge ι)}
  {f g : Sites ι}

def moveBlock (f : Sites ι) (I : Finset ι) (t : P) : Sites ι :=
  Sum.elim (fun i => if i ∈ I then f (.inl i)+t else f (.inl i))
    (fun i => if i ∈ I then f (.inr i)-t else f (.inr i))

theorem move_cont (f : Sites ι) (I : Finset ι) : Continuous (moveBlock f I) := by
  apply continuous_pi
  rintro (i|i) <;> by_cases h : i ∈ I <;> simp [moveBlock,h] <;> first | exact ⟨continuous_const,continuous_const⟩ | fun_prop

omit [DecidableEq ι] in
theorem Owned.keep (h : Owned a f E) (s : E ⊆ I ×ˢ I) (ne : Disjoint I J) (v : Agrees J f g)
    (m : a.maker ⊆ b.maker) : Owned b g E := by
  intro e he
  obtain ⟨x,y⟩ := mem_product.mp (s he)
  have eq : mid g e = mid f e := by
    unfold mid left right
    rw [(v _ (disjoint_left.mp ne x)).1,(v _ (disjoint_left.mp ne y)).2]
  rw [eq]
  exact m (h _ he)

theorem Owned.shift (h : Owned a f E) (s : E ⊆ I ×ˢ I) (t : P) :
    Owned a (moveBlock f I t) E := by
  intro e he
  obtain ⟨x,y⟩ := mem_product.mp (s he)
  have eq : mid (moveBlock f I t) e = mid f e := by
    simp [mid,moveBlock,left,right,x,y]
  rw [eq]; exact h e he

theorem shift_out (f : Sites ι) (I : Finset ι) (t : P) : Agrees I f (moveBlock f I t) :=
  fun i hi => by simp [moveBlock,hi]

theorem shift_in {e : Edge ι} (ne : Disjoint I J) (h : e ∈ I ×ˢ J)
    (f : Sites ι) (t : P) : mid (moveBlock f I t) e = mid f e+t := by
  obtain ⟨x,y⟩ := mem_product.mp h
  simp [mid,moveBlock,left,right,x,disjoint_left.mp ne.symm y,add_right_comm]

theorem edges_union {G : Finset (Edge ι)} (ne : Disjoint I J) (x : E ⊆ I ×ˢ I)
    (y : F ⊆ J ×ˢ J) (z : G ⊆ I ×ˢ J) :
    (E ∪ F ∪ G) ⊆ (I ∪ J) ×ˢ (I ∪ J) ∧
    (E ∪ F ∪ G).card = E.card+F.card+G.card := by
  constructor
  · intro e he
    rcases mem_union.mp he with h|h
    · rcases mem_union.mp h with h|h
      · exact product_subset_product (subset_union_left ..) (subset_union_left ..) (x h)
      · exact product_subset_product (subset_union_right ..) (subset_union_right ..) (y h)
    · exact product_subset_product (subset_union_left ..) (subset_union_right ..) (z h)
  have a : Disjoint E F := disjoint_left.mpr fun e he hf =>
    disjoint_left.mp ne (mem_product.mp (x he)).1 (mem_product.mp (y hf)).1
  have b : Disjoint (E ∪ F) G := by
    apply disjoint_left.mpr
    intro e h hg
    obtain ⟨i,j⟩ := mem_product.mp (z hg)
    rcases mem_union.mp h with u|u
    · exact disjoint_left.mp ne (mem_product.mp (x u)).2 j
    · exact disjoint_left.mp ne i (mem_product.mp (y u)).1
  rw [card_union_of_disjoint b,card_union_of_disjoint a]

variable [Fintype ι]

theorem merge (r : Reach D a) (h : Good f) (ne : Disjoint I J)
    (x : E ⊆ I ×ˢ I) (y : F ⊆ J ×ˢ J) (e : Owned a f E) (v : Owned a f F)
    (eq : J.card = I.card) (big : 2 ≤ I.card) (old : a.all.ncard^2 ≤ I.card^3)
    (n : ℕ) (few : 32*(n*(s+1)) ≤ I.card) :
    ∃ b g G, Reach D b ∧ Grows s a b n ∧ Good g ∧ Agrees I f g ∧
      G ⊆ (I ∪ J) ×ˢ (I ∪ J) ∧ G.card = E.card + F.card + n ∧ Owned b g G := by
  let O := r.fin.toFinset
  have eqO : (O : Set P) = a.all := Set.Finite.coe_toFinset _
  have sh := (h.reg.grid.subset (subset_univ (I ×ˢ J))).shift (O := O)
    (by rw [eqO]; exact r.gp)
  have keep := h.keep (move_cont f I) (by
    funext i; cases i <;> simp [moveBlock])
  obtain ⟨t,g,k⟩ := pick_generic sh keep
  obtain ⟨b,G,rb,u,w,c,_,m⟩ := g.rows eq big
    (by rw [← Set.ncard_eq_toFinset_card _ r.fin]; exact old) r eqO.symm n few
  obtain ⟨sub,card⟩ := edges_union ne x y w
  refine ⟨b,_,_,rb,u,k,shift_out f I t,sub,by rw [card,c],?_⟩
  intro p hp
  rcases mem_union.mp hp with q|q
  · rcases mem_union.mp q with q|q
    · exact u.maker (e.shift x t p q)
    · exact v.keep y ne.symm (shift_out f I t) u.maker p q
  · rw [shift_in ne (w q)]
    exact m p q

#print axioms merge
end Polygon
