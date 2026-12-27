import Stock
noncomputable section
namespace Polygon
open Finset
open scoped Classical
variable {ι C : Type} [Fintype ι] [DecidableEq ι] {s k m n : ℕ} {a b c : Board}
  {D : Defense s k} {f : Sites ι} {i : ι} {V : ι → C → Finset ι}

structure Run (s : ℕ) (f : Sites ι) (a b : Board) (n : ℕ) : Prop extends Grows s a b n where
  preserve : ∀ e, Live a f e → (∀ x ∈ b.breaker \ a.breaker, line f e x ≠ 0) → Live b f e
omit [Fintype ι] [DecidableEq ι] in
theorem Run.trans (h : Run s f a b n) (l : Run s f b c m) (fin : c.all.Finite) :
    Run s f a c (n+m) := by
  refine ⟨h.toGrows.trans l.toGrows fin,?_⟩
  intro e u v
  exact l.preserve e (h.preserve _ u (fun x hx => v _ ⟨l.breaker hx.1,hx.2⟩))
    (fun x hx => v _ ⟨hx.1,fun y => hx.2 (h.breaker y)⟩)

def Supply (a : Board) (f : Sites ι) (V : ι → C → Finset ι) (i : ι) (L : ℕ) :=
  ∀ y, L ≤ (V i y).card ∧ ∀ j ∈ V i y, Live a f (i,j) ∧ SafeR a f j

def taken (b : Board) (f : Sites ι) (i : ι) (S : Finset ι) :=
  S.filter fun j => Fixed b f (i,j)

omit [Fintype ι] [DecidableEq ι] in
theorem taken_mono (f : Sites ι) (i : ι) (S : Finset ι) (h : a.maker ⊆ b.maker) :
    taken a f i S ⊆ taken b f i S := fun _ m =>
  mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.keep h⟩

omit [DecidableEq ι] in
theorem SafeL.out (h : SafeL b f i) (reg : Regular f) (gp : GP b.all) :
    site f (.inl i) ∉ b.all := by
  obtain ⟨j,w⟩ := h
  exact w.safe reg gp (Or.inl rfl)

omit [DecidableEq ι] in
theorem line_disjoint (reg : Regular f) (rb : Reach D b) (left : SafeL b f i)
    {x : P} (hx : x ∈ b.all) {u v : ι} (a : line f (i,u) x = 0)
    (d : line f (i,v) x = 0) : u = v := by
  by_contra ne
  have eq := reg.incident_cross (u := .inl i) (Or.inl rfl) (Or.inl rfl)
    (fun h => ne (congrArg Prod.snd h)) a d
  exact left.out reg rb.gp (eq ▸ hx)

def width (s F H : ℕ) := F + H*F*s

theorem next_edge {F H : ℕ} (pos : 0 < F) (reg : Regular f) (rb : Reach D b)
    (m : Run s f a b n) (le : n ≤ H*F) (l : n = 0 ∨ SafeL b f i)
    (supply : Supply a f V i (width s F H)) (y : C) :
    ∃ j ∈ V i y, Live b f (i,j) ∧ ((taken b f i (V i y)).card < F → ¬ Fixed b f (i,j)) := by
  let Q := V i y
  let X := (rb.fin.subset (show b.breaker \ a.breaker ⊆ b.all from fun _ h => Or.inr h.1)).toFinset
  have eq : (X : Set P) = b.breaker \ a.breaker := Set.Finite.coe_toFinset _
  have small := m.replies
  rw [← eq,Set.ncard_coe_finset] at small
  by_cases large : F ≤ (taken b f i Q).card
  · obtain ⟨j,hj⟩ := card_pos.mp (pos.trans_le large)
    exact ⟨j,(mem_filter.mp hj).1,Or.inl (mem_filter.mp hj).2,fun e => (e.not_ge large).elim⟩
  let Bad := fun x => Q.filter fun j => line f (i,j) x = 0
  have cost : (X.biUnion Bad).card ≤ H*F*s := by
    have g : (X.biUnion Bad).card ≤ X.card*1 := by
      apply card_biUnion_le_card_mul
      intro x hx
      rcases l with rfl|left
      · have := card_pos.mpr ⟨x,hx⟩; rw [zero_mul] at small; omega
      have bx : x ∈ b.breaker \ a.breaker := eq ▸ (show x ∈ (X : Set P) from hx)
      exact card_le_one.mpr fun u h v k => line_disjoint reg rb left (Or.inr bx.1)
        (mem_filter.mp h).2 (mem_filter.mp k).2
    rw [mul_one] at g
    exact g.trans (small.trans (Nat.mul_le_mul_right _ le))
  by_contra! none
  have cover : Q.card ≤ (taken b f i Q).card + (X.biUnion Bad).card := by
    apply card_cover
    intro j hj
    by_cases z : Fixed b f (i,j)
    · exact Or.inl (mem_filter.mpr ⟨hj,z⟩)
    right
    by_contra h
    have v := m.preserve _ ((supply y).2 j hj).1 (fun x hx u => h (mem_biUnion.mpr
      ⟨x,show x ∈ X from (show x ∈ (X : Set P) by rwa [eq]),mem_filter.mpr ⟨hj,u⟩⟩))
    exact z ((none _ hj v).2)
  have lo : F+H*F*s ≤ Q.card := (supply y).1
  omega

variable [Fintype C] [DecidableEq C]
def Complete (b : Board) (f : Sites ι) (V : ι → C → Finset ι) (i : ι) (F : ℕ) :=
  ∀ y, F ≤ (taken b f i (V i y)).card

theorem finish (r : Reach D a) (reg : Regular f) {F : ℕ} (pos : 0 < F)
    (supply : Supply a f V i (width s F (Fintype.card C))) :
    ∃ b, Reach D b ∧ Run s f a b (Fintype.card C*F) ∧ Complete b f V i F := by
  have step (U : Finset (C × Fin F)) : ∃ b, Reach D b ∧ Run s f a b U.card ∧
      (U.card = 0 ∨ SafeL b f i) ∧ ∀ y,
      (U.filter fun p => p.1 = y).card ≤ (taken b f i (V i y)).card := by
    induction U using Finset.induction_on with
    | empty => exact ⟨a,r,⟨Grows.zero ..,fun _ h _ => h⟩,Or.inl rfl,by simp⟩
    | @insert x U nx ih =>
      obtain ⟨b,rb,m,l,h⟩ := ih
      have size := card_le_univ U
      rw [Fintype.card_prod,Fintype.card_fin] at size
      obtain ⟨j,hj,u,v⟩ := next_edge pos reg rb m size l supply x.1
      obtain ⟨c,rc,p,z,y⟩ := secure_live rb reg u
      rw [card_insert_of_notMem nx]
      refine ⟨c,rc,m.trans ⟨p,y⟩ rc.fin,Or.inr ⟨j,z⟩,?_⟩
      intro w
      have sub := taken_mono f i (V i w) p.maker
      by_cases e : x.1 = w
      · subst w
        by_cases low : (taken b f i (V i x.1)).card < F
        · have ne : j ∉ taken b f i (V i x.1) := fun g => v low (mem_filter.mp g).2
          have g := card_le_card (insert_subset (mem_filter.mpr ⟨hj,z⟩) sub)
          rw [card_insert_of_notMem ne] at g
          rw [filter_insert,ite_eq_left rfl,card_insert_of_notMem
            (fun h => nx (mem_filter.mp h).1)]
          exact (Nat.add_le_add_right (h _) _).trans g
        have cap : ((insert x U).filter fun p => p.1 = x.1).card ≤ F := by
          have su : ((insert x U).filter fun p => p.1 = x.1) ⊆ {x.1} ×ˢ (univ : Finset (Fin F)) :=
            fun _ h => mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp h).2,mem_univ _⟩
          exact (card_le_card su).trans (by simp)
        exact cap.trans ((le_of_not_gt low).trans (card_le_card sub))
      · rw [filter_insert,ite_eq_right e]
        exact (h w).trans (card_le_card sub)
  obtain ⟨b,rb,u,_,g⟩ := step univ
  rw [card_univ,Fintype.card_prod,Fintype.card_fin] at u
  refine ⟨b,rb,u,fun y => ?_⟩
  have e : (univ.filter fun p : C × Fin F => p.1 = y) = {y} ×ˢ univ := by ext ⟨a,k⟩; simp [eq_comm]
  simpa [e] using g y

#print axioms finish
end Polygon
