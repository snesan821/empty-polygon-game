import Play
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
noncomputable section
namespace Polygon
open Finset
variable {ι α β : Type}

theorem card_two {S : Finset α} (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
    a ≠ b → a ≠ c → b ≠ c → False) : S.card ≤ 2 := by
  by_contra! e
  obtain ⟨a,ha,b,hb,c,hc,x,y,z⟩ := two_lt_card.mp e
  exact h a ha b hb c hc x y z

theorem charge [DecidableEq β] {S : Finset α} {T : Finset β} {f : α → β} {n : ℕ}
    (m : ∀ a ∈ S, f a ∈ T)
    (h : ∀ b ∈ T, (S.filter fun a => f a = b).card ≤ n) : S.card ≤ n*T.card :=
  card_le_mul_card_image_of_maps_to m n h

theorem card_cover [DecidableEq α] {S T U : Finset α} (h : ∀ a ∈ S, a ∈ T ∨ a ∈ U) :
    S.card ≤ T.card + U.card :=
  (card_le_card (show S ⊆ T ∪ U from fun a ha => mem_union.mpr (h a ha))).trans (card_union_le ..)

theorem fibers [DecidableEq α] [DecidableEq β] {S : Finset α} {T : Finset β} (f : α → β)
    (m : ∀ a ∈ S, f a ∈ T) :
    ∑ b ∈ T, (S.filter fun a => f a = b).card = S.card := by
  rw [← card_biUnion]
  · congr 1
    ext a
    simp only [mem_biUnion,mem_filter]
    exact ⟨fun ⟨_,_,e,_⟩ => e,fun e => ⟨_,m a e,e,rfl⟩⟩
  · intro a _ b _ ne
    exact disjoint_left.mpr fun x h k =>
      ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)

def Mixed (a b : ι × ι) := a.1 ≠ b.1 ∧ a.2 ≠ b.2

/-- Ordered pairs of cells assigned to the same new point and with a third
cell in its group. Only pairs changing both coordinates count. -/
def Linked (S : Finset (ι × ι)) (f : ι × ι → α) (p : (ι × ι) × (ι × ι)) :=
  p.1 ∈ S ∧ p.2 ∈ S ∧ Mixed p.1 p.2 ∧ f p.1 = f p.2 ∧
    ∃ c ∈ S, c ≠ p.1 ∧ c ≠ p.2 ∧ f c = f p.1

theorem unmixed [DecidableEq ι] {I J : Finset ι} {S : Finset (ι × ι)} (sub : S ⊆ I ×ˢ J) (eq : J.card = I.card)
    (a : ι × ι) :
    (S.filter fun b => b.1 = a.1 ∨ b.2 = a.2).card ≤ 2*I.card := by
  have u : (S.filter fun b => b.1 = a.1 ∨ b.2 = a.2) ⊆
      ({a.1} ×ˢ J) ∪ (I ×ˢ {a.2}) := by
    intro b hb
    obtain ⟨e,h⟩ := mem_filter.mp hb
    obtain ⟨i,j⟩ := mem_product.mp (sub e)
    exact mem_union.mpr (h.imp (fun f => mem_product.mpr ⟨mem_singleton.mpr f,j⟩)
      (fun f => mem_product.mpr ⟨i,mem_singleton.mpr f⟩))
  exact (card_le_card u).trans ((card_union_le ..).trans (by simp [two_mul,eq]))

theorem group_bound [DecidableEq ι] [DecidableEq α]
    {I J : Finset ι} {S : Finset (ι × ι)} (sub : S ⊆ I ×ˢ J) (eq : J.card = I.card)
    (f : ι × ι → α) (x : α) (W : Finset ((ι × ι) × (ι × ι)))
    (all : ∀ p, Linked S f p → p ∈ W) :
    let G := S.filter fun a => f a = x
    G.card * G.card ≤ (2*I.card+2)*G.card + (W.filter fun p => f p.1 = x).card := by
  classical
  intro G
  let bad := (G ×ˢ G).filter fun p => ¬ Linked S f p
  have b : bad.card ≤ (2*I.card+2)*G.card := by
    apply charge (f := Prod.fst) (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
    intro a ha
    let R := bad.filter fun p => p.1 = a
    have key (p) (hp : p ∈ R) : p.1 = a ∧ p.2 ∈ G ∧ ¬ Linked S f p := by
      obtain ⟨k,e⟩ := mem_filter.mp hp
      obtain ⟨v,w⟩ := mem_filter.mp k
      exact ⟨e,(mem_product.mp v).2,w⟩
    have inj : Set.InjOn Prod.snd (R : Set ((ι × ι) × (ι × ι))) :=
      fun p hp q hq eq => Prod.ext ((key p hp).1.trans (key q hq).1.symm) eq
    by_cases small : G.card ≤ 2
    · exact (card_le_card_of_injOn (t := G) Prod.snd (fun p hp => (key p hp).2.1) inj).trans
        (by omega)
    have um (p) (hp : p ∈ R) : p.2 ∈ S.filter (fun b => b.1 = a.1 ∨ b.2 = a.2) := by
      obtain ⟨e,k,no⟩ := key p hp
      obtain ⟨i,j⟩ := mem_filter.mp k
      obtain ⟨ax,fx⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨i,?_⟩
      by_contra! h
      apply no
      refine ⟨e.symm ▸ ax,i,by rw [e]; exact ⟨h.1.symm,h.2.symm⟩,
        by rw [e,fx,j],?_⟩
      by_contra n
      apply small
      apply le_trans _ (card_le_two (a := p.1) (b := p.2))
      apply card_le_card
      intro c hc
      obtain ⟨cs,fc⟩ := mem_filter.mp hc
      simp only [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr fun u => by
        by_contra v
        exact n ⟨c,cs,u,v,by rw [e,fx,fc]⟩
    exact (card_le_card_of_injOn Prod.snd (fun p hp => um p hp) inj).trans
      ((unmixed sub eq a).trans (by omega))
  rw [← card_product]
  apply le_trans _ (Nat.add_le_add_right b (W.filter fun p => f p.1 = x).card)
  apply card_cover
  intro p hp
  by_cases e : Linked S f p
  · exact Or.inr (mem_filter.mpr ⟨all p e,(mem_filter.mp (mem_product.mp hp).1).2⟩)
  · exact Or.inl (mem_filter.mpr ⟨hp,e⟩)

theorem groups [DecidableEq ι] [DecidableEq α] {I J : Finset ι} {S : Finset (ι × ι)}
    {T : Finset α} (sub : S ⊆ I ×ˢ J) (eq : J.card = I.card) (f : ι × ι → α) (m : ∀ a ∈ S, f a ∈ T)
    (W : Finset ((ι × ι) × (ι × ι))) (hw : ∀ p, p ∈ W ↔ Linked S f p)
    (large : 2 ≤ I.card) (few : 32*T.card ≤ I.card) (cap : W.card ≤ 2*I.card^3) :
    2*S.card ≤ I.card^2 := by
  let g := fun x => (S.filter fun a => f a = x).card
  let w := fun x => (W.filter fun p => f p.1 = x).card
  have bound (x : α) (_ : x ∈ T) :
      (8*I.card)*g x ≤ (2*I.card+2)*g x + w x + 16*I.card^2 := by
    have b : g x*g x ≤ (2*I.card+2)*g x + w x := group_bound sub eq f x W (fun p => (hw p).mpr)
    have a : 8*I.card*g x ≤ g x*g x + 16*I.card^2 := by
      have h : (8:ℤ)*I.card*g x ≤ (g x:ℤ)*g x + 16*(I.card:ℤ)^2 := by
        nlinarith only [sq_nonneg ((g x:ℤ)-4*I.card)]
      exact_mod_cast h
    omega
  have h := sum_le_sum bound
  have gs : ∑ x ∈ T, g x = S.card := fibers f m
  have ws : ∑ x ∈ T, w x = W.card :=
    fibers (fun p => f p.1) (fun p hp => m _ ((hw _).mp hp).1)
  rw [← mul_sum, sum_add_distrib,sum_add_distrib,← mul_sum,gs,ws,sum_const,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (show 0 < 5*I.card by omega)
  nlinarith only [h,cap,Nat.mul_le_mul_right (I.card^2) few,Nat.mul_le_mul_right S.card large]

#print axioms groups
end Polygon
