import Counting
import Concurrency
import Mathlib.Tactic.Choose
noncomputable section
namespace Polygon
open Finset
variable {ι : Type}

def Twins (a b c d : ι) := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Properties of a square of candidate moves, after its generic shift. -/
structure Grid (E : Finset (ι × ι)) (f : ι × ι → P) : Prop where
  inj : Set.InjOn f ↑E
  gp : ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, a ≠ b → a ≠ c → b ≠ c → turn (f a) (f b) (f c) ≠ 0
  unique : ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, ∀ d ∈ E, Mixed a b → Mixed c d →
    wedge (f a) (f b) (f c) (f d) = 0 → Twins a b c d

structure Shifted (E : Finset (ι × ι)) (f : ι × ι → P) (O : Finset P) : Prop extends
    Grid E f where
  fresh : ∀ a ∈ E, f a ∉ O
  off : ∀ a ∈ E, ∀ p ∈ O, ∀ q ∈ O, p ≠ q → turn p q (f a) ≠ 0
  pair : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → ∀ p ∈ O, turn (f a) (f b) p ≠ 0
  test : ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, ∀ p ∈ O, ∀ q ∈ O, ∀ r ∈ O,
    p ≠ q → p ≠ r → q ≠ r → ∀ N, turn p (f a) N = 0 → turn q (f b) N = 0 →
      turn r (f c) N = 0 → wedge p q (f a) (f b) = 0

theorem wedge_trans {p q a b c d : P} (ne : p ≠ q)
    (u : wedge p q a b = 0) (v : wedge p q c d = 0) : wedge a b c d = 0 := by
  unfold wedge at *
  by_cases e : q.1-p.1 = 0
  · have h : q.2-p.2 ≠ 0 := fun f => ne (Prod.ext (sub_eq_zero.mp e).symm (sub_eq_zero.mp f).symm)
    apply mul_left_cancel₀ h
    linear_combination (b.2-a.2)*v - (d.2-c.2)*u
  · apply mul_left_cancel₀ e
    linear_combination (b.1-a.1)*v - (d.1-c.1)*u

variable {E S : Finset (ι × ι)} {f : ι × ι → P} {O T : Finset P}

theorem Grid.line (H : Grid E f) {p q : P} (ne : p ≠ q) :
    (E.filter fun a => turn p q (f a) = 0).card ≤ 2 := by
  apply card_two
  intro a ha b hb c hc ab ac bc
  obtain ⟨ia,xa⟩ := mem_filter.mp ha
  obtain ⟨ib,xb⟩ := mem_filter.mp hb
  obtain ⟨ic,xc⟩ := mem_filter.mp hc
  apply H.gp a ia b ib c ic ab ac bc
  rw [turn_rem p, col_trans ne xb xc, col_trans ne xb xa, col_trans ne xa xc]
  ring

theorem Shifted.bound [DecidableEq ι] {I J : Finset ι} (H : Shifted (I ×ˢ J) f O)
    (eq : J.card = I.card) (big : 2 ≤ I.card) (few : 32*T.card ≤ I.card)
    (old : O.card^2 ≤ I.card^3) (sub : S ⊆ I ×ˢ J)
    (hits : ∀ a ∈ S, ∃ n ∈ T, ∃ p ∈ O, p ≠ n ∧ turn p (f a) n = 0) :
    2*S.card ≤ I.card^2 := by
  classical
  choose! g hg p hp ne line using hits
  have diff (a b) (ha : a ∈ S) (hb : b ∈ S) (ab : a ≠ b) (e : g a = g b) : p a ≠ p b := by
    intro h
    have x := line a ha
    have y := line b hb
    rw [← h,← e] at y
    apply H.pair a (sub ha) b (sub hb) ab _ (hp a ha)
    apply col_pair (ne a ha)
    · rwa [← rotate,swap,neg_eq_zero,rotate]
    · rwa [← rotate,swap,neg_eq_zero,rotate]
  let W := (S ×ˢ S).filter (Linked S g)
  have hw (z) : z ∈ W ↔ Linked S g z :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_product.mpr ⟨h.1,h.2.1⟩,h⟩⟩
  have para {a b} (w : (a,b) ∈ W) :
      p a ≠ p b ∧ wedge (p a) (p b) (f a) (f b) = 0 := by
    obtain ⟨ha,hb,m,e,c,hc,ca,cb,k⟩ := (hw _).mp w
    have ab := diff a b ha hb (fun h => m.1 (congrArg Prod.fst h)) e
    have ac := diff a c ha hc (Ne.symm ca) k.symm
    have bc := diff b c hb hc (Ne.symm cb) (e.symm.trans k.symm)
    refine ⟨ab,H.test _ (sub ha) _ (sub hb) _ (sub hc) _ (hp a ha) _ (hp b hb) _
      (hp c hc) ab ac bc (g a) (line a ha) ?_ ?_⟩
    · exact e.symm ▸ line b hb
    · exact k ▸ line c hc
  apply groups sub eq g hg W hw big few
  let code (z : (ι × ι) × (ι × ι)) := (p z.1,p z.2)
  have card : W.card ≤ 2*(O ×ˢ O).card := by
    apply charge (f := code)
    · exact fun z hz => mem_product.mpr ⟨hp _ ((hw z).mp hz).1,hp _ ((hw z).mp hz).2.1⟩
    intro z _
    let F := W.filter fun a => code a = z
    by_cases h : F.Nonempty
    · obtain ⟨⟨a,b⟩,m⟩ := h
      obtain ⟨w,cod⟩ := mem_filter.mp m
      apply le_trans _ (card_le_two (a := (a,b)) (b := (b,a)))
      apply card_le_card
      rintro ⟨c,d⟩ hcd
      obtain ⟨v,cod'⟩ := mem_filter.mp hcd
      have x := (hw _).mp w
      have y := (hw _).mp v
      have ee : (p c,p d) = (p a,p b) := cod'.trans cod.symm
      have u := para v
      rw [(Prod.mk.inj ee).1,(Prod.mk.inj ee).2] at u
      rcases H.unique _ (sub x.1) _ (sub x.2.1) _ (sub y.1) _ (sub y.2.1) x.2.2.1 y.2.2.1
          (wedge_trans u.1 (para w).2 u.2) with ⟨ac,bd⟩|⟨ad,bc⟩
      · exact mem_insert.mpr (Or.inl (Prod.ext ac.symm bd.symm))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext bc.symm ad.symm)))
    · change F.card ≤ 2
      rw [not_nonempty_iff_eq_empty.mp h]; simp
  rw [card_product,← pow_two] at card
  exact card.trans (Nat.mul_le_mul_left _ old)

#print axioms Shifted.bound
end Polygon
