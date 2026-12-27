import Square
noncomputable section
namespace Polygon
open Finset Filter
variable {ι : Type} {E : Finset (ι × ι)} {f : ι × ι → P} {O T : Finset P}

theorem Grid.shift (g : Grid E f) (gp : GP (O : Set P)) :
    ∀ᶠ t in residual P, Shifted E (fun a => f a+t) O := by
  have u : ∀ᶠ t in residual P, ∀ a ∈ E, ∀ p ∈ O, (f a+t).1 ≠ p.1 := by
    refine E.finite_toSet.eventually_all.mpr fun a _ => O.finite_toSet.eventually_all.mpr fun p _ => ?_
    have h := (((Planar.const (f a)).add Planar.id).1.sub (Poly.const p.1)).avoid
      (p.1-(f a).1+1,0) (by simp; ring_nf; simp)
    exact h.mono fun _ e eq => e (sub_eq_zero.mpr eq)
  have v : ∀ᶠ t in residual P, ∀ a ∈ E, ∀ p ∈ O, ∀ q ∈ O, p ≠ q → turn p q (f a+t) ≠ 0 := by
    refine E.finite_toSet.eventually_all.mpr fun a _ => O.finite_toSet.eventually_all.mpr fun p _ =>
      O.finite_toSet.eventually_all.mpr fun q _ => ?_
    by_cases e : p ≠ q
    · exact (shifted_off _ _ _ e).mono fun _ k _ => k
    · exact Eventually.of_forall fun _ k => (e k).elim
  have w : ∀ᶠ t in residual P, ∀ a ∈ E, ∀ b ∈ E, ∀ p ∈ O, a ≠ b → turn (f a+t) (f b+t) p ≠ 0 := by
    refine E.finite_toSet.eventually_all.mpr fun a ha => E.finite_toSet.eventually_all.mpr fun b hb =>
      O.finite_toSet.eventually_all.mpr fun p _ => ?_
    by_cases e : a ≠ b
    · exact (shifted_pair _ _ _ (fun k => e (g.inj ha hb k))).mono fun _ k _ => k
    · exact Eventually.of_forall fun _ k => (e k).elim
  have z : ∀ᶠ t in residual P, ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, ∀ p ∈ O, ∀ q ∈ O, ∀ r ∈ O,
      p ≠ q → p ≠ r → q ≠ r → ∀ N, turn p (f a+t) N = 0 → turn q (f b+t) N = 0 →
      turn r (f c+t) N = 0 → wedge p q (f a+t) (f b+t) = 0 := by
    refine E.finite_toSet.eventually_all.mpr fun a _ => E.finite_toSet.eventually_all.mpr fun b _ =>
      E.finite_toSet.eventually_all.mpr fun c _ => O.finite_toSet.eventually_all.mpr fun p hp =>
      O.finite_toSet.eventually_all.mpr fun q hq => O.finite_toSet.eventually_all.mpr fun r hr => ?_
    by_cases e : p ≠ q ∧ p ≠ r ∧ q ≠ r
    · exact (translation_test p q r (f a) (f b) (f c) (gp p hp q hq r hr e.1 e.2.2 e.2.1)).mono
        fun _ k _ _ _ => k
    · exact Eventually.of_forall fun _ i j k => (e ⟨i,j,k⟩).elim
  filter_upwards [u,v,w,z] with t h i j k
  refine ⟨⟨fun _ ha _ hb e => g.inj ha hb (add_right_cancel e),?_,?_⟩,
    fun a ha e => h a ha _ e rfl,i,fun a ha b hb e p hp => j a ha b hb p hp e,k⟩
  · intro a ha b hb c hc ab ac bc
    simpa [turn] using g.gp _ ha _ hb _ hc ab ac bc
  · intro a ha b hb c hc d hd m n e
    exact g.unique _ ha _ hb _ hc _ hd m n (by simpa [wedge] using e)

theorem Shifted.legal [DecidableEq ι] {I J : Finset ι} (g : Shifted (I ×ˢ J) f O)
    (eq : J.card = I.card) (big : 2 ≤ I.card) (few : 32*T.card ≤ I.card)
    (old : O.card^2 ≤ I.card^3) (R : Finset ι) (small : 32*R.card ≤ I.card)
    {U : Set P} (gp : GP U) (board : U = (O : Set P) ∪ ↑T) :
    ∃ a ∈ I ×ˢ J, a.1 ∉ R ∧ Legal U (f a) := by
  classical
  let E := I ×ˢ J
  let S := E.filter fun a => ∃ n ∈ T, ∃ p ∈ O, p ≠ n ∧ turn p (f a) n = 0
  let C := E.filter fun a => f a ∈ T
  let lines (p : P × P) := if p.1 = p.2 then (∅ : Finset (ι × ι))
    else E.filter fun a => turn p.1 p.2 (f a) = 0
  let W := (T ×ˢ T).biUnion lines
  have s : 2*S.card ≤ I.card^2 := g.bound eq big few old (filter_subset ..)
    (fun _ ha => (mem_filter.mp ha).2)
  have c : C.card ≤ T.card := card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2)
    (fun _ h _ k e => g.inj (mem_filter.mp h).1 (mem_filter.mp k).1 e)
  have w : W.card ≤ T.card*T.card*2 := by
    rw [← card_product]
    apply card_biUnion_le_card_mul
    intro p _
    unfold lines
    split
    · simp
    · exact g.toGrid.line (by assumption)
  by_contra! no
  have cover : E.card ≤ S.card + ((C ∪ W) ∪ R ×ˢ J).card := by
    apply card_cover
    intro a ha
    by_contra! bad
    have k := (not_or.mp (mt mem_union.mpr bad.2))
    have c' := (not_or.mp (mt mem_union.mpr k.1))
    have cross' (p : P) (hp : p ∈ O) (n : P) (hn : n ∈ T) (ne : p ≠ n) :
        turn p n (f a) ≠ 0 := by
      intro e
      apply bad.1
      exact mem_filter.mpr ⟨ha,n,hn,p,hp,ne,by rw [← rotate,swap,neg_eq_zero,rotate]; exact e⟩
    apply no a ha (fun h => k.2 (mem_product.mpr ⟨h,(mem_product.mp ha).2⟩))
    apply legal_of gp
    · rw [board]
      exact fun e => e.elim (g.fresh a ha) (fun h => c'.1 (mem_filter.mpr ⟨ha,h⟩))
    rw [board]
    rintro p (hp|hp) q (hq|hq) ne
    · exact g.off a ha p hp q hq ne
    · exact cross' p hp q hq ne
    · rw [swap]; exact neg_ne_zero.mpr (cross' q hq p hp (Ne.symm ne))
    · intro e
      apply c'.2
      apply mem_biUnion.mpr
      exact ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,by simpa [lines,ne] using And.intro ha e⟩
  have a := cover.trans (Nat.add_le_add_left (card_union_le ..) _)
  unfold E at a
  have cw := card_union_le C W
  rw [card_product,card_product,eq] at a
  nlinarith only [s,c,w,a,cw,Nat.mul_le_mul_right I.card small,few,Nat.mul_le_mul few few,Nat.mul_le_mul_left I.card big,
    show 0 < I.card by omega]

variable {s k : ℕ} {D : Defense s k} {a : Board}

theorem Shifted.rows [DecidableEq ι] {I J : Finset ι} (g : Shifted (I ×ˢ J) f O)
    (eq : J.card = I.card) (big : 2 ≤ I.card) (old : O.card^2 ≤ I.card^3)
    (h : Reach D a) (o : a.all = ↑O) (n : ℕ) (few : 32*(n*(s+1)) ≤ I.card) :
    ∃ b F, Reach D b ∧ Grows s a b n ∧ F ⊆ I ×ˢ J ∧ F.card = n ∧ Set.InjOn Prod.fst (F : Set (ι × ι)) ∧
      ∀ e ∈ F, f e ∈ b.maker := by
  classical
  induction n with
  | zero => exact ⟨a,∅,h,Grows.zero ..,empty_subset _,rfl,by simp,by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul n (s+1),mul_add 32] at few
    obtain ⟨b,F,r,u,sub,card,inj,own⟩ := ih (by omega)
    let T := (r.fin.sdiff (t := a.all)).toFinset
    have small : 32*T.card ≤ I.card := by
      have nt : T.card ≤ n*(s+1) := by rw [← Set.ncard_eq_toFinset_card _ (r.fin.sdiff)]; exact u.points
      omega
    have bd : b.all = (O : Set P) ∪ ↑T := by
      unfold T
      rw [Set.Finite.coe_toFinset,← o,Set.union_sdiff_cancel u.sub]
    have sm : 32*(F.image Prod.fst).card ≤ I.card := by
      have l := card_image_le (f := @Prod.fst ι ι) (s := F)
      have : n ≤ n*(s+1) := Nat.le_mul_of_pos_right n (Nat.succ_pos s)
      omega
    obtain ⟨e,he,unused,leg⟩ := g.legal eq big small old _ sm r.gp bd
    obtain ⟨c,t,v,m⟩ := r.play leg
    have ne : e ∉ F := fun k => leg.1 (Or.inl (own _ k))
    refine ⟨c,insert e F,t,u.trans v t.fin,insert_subset he sub,by rw [card_insert_of_notMem ne,card],?_,?_⟩
    · rw [coe_insert]
      rintro i (rfl|hi) j (rfl|hj) eq
      · rfl
      · exact (unused (mem_image.mpr ⟨j,hj,eq.symm⟩)).elim
      · exact (unused (mem_image.mpr ⟨i,hi,eq⟩)).elim
      · exact inj hi hj eq
    rintro x hx
    rcases mem_insert.mp hx with rfl|hx
    · rw [m]; exact Or.inl rfl
    · exact v.maker (own x hx)

#print axioms Shifted.rows
end Polygon
