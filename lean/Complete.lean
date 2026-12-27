import Finish
noncomputable section
namespace Polygon
open Finset
open scoped Classical
variable {ι C : Type} [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C]
  {s k F : ℕ} {a b : Board} {D : Defense s k} {f : Sites ι} {V : ι → C → Finset ι}
  {I : Finset ι}

def expenses (s F H : ℕ) := 2*(H*F*s)+1

omit [DecidableEq C] in
theorem collateral (rb : Reach D b) (reg : Regular f) (m : Run s f a b (Fintype.card C*F))
    (good : ∀ i ∈ I, Supply a f V i (width s F (Fintype.card C))) {i : ι} (hi : i ∈ I) :
    ∃ J, J ⊂ I ∧ i ∉ J ∧ I.card ≤ J.card + expenses s F (Fintype.card C) ∧
      ∀ j ∈ J, Supply b f V j (width s F (Fintype.card C)) := by
  let X := (rb.fin.subset (show b.breaker \ a.breaker ⊆ b.all from fun _ h => Or.inr h.1)).toFinset
  have eq : (X : Set P) = b.breaker \ a.breaker := Set.Finite.coe_toFinset _
  have small := m.replies
  rw [← eq,Set.ncard_coe_finset] at small
  let bad (x : P) := I.filter fun j => ∃ y, ∃ v ∈ V j y, line f (j,v) x = 0
  have damage : (X.biUnion bad).card ≤ X.card*2 := by
    apply card_biUnion_le_card_mul
    intro x hx
    have bx : x ∈ b.breaker \ a.breaker := eq ▸ (show x ∈ (X : Set P) from hx)
    have n (j) (hj : j ∈ bad x) : ∃ v, line f (j,v) x = 0 ∧ x ≠ site f (.inr v) := by
      obtain ⟨p,y,v,hv,l⟩ := mem_filter.mp hj
      exact ⟨v,l,fun e => (((good j p y).2 v hv).2.keep m.maker).out reg rb.gp
        (Or.inr (e ▸ bx.1))⟩
    by_cases e : ∃ v, x = site f (.inr v)
    · obtain ⟨v,rfl⟩ := e
      by_contra! g
      obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < (bad (site f (.inr v))).card)
      obtain ⟨u,l,q⟩ := n j hj
      have y := (reg.on_site _ _).mp l
      simp [Incident,left,right] at y
      exact q (by rw [y])
    exact (card_le_card (show bad x ⊆ univ.filter (fun j => ∃ v, line f (j,v) x = 0) from
      fun j hj => mem_filter.mpr ⟨mem_univ _,(n j hj).imp fun _ h => h.1⟩)).trans
        (few_rows reg x (not_exists.mp e))
  let J := I \ insert i (X.biUnion bad)
  have no : i ∉ J := fun h => (mem_sdiff.mp h).2 (mem_insert_self ..)
  refine ⟨J,⟨sdiff_subset,fun h => no (h hi)⟩,no,?_,?_⟩
  · have le : I.card ≤ J.card + (insert i (X.biUnion bad)).card :=
      card_cover fun j hj => by
        by_cases e : j ∈ insert i (X.biUnion bad)
        · exact Or.inr e
        · exact Or.inl (mem_sdiff.mpr ⟨hj,e⟩)
    have u := card_insert_le i (X.biUnion bad)
    unfold expenses; omega
  intro j hj y
  obtain ⟨jI,avoid⟩ := mem_sdiff.mp hj
  refine ⟨(good _ jI y).1,?_⟩
  intro v hv
  obtain ⟨l,q⟩ := (good _ jI y).2 v hv
  refine ⟨m.preserve _ l ?_,q.keep m.maker⟩
  intro x hx e
  apply avoid
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨x,show x ∈ (X : Set P) by rwa [eq],
    mem_filter.mpr ⟨jI,y,v,hv,e⟩⟩)

theorem finish_many (r : Reach D a) (reg : Regular f) (pos : 0 < F)
    (good : ∀ i ∈ I, Supply a f V i (width s F (Fintype.card C))) :
    ∃ (b : Board) (J : Finset ι), Reach D b ∧ a.maker ⊆ b.maker ∧ J ⊆ I ∧
      I.card ≤ J.card * expenses s F (Fintype.card C) ∧ ∀ i ∈ J, Complete b f V i F := by
  induction I using Finset.strongInductionOn generalizing a with
  | _ I ih =>
    by_cases ne : I.Nonempty
    · obtain ⟨i,hi⟩ := ne
      obtain ⟨b,rb,m,h⟩ := finish r reg pos (good _ hi)
      obtain ⟨J,ss,out,bd,p⟩ := collateral rb reg m good hi
      obtain ⟨c,K,rc,mc,sub,e,comp⟩ := ih _ ss rb p
      refine ⟨c,insert i K,rc,m.maker.trans mc,insert_subset hi (sub.trans ss.1),?_,?_⟩
      · rw [card_insert_of_notMem (fun k => out (sub k)),Nat.succ_mul]
        omega
      intro j hj y
      rcases mem_insert.mp hj with rfl|g
      · exact (h y).trans (card_le_card (taken_mono _ _ _ mc))
      · exact comp _ g y
    · exact ⟨a,∅,r,Set.Subset.rfl,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp ne],by simp⟩

variable {δ : Type} [Fintype δ] [DecidableEq δ] [Nonempty δ]
  {d : Catalog ι C δ} {R T : Finset ι}

theorem many_complete (r : Reach D a) (reg : Regular f) (inj : ∀ i ∈ R, Function.Injective (d i))
    (h : Active a f d (stars R) T) (pos : 0 < F)
    (size : maxWt s C*(width s F (Fintype.card C)+s*Fintype.card C)+1 ≤ Fintype.card δ)
    (lot : (T.card * expenses s F (Fintype.card C) + 2*s*T.card)*Fintype.card δ*maxWt s C < R.card) :
    ∃ (b : Board) (J : Finset ι) (V : ι → C → Finset ι), Reach D b ∧ J ⊆ R ∧
      T.card < J.card ∧ (∀ i ∈ J, Complete b f V i F) ∧
      ∀ i y, ∀ v ∈ V i y, ∃ x, d i (y,x) = v := by
  obtain ⟨b,S,rb,_,act,bound⟩ := protected_rows r reg inj h _ size
  let I := loaded R S d (width s F (Fintype.card C))
  have fresh (i : ι) (y : C) (v : ι) (hv : v ∈ cols S d i y) :
      ∃ x, d i (y,x) = v := by
    obtain ⟨z,_,e⟩ := mem_image.mp hv
    exact ⟨_,e⟩
  have supply (i) (hi : i ∈ I) : Supply b f (cols S d) i (width s F (Fintype.card C)) := by
    intro y
    refine ⟨(mem_filter.mp hi).2 y,?_⟩
    intro v hv
    obtain ⟨z,m,eq⟩ := mem_image.mp hv
    obtain ⟨u,rfl⟩ := mem_filter.mp m
    obtain ⟨l,p⟩ := act z u v (eq ▸ options_mem d z y)
    exact ⟨l,p.resolve_left (notMem_empty _)⟩
  obtain ⟨c,J,rc,_,sub,e,k⟩ := finish_many rb reg pos supply
  refine ⟨c,J,_,rc,sub.trans (filter_subset ..),?_,k,fresh⟩
  by_contra! bad
  have w := e.trans (Nat.mul_le_mul_right _ bad)
  exact lot.not_ge (bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.add_le_add_right w _))))

#print axioms many_complete
end Polygon
