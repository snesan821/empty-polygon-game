import Branches
noncomputable section
namespace Polygon
open Finset Filter Topology
variable {C : Type} [Fintype C] [Nonempty C] {s k : ℕ}

/-- After replies, a single vertex has an empty quadrilateral in every
one of finitely many open cones. The cone origins move with that vertex. -/
theorem directions (D : Defense s k) (Q : C → P → P → Prop)
    (ray : ∀ c, OpenRay (Q c)) (pos : C → P) (nz : ∀ c, (pos c).1 ≠ 0)
    (withinQ : ∀ c, Q c 0 (pos c)) :
    ∃ d p, Reach D d ∧ ∀ y, ∃ u v z,
      Branch d p u v z ∧ Q y p u ∧ Q y p v ∧ Q y p z := by
  classical
  obtain ⟨ι,inst,a,f,J,T,V,r,reg,lt,complete,h⟩ :=
    catalog D Q pos nz (fun y => (ray y).nearby _ _ (withinQ y))
  let U := fun i y => taken a f i (V i y)
  let E := (J ×ˢ T).filter fun e => ∃ y, e.2 ∈ U e.1 y
  have mem (i) (hi : i ∈ J) (y) (j) (hj : j ∈ U i y) : (i,j) ∈ E :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hi,(h _ hi y j (mem_filter.mp hj).1).1⟩,y,hj⟩
  have fixed (e) (he : e ∈ E) : Fixed a f e := by
    obtain ⟨_,y,t⟩ := mem_filter.mp he; exact (mem_filter.mp t).2
  choose! b hb v using (show ∀ e ∈ E, ∃ w ∈ a.maker, Between f e w from
    fun e he => (fixed e he).2)
  have z (e) (he : e ∈ E) : mid f e ∈ a.maker ∧ b e ∈ a.maker ∧ Between f e (b e) :=
    ⟨(fixed e he).1,hb _ he,v _ he⟩
  have near : ∀ᶠ g in 𝓝 (site f), ∀ i ∈ J, ∀ y, ∀ j ∈ U i y, Facing (Q y) f b g (i,j) :=
    J.finite_toSet.eventually_all.mpr fun i hi => eventually_all.mpr fun y =>
      (U i y).finite_toSet.eventually_all.mpr fun j hj =>
        face (ray y) reg (v _ (mem _ hi y _ hj)) (h i hi y j (mem_filter.mp hj).1).2
  obtain ⟨p,nb⟩ := lift_inside near reg r z
  let I : Finset (Node ι) := (J.image Sum.inl) ∪ (T.image Sum.inr)
  have size : I.card ≤ J.card + J.card :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le (card_image_le.trans lt.le))
  have inc (e) (he : e ∈ E) (i) (hi : Incident i e) : i ∈ I := by
    obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp he).1
    rcases hi with rfl|rfl
    · exact mem_union.mpr (Or.inl (mem_image_of_mem _ l))
    exact mem_union.mpr (Or.inr (mem_image_of_mem _ r))
  obtain ⟨d,g,rd,u,⟨l,w⟩,_,play⟩ := realize I r p _ nb
  have small := (ruined_bound rd u l play inc).trans
    ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right s size)).trans
      (show 2*((J.card+J.card)*s) ≤ 4*s*J.card by exact le_of_eq (by ring)))
  obtain ⟨i,hi,good⟩ := survivor (lt_of_le_of_lt (Nat.zero_le _) lt) small (U := U) complete
  refine ⟨d,g (.inl i),rd,fun y => ?_⟩
  obtain ⟨j,hj,ok⟩ := good y
  have he := mem i hi y j hj
  exact branch l play he ok (fixed _ he).1 (hb _ he) (inc _ he _ (Or.inl rfl))
    (inc _ he _ (Or.inr rfl)) (w i hi y j hj)

#print axioms directions
end Polygon
