import Quota
noncomputable section
namespace Polygon
open Finset
variable {β γ Λ : Type} [Fintype γ] [Fintype Λ] [DecidableEq γ] [DecidableEq β] [DecidableEq Λ]
  {col : Λ → γ} {I J : Finset β} {T U : Finset (Claim β γ Λ)}
  {a : Board} {f : Sites (Row β γ)}

def target (γ Λ : Type) [Fintype γ] [Fintype Λ] := (Fintype.card γ - 1)*Fintype.card Λ

omit [Fintype Λ] in
theorem count_keys (v : Valid col I T) :
    T.card = (T.image key).card := (card_image_of_injOn v.slots).symm

theorem not_deficient (v : Valid col I T) (h : ∀ x, (Missing I T x).card < I.card) :
    target γ Λ * I.card ≤ T.card := by
  let R := fun x => Missing I T x ×ˢ ({x} : Finset Λ)
  have bound : (univ.biUnion R).card ≤ Fintype.card Λ * I.card := by
    rw [← card_univ]
    apply card_biUnion_le_card_mul
    intro x _
    simpa [R] using (h x).le
  have cover : ((rows I : Finset (Row β γ)) ×ˢ (univ : Finset Λ)).card ≤
      (T.image key).card + (univ.biUnion R).card := by
    apply card_cover
    rintro ⟨i,x⟩ m
    by_cases e : (i,x) ∈ T.image key
    · exact Or.inl e
    exact Or.inr (mem_biUnion.mpr ⟨x,mem_univ _,
      mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp m).1,e⟩,mem_singleton_self x⟩⟩)
  rw [← count_keys v,card_product,rows,card_product,card_univ,card_univ] at cover
  unfold target
  rw [Nat.sub_mul,one_mul,Nat.sub_mul,Nat.sub_le_iff_le_add]
  nlinarith only [cover,bound]

def rich (I : Finset β) (T : Finset (Claim β γ Λ)) :=
  (rows I).filter fun i => ∀ x, (i,x) ∈ T.image key

theorem rich_count (v : Valid col I T) (enough : target γ Λ * I.card ≤ T.card) :
    Fintype.card γ * I.card ≤ (rich I T).card + Fintype.card Λ * I.card := by
  let K := (rows I : Finset (Row β γ)) ×ˢ (univ : Finset Λ)
  let W := K \ (T.image key)
  have sub : T.image key ⊆ K := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_product.mpr ⟨(v.member p hp).1,mem_univ _⟩
  have count : W.card + T.card = I.card * Fintype.card γ * Fintype.card Λ := by
    unfold W
    rw [count_keys v,card_sdiff_add_card_eq_card sub]
    simp [K,rows]
  have cover : (rows I : Finset (Row β γ)).card ≤ (rich I T).card + (W.image Prod.fst).card := by
    apply card_cover
    intro i hi
    by_cases e : ∀ x, (i,x) ∈ T.image key
    · exact Or.inl (mem_filter.mpr ⟨hi,e⟩)
    obtain ⟨x,hx⟩ := not_forall.mp e
    exact Or.inr (mem_image.mpr ⟨(i,x),mem_sdiff.mpr
      ⟨mem_product.mpr ⟨hi,mem_univ _⟩,hx⟩,rfl⟩)
  rw [rows,card_product,card_univ] at cover
  have z := card_image_le (f := Prod.fst) (s := W)
  unfold target at enough
  rw [Nat.sub_mul,one_mul,Nat.sub_mul,Nat.sub_le_iff_le_add] at enough
  nlinarith only [count,cover,z,enough]

structure Requests (col : Λ → γ) (I : Finset β) (a : Board) (f : Sites (Row β γ))
    (T : Finset (Claim β γ Λ)) : Prop where
  valid : Valid col I T
  has : Has a f T

def Deficient (I : Finset β) (T : Finset (Claim β γ Λ)) :=
  ∃ x, I.card ≤ (Missing I T x).card

open Filter Topology
def RoomFor {ι : Type} [Fintype ι] (Z : Sites ι → Prop) (f : Sites ι) :=
  Good f ∧ ∀ᶠ g in 𝓝 f, Z g

theorem RoomFor.keep {ι : Type} [Fintype ι] {Z : Sites ι → Prop} {f : Sites ι}
    (h : RoomFor Z f) {u : P → Sites ι} (ct : Continuous u) (e : u 0 = f) :
    ∀ᶠ t in 𝓝 (0 : P), RoomFor Z (u t) := by
  have m := ct.tendsto 0
  rw [e] at m
  exact (h.1.keep ct e).and (m.eventually h.2.eventually_nhds)

variable {Z : Sites (Row β γ) → Prop} [Fintype β] {s k : ℕ} {D : Defense s k}
omit [Fintype Λ] in
theorem quota_join (r : Reach D a) (h : RoomFor Z f) (ne : Disjoint I J)
    (v : Requests col I a f T) (w : Requests col J a f U) (deficit : Deficient I T)
    (eq : J.card = I.card) (big : 2 ≤ I.card) (old : a.all.ncard^2 ≤ I.card^3)
    (n : ℕ) (few : 32*(n*(s+1)) ≤ I.card) :
    ∃ d g V, Reach D d ∧ Grows s a d n ∧ RoomFor Z g ∧ Agrees (rows (I ∪ J)) f g ∧
      Requests col (I ∪ J) d g V ∧ V.card = T.card+U.card+n := by
  obtain ⟨x,d⟩ := deficit
  obtain ⟨R,m,cr⟩ := exists_subset_card_eq d
  let C := columns J (col x)
  have cc : C.card = R.card := by simp [C,columns,eq,cr]
  let O := r.fin.toFinset
  have eqO : (O : Set P) = a.all := Set.Finite.coe_toFinset _
  have sh := (h.1.reg.grid.subset (subset_univ (R ×ˢ C))).shift (O := O)
    (by rw [eqO]; exact r.gp)
  have keep := h.keep (move_cont f (rows I)) (by funext i; cases i <;> simp [moveBlock])
  obtain ⟨t,g,l⟩ := pick_generic sh keep
  obtain ⟨b,F,rb,u,sub,card,inj,own⟩ := g.rows cc (by rwa [cr])
    (by rw [← Set.ncard_eq_toFinset_card _ r.fin,cr]; exact old) r eqO.symm n (by rwa [cr])
  have own' : Owned b (moveBlock f (rows I) t) F := by
    intro e he
    obtain ⟨i,j⟩ := mem_product.mp (sub he)
    have a : e ∈ (rows I : Finset (Row β γ)) ×ˢ rows J := mem_product.mpr
      ⟨(mem_filter.mp (m i)).1,mem_product.mpr ⟨(mem_product.mp j).1,mem_univ _⟩⟩
    rw [shift_in (rows_ne ne) a]; exact own _ he
  have ht : Has b (moveBlock f (rows I) t) T :=
    fun p hp => u.maker (v.valid.translate v.has t p hp)
  have hu := w.valid.preserve w.has u.maker ne.symm (shift_out f (rows I) t)
  obtain ⟨V,z,y,c⟩ := v.valid.fill w.valid ne m sub inj ht hu own'
  refine ⟨b,_,V,rb,u,l,?_,⟨z,y⟩,by rwa [card] at c⟩
  intro i hi
  exact shift_out f (rows I) t i (fun a => hi
    (product_subset_product (subset_union_left ..) Subset.rfl a))

#print axioms quota_join
end Polygon
