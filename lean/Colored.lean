import Rows
noncomputable section
namespace Polygon
open Finset
variable {β γ Λ : Type} [Fintype γ] [Fintype Λ] [DecidableEq γ] [DecidableEq β] [DecidableEq Λ]
  {col : Λ → γ} {I J : Finset β} {T U : Finset (Claim β γ Λ)}
  {a : Board} {f : Sites (Row β γ)} [Fintype β] {s k : ℕ} {D : Defense s k}

variable {Z : Sites (Row β γ) → Prop}

theorem combine (r : Reach D a) (h : RoomFor Z f) (ne : Disjoint I J)
    (v : Requests col I a f T) (w : Requests col J a f U)
    (eq : J.card = I.card) (big : 2 ≤ I.card) (old : a.all.ncard^2 ≤ I.card^3)
    (n : ℕ) (few : 32*(n*(s+1)) ≤ I.card) :
    ∃ d g V, Reach D d ∧ Grows s a d n ∧ RoomFor Z g ∧ Agrees (rows (I ∪ J)) f g ∧
      Requests col (I ∪ J) d g V ∧
      min (target γ Λ*(I ∪ J).card) (T.card+U.card+n) ≤ V.card := by
  by_cases m : Deficient I T
  · obtain ⟨d,g,V,rd,u,l,o,hv,card⟩ := quota_join r h ne v w m eq big old n few
    exact ⟨d,g,V,rd,u,l,o,hv,(min_le_right ..).trans_eq card.symm⟩
  by_cases z : Deficient J U
  · obtain ⟨d,g,V,rd,u,l,o,hv,card⟩ := quota_join r h ne.symm w v z eq.symm
      (by rwa [eq]) (by rwa [eq]) n (by rwa [eq])
    rw [union_comm J I] at o hv
    rw [add_comm U.card] at card
    exact ⟨d,g,V,rd,u,l,o,hv,(min_le_right ..).trans_eq card.symm⟩
  obtain ⟨u,c⟩ := v.valid.union w.valid ne
  have b := not_deficient v.valid (fun x => lt_of_not_ge fun e => m ⟨x,e⟩)
  have b' := not_deficient w.valid (fun x => lt_of_not_ge fun e => z ⟨x,e⟩)
  refine ⟨a,f,T ∪ U,r,⟨Set.Subset.rfl,Set.Subset.rfl,by simp,by simp⟩,h,fun _ _ => ⟨rfl,rfl⟩,
    ⟨u,fun p hp => (mem_union.mp hp).elim (v.has p) (w.has p)⟩,(min_le_left ..).trans ?_⟩
  rw [card_union_of_disjoint ne,mul_add,c]; exact Nat.add_le_add b b'

theorem colored_tree (col : Λ → γ) (t : ℕ) (ht : 0 < t) (j : ℕ) (a : Board) (r : Reach D a)
    (f : Sites (Row β γ)) (h : RoomFor Z f) (S : Finset β) (size : S.card = 64*(s+1)*(2^j*t))
    (budget : (a.all.ncard + j*(2^j*t)*(s+1))^2 ≤ t^3) :
    ∃ b g E, Reach D b ∧ Grows s a b (j*(2^j*t)) ∧ RoomFor Z g ∧ Agrees (rows S) f g ∧
      Requests col S b g E ∧ min (target γ Λ*S.card) (j*(2^j*t)) ≤ E.card := by
  induction j generalizing a f S with
  | zero =>
    rw [zero_mul]
    exact ⟨a,f,∅,r,Grows.zero ..,h,fun _ _ => ⟨rfl,rfl⟩,
      ⟨⟨by simp,by simp,by simp⟩,by simp [Has]⟩,by simp⟩
  | succ j ih =>
    let q := 2^j*t
    have pq : t ≤ q := Nat.le_mul_of_pos_left t (by positivity)
    have eq : 2^(j+1)*t = q+q := by unfold q; ring
    rw [eq] at size budget ⊢
    have sum : (j+1)*(q+q) = j*q+j*q+(q+q) := by ring
    rw [sum] at budget ⊢
    rw [mul_add] at size
    let m := 64*(s+1)*q
    have card : S.card = m+m := size
    obtain ⟨I,si,ci⟩ := exists_subset_card_eq (show m ≤ S.card by omega)
    let J := S \ I
    have cj : J.card = m := by
      rw [show J = S \ I from rfl,card_sdiff_of_subset si,ci,card]; omega
    have ne : Disjoint I J := disjoint_sdiff
    have union : I ∪ J = S := union_sdiff_of_subset si
    have large : t ≤ m := Nat.le_trans pq (Nat.le_mul_of_pos_left q (by omega))
    have big : 2 ≤ m := by
      have := Nat.le_mul_of_pos_right (64*(s+1)) (show 0 < q by omega)
      unfold m; omega
    rw [add_mul,add_mul (j*q)] at budget
    unfold q at budget
    obtain ⟨b,g,E,rb,u,hg,v,re,ce⟩ := ih _ r _ h I ci
      (le_trans (Nat.pow_le_pow_left (by omega) 2) budget)
    have ub := u.size
    obtain ⟨c,l,F,rc,w,hl,z,rf,cf⟩ := ih _ rb _ hg J cj
      (le_trans (Nat.pow_le_pow_left (by omega) 2) budget)
    have wc := w.size
    have old : c.all.ncard^2 ≤ I.card^3 := by
      rw [ci]
      exact (Nat.pow_le_pow_left (by omega) _).trans
        (budget.trans (Nat.pow_le_pow_left large _))
    obtain ⟨d,p,G,rd,y,hp,k',rg,cg⟩ := combine rc hl ne
      ⟨re.valid,re.valid.preserve re.has w.maker ne z⟩ rf (cj.trans ci.symm) (by rwa [ci]) old
      (q+q) (by rw [ci]; unfold m; exact le_of_eq (by ring))
    rw [union] at k' rg cg
    refine ⟨d,p,G,rd,(u.trans w rc.fin).trans y rd.fin,hp,?_,rg,?_⟩
    · intro i hi
      have ii : i ∉ rows I := fun x => hi (product_subset_product si Subset.rfl x)
      have jj : i ∉ rows J := fun x => hi (product_subset_product sdiff_subset Subset.rfl x)
      exact ⟨(v i ii).1.trans ((z i jj).1.trans (k' i hi).1),
        (v i ii).2.trans ((z i jj).2.trans (k' i hi).2)⟩
    · rw [ci] at ce
      rw [cj] at cf
      rw [card,mul_add] at cg ⊢
      unfold q
      omega

/-- A full row specifies a different right site for every slot. -/
structure CompleteRows {β γ Λ : Type} [Fintype γ] [Fintype Λ] (col : Λ → γ)
    (a : Board) (f : Sites (Row β γ)) (R : Finset (Row β γ)) (d : Row β γ → Λ → Row β γ) : Prop where
  distinct : ∀ i ∈ R, Function.Injective (d i)
  label : ∀ i ∈ R, ∀ x, (d i x).2 = col x
  played : ∀ i ∈ R, ∀ x, mid f (i,d i x) ∈ a.maker

omit [Fintype β] in
theorem complete_rows (v : Requests col I a f T) :
    ∃ d, CompleteRows col a f (rich I T) d := by
  have h (i) (hi : i ∈ rich I T) (x : Λ) :
      ∃ j : Row β γ, ((i,j),x) ∈ T := by
    obtain ⟨⟨⟨a,b⟩,l⟩,m,e⟩ := mem_image.mp ((mem_filter.mp hi).2 x)
    change (a,l) = (i,x) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨_,m⟩
  choose! d hd using h
  refine ⟨d,?_,?_,?_⟩
  · intro i hi x y e
    exact congrArg Prod.snd (v.valid.edges (hd i hi x) (hd i hi y) (Prod.ext rfl e))
  · intro i hi x
    exact mem_singleton.mp (mem_product.mp (v.valid.member _ (hd i hi x)).2).2
  · intro i hi x
    exact v.has _ (hd i hi x)

#print axioms colored_tree
end Polygon
