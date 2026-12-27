import Merge
noncomputable section
namespace Polygon
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {s k : ℕ} {D : Defense s k}

/-- For the pentagon, total edge count suffices. No row quota or prescribed
directions are needed. The play budget is exactly the number of new edges. -/
theorem hierarchy (t : ℕ) (ht : 0 < t) (j : ℕ) (a : Board) (r : Reach D a)
    (f : Sites ι) (h : Good f) (S : Finset ι) (size : S.card = 64*(s+1)*(2^j*t))
    (budget : (a.all.ncard + j*(2^j*t)*(s+1))^2 ≤ t^3) :
    ∃ b g E, Reach D b ∧ Grows s a b (j*(2^j*t)) ∧ Good g ∧ Agrees S f g ∧
      E ⊆ S ×ˢ S ∧ E.card = j*(2^j*t) ∧ Owned b g E := by
  induction j generalizing a f S with
  | zero =>
    rw [zero_mul]
    exact ⟨a,f,∅,r,Grows.zero ..,h,fun _ _ => ⟨rfl,rfl⟩,empty_subset _,rfl,by simp [Owned]⟩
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
    obtain ⟨b,g,E,rb,u,hg,v,sub,ce,own⟩ := ih _ r _ h I ci
      (le_trans (Nat.pow_le_pow_left (by omega) 2) budget)
    have ub := u.size
    obtain ⟨c,l,F,rc,w,hl,z,sub',cf,own'⟩ := ih _ rb _ hg J cj
      (le_trans (Nat.pow_le_pow_left (by omega) 2) budget)
    have wc := w.size
    have old : c.all.ncard^2 ≤ I.card^3 := by
      rw [ci]
      exact (Nat.pow_le_pow_left (by omega) _).trans
        (budget.trans (Nat.pow_le_pow_left large _))
    obtain ⟨d,p,G,rd,y,hp,k',subG,cg,og⟩ := merge rc hl ne sub sub' (own.keep sub ne z w.maker)
      own' (cj.trans ci.symm) (by rwa [ci]) old (q+q) (by rw [ci]; unfold m; exact le_of_eq (by ring))
    rw [union] at subG
    rw [ce,cf] at cg
    refine ⟨d,p,G,rd,(u.trans w rc.fin).trans y rd.fin,hp,?_,subG,cg,og⟩
    intro i hi
    have ii : i ∉ I := fun a => hi (si a)
    have jj : i ∉ J := fun a => hi ((mem_sdiff.mp a).1)
    exact ⟨(v i ii).1.trans ((z i jj).1.trans (k' i ii).1),
      (v i ii).2.trans ((z i jj).2.trans (k' i ii).2)⟩

theorem dense (D : Defense s k) (K : ℕ) :
    ∃ (n : ℕ) (b : Board) (g : Sites (Fin n)) (E : Finset (Edge (Fin n))),
      Reach D b ∧ Good g ∧ K*n < E.card ∧ Owned b g E := by
  let j := K*(64*(s+1))+1
  let c := j*2^j*(s+1)
  let t := c^2+1
  let n := 64*(s+1)*(2^j*t)
  have ht : 0 < t := Nat.succ_pos _
  obtain ⟨f,h⟩ := good_exists (Fin n)
  have budget : (start.all.ncard + j*(2^j*t)*(s+1))^2 ≤ t^3 := by
    rw [show start.all.ncard = 0 by simp [start,Board.all],zero_add,
      show j*(2^j*t)*(s+1) = c*t by unfold c; ring,mul_pow,pow_succ t 2,mul_comm (t^2)]
    exact Nat.mul_le_mul_right _ (show c^2 ≤ t by unfold t; omega)
  obtain ⟨b,g,E,r,_,hg,_,_,card,own⟩ := hierarchy t ht j _ D.start f h univ
    (by rw [card_univ,Fintype.card_fin]) budget
  refine ⟨n,b,g,E,r,hg,?_,own⟩
  rw [card]
  unfold n
  rw [← mul_assoc K]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)

#print axioms dense
end Polygon
