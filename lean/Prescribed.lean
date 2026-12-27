import Colored
import Secure
noncomputable section
namespace Polygon
open Finset Filter Topology
variable {ι : Type} [Fintype ι] {s k : ℕ} {D : Defense s k}
  {a : Board} {f : Sites ι} {Z : Sites ι → Prop}

theorem start_near (p : Sites ι) (h : ∀ᶠ g in 𝓝 p, Z g)
    (sep : ∀ a, (Lp p a).1 ≠ (Rp p a).1) : ∃ f, RoomFor Z f := by
  have u : ∀ᶠ g in 𝓝 p, ∀ a, (Lp g a).1 ≠ (Rp g a).1 := by
    refine eventually_all.mpr fun a => ?_
    exact (isClosed_eq (planar_site (left a)).1.1 (planar_site (right a)).1.1).isOpen_compl.eventually_mem
      (sep a)
  obtain ⟨f,e,v,w⟩ := pick_generic generic_sites (u.eventually_nhds.and h.eventually_nhds)
  exact ⟨f,e v,w⟩

theorem reopen (r : Reach D a) (h : RoomFor Z f) :
    ∃ g : Sites ι, Regular g ∧ Z g ∧ ∀ e, mid f e ∈ a.maker → Available a g e := by
  have u : ∀ᶠ t in residual P, ∀ e, ∀ x ∈ a.all, line (pivot f t) e x = 0 → x = mid f e :=
    eventually_all.mpr fun e => r.fin.eventually_all.mpr fun x _ => pivot_free f e x
  have ct : Continuous (pivot f) := by
    apply continuous_pi
    rintro (i|j) <;> simp only [pivot,Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  obtain ⟨t,q,g⟩ := pick_generic u (h.keep ct (by funext i; cases i <;> simp [pivot]))
  refine ⟨_,g.1.reg,g.2.self_of_nhds,fun e he => ?_⟩
  unfold Available
  rw [pivot_mid]
  exact ⟨he,q e⟩

variable {γ Λ β : Type} [Fintype γ] [Fintype Λ] [Fintype β]
def Directions (Q : γ → P → P → Prop) (f : Sites (Row β γ)) :=
  ∀ e, Q e.2.2 (Lp f e) (Rp f e)

theorem prescribed (D : Defense s k) (col : Λ → γ) (K : ℕ)
    (cap : Fintype.card Λ + K ≤ Fintype.card γ)
    (Q : γ → P → P → Prop) (pos : γ → P) (nz : ∀ y, (pos y).1 ≠ 0)
    (cones : ∀ y, ∀ᶠ p : P × P in 𝓝 ((0 : P),pos y), Q y p.1 p.2) :
    ∃ (n : ℕ) (a : Board) (g : Sites (Row (Fin n) γ)) (R : Finset (Row (Fin n) γ))
      (d : Row (Fin n) γ → Λ → Row (Fin n) γ), 0 < n ∧ K*n ≤ R.card ∧
      Reach D a ∧ Regular g ∧ Directions Q g ∧
      (∀ i ∈ R, Function.Injective (d i)) ∧
      (∀ i ∈ R, ∀ x, (d i x).2 = col x) ∧
      (∀ i ∈ R, ∀ x, Available a g (i,d i x)) := by
  classical
  let j := target γ Λ*(64*(s+1))
  let c := j*2^j*(s+1)
  let t := c^2+1
  let n := 64*(s+1)*(2^j*t)
  have ht : 0 < t := Nat.succ_pos _
  have hn : 0 < n := by unfold n; positivity
  let p : Sites (Row (Fin n) γ) := Sum.elim (fun _ => 0) (fun i => (1/2:ℝ) • pos i.2)
  have l (e) : Lp p e = 0 := by simp [Lp,p,site,left]
  have w (e) : Rp p e = pos e.2.2 := by simp [Rp,p,site,right,smul_smul]
  have close : ∀ᶠ g in 𝓝 p, Directions Q g := by
    unfold Directions
    refine eventually_all.mpr fun e => ?_
    have ct : Continuous (fun g : Sites (Row (Fin n) γ) => (Lp g e,Rp g e)) :=
      (planar_site (left e)).cont.prodMk (planar_site (right e)).cont
    have u := ct.tendsto p
    rw [l,w] at u
    exact u.eventually (cones _)
  obtain ⟨f,h⟩ := start_near p close (fun e => by rw [l,w]; exact Ne.symm (nz _))
  have budget : (start.all.ncard + j*(2^j*t)*(s+1))^2 ≤ t^3 := by
    rw [show start.all.ncard = 0 by simp [start,Board.all],zero_add,
      show j*(2^j*t)*(s+1) = c*t by unfold c; ring,mul_pow,pow_succ t 2,mul_comm (t^2)]
    exact Nat.mul_le_mul_right _ (show c^2 ≤ t by unfold t; omega)
  obtain ⟨a,g,E,r,_,hg,_,v,card⟩ := colored_tree col t ht j _ D.start f h univ
    (by rw [card_univ,Fintype.card_fin]) budget
  have enough : target γ Λ*(univ : Finset (Fin n)).card ≤ E.card := by
    apply le_trans _ card
    apply le_min le_rfl
    rw [card_univ,Fintype.card_fin]
    unfold n j; exact le_of_eq (by ring)
  obtain ⟨d,u⟩ := complete_rows v
  obtain ⟨z,reg,q,op⟩ := reopen r hg
  refine ⟨n,a,z,_,d,hn,?_,r,reg,q,u.distinct,u.label,fun i hi x => op _ (u.played _ hi x)⟩
  have y := rich_count v.valid enough
  rw [card_univ,Fintype.card_fin] at y
  have bd := Nat.mul_le_mul_right n cap
  rw [add_mul] at bd
  omega

#print axioms prescribed
end Polygon
