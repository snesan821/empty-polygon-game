import Thin
noncomputable section
namespace Polygon
open Filter Topology Set

variable {ι : Type} {f : Sites ι} {b : Edge ι → P} {e j : Edge ι} {u v w : Node ι}
def Ends (e : Edge ι) (u v : Node ι) :=
  (u = left e ∧ v = right e) ∨ (u = right e ∧ v = left e)

theorem ends_of {e : Edge ι} (h : Incident u e) : ∃ v, Ends e u v := by
  rcases h with m|m
  · exact ⟨_,Or.inl ⟨m,rfl⟩⟩
  · exact ⟨_,Or.inr ⟨m,rfl⟩⟩

theorem Ends.ne (h : Ends e u v) : u ≠ v := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact lr_ne _
  · exact (lr_ne _).symm

theorem Ends.other (h : Ends e u v) (k : Ends j u w) (ne : e ≠ j) : v ≠ w := by
  rintro rfl
  unfold Ends at *
  simp only [left,right] at h k
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases k with ⟨i,l⟩|⟨i,l⟩ <;> simp at i l
  · exact ne (Prod.ext i l)
  · exact ne (Prod.ext l i)

/-- If a line separates the two rays at zero lift, it still separates all
three noncommon vertices. State the sign test without choosing a winding. -/
theorem internal_side {l r a q : P} (y : turn l r a = 0)
    {m : ℝ} (la : m*l.1 < m*a.1) (ar : m*a.1 < m*r.1) (n : turn l q r ≠ 0) :
    0 < turn l q r * turn l q a := by
  apply pos_of_mul_pos_left _ (sub_pos.mpr (la.trans ar)).le
  have eq : turn l q a * (r.1-l.1) = turn l q r * (a.1-l.1) := by
    unfold turn at *
    linear_combination (q.1-l.1)*y
  have k := mul_pos (mul_self_pos.mpr n) (sub_pos.mpr la)
  linarith only [k,congrArg (fun z => m*turn l q r*z) eq]

theorem internal_back {l r a q : P} (y : turn l r a = 0)
    {m : ℝ} (la : m*l.1 < m*a.1) (ar : m*a.1 < m*r.1) (n : turn r q l ≠ 0) :
    0 < turn r q l * turn r q a := by
  apply pos_of_mul_pos_left _ (sub_pos.mpr (la.trans ar)).le
  have eq : turn r q a * (r.1-l.1) = turn r q l * (r.1-a.1) := by
    unfold turn at *
    linear_combination (q.1-r.1)*y
  have k := mul_pos (mul_self_pos.mpr n) (sub_pos.mpr ar)
  linarith only [k,congrArg (fun z => m*turn r q l*z) eq]

theorem arm [Fintype ι] (reg : Regular f) (bt : Between f e (b e)) (h : Ends e u v)
    {q : P} (n : turn (site f u) q (site f v) ≠ 0) :
    ∀ᶠ p : Sites ι × P in 𝓝 (site f,q), ∀ a ∈ shape f b p.1 e, a = p.1 u ∨
      0 < turn (p.1 u) p.2 (p.1 v) * turn (p.1 u) p.2 a := by
  have z (a : P) (l : line f e a = 0) (x : along f e (Lp f e) < along f e a) (y : along f e a < along f e (Rp f e)) :
      ∀ᶠ p : Sites ι × P in 𝓝 (site f,q),
        0 < turn (p.1 u) p.2 (p.1 v) * turn (p.1 u) p.2 a := by
    apply strict (by unfold turn; fun_prop)
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact internal_side l x y n
    · exact internal_back l x y n
  have s : ∀ᶠ p : Sites ι × P in 𝓝 (site f,q),
      0 < turn (p.1 u) p.2 (p.1 v) * turn (p.1 u) p.2 (p.1 v) := by
    apply strict (by unfold turn; fun_prop)
    exact mul_self_pos.mpr n
  have lt := reg.mid_lt e
  filter_upwards [z _ (line_mid ..) lt.1 lt.2,z _ bt.1 (lt.1.trans bt.2.1) bt.2.2,s]
    with p m d k
  rintro a (i|i|i|i)
  · rw [i]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr k
  · rw [i]; exact Or.inr m
  · rw [i]; exact Or.inr d
  · change a = p.1 (right e) at i; rw [i]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inr k
    · exact Or.inl rfl

theorem Cage.sign {S : Set P} {a q x : P} {z : ℝ} (h : Cage S x)
    (m : ∀ y ∈ S, y = a ∨ 0 < z * turn a q y) (nz : turn a q x ≠ 0) :
    0 < z → 0 < turn a q x := by
  intro p
  apply lt_of_le_of_ne _ (Ne.symm nz)
  apply h a q
  intro y hy
  rcases m _ hy with e|e
  · rw [e]; simp [turn]
  · exact (pos_of_mul_pos_right e p.le).le

theorem Cage.forces {S : Set P} {a q x : P} {z : ℝ} (h : Cage S x)
    (m : ∀ y ∈ S, y = a ∨ 0 < z * turn a q y) (nz : turn a q x ≠ 0) (p : z ≠ 0) :
    0 < z * turn a q x := by
  rcases lt_or_gt_of_ne p with v|v
  · have k : turn a q x ≤ 0 := by
      apply h.upper
      intro y hy
      rcases m _ hy with e|e
      · rw [e]; simp [turn]
      · exact (neg_of_mul_pos_right e v.le).le
    exact mul_pos_of_neg_of_neg v (lt_of_le_of_ne k nz)
  · exact mul_pos v (h.sign m nz v)

theorem incident [Fintype ι] (reg : Regular f)
    (be : Between f e (b e)) (bj : Between f j (b j))
    (ne : e ≠ j) (i : Incident u e) (k : Incident u j) :
    ∀ᶠ g in 𝓝 (site f), ∀ x, x ≠ g u → Cage (shape f b g e) x →
      Cage (shape f b g j) x → False := by
  obtain ⟨v,h⟩ := ends_of i
  obtain ⟨w,l⟩ := ends_of k
  let q := halfway (site f v) (site f w)
  have nz := reg.gp _ _ _ h.ne l.ne (h.other l ne)
  have a : turn (site f u) q (site f v) ≠ 0 := by
    intro m; apply nz; unfold q halfway turn at *; dsimp at m; linarith
  have d : turn (site f u) q (site f w) = -turn (site f u) q (site f v) := by
    unfold q halfway turn; dsimp; ring
  have opp : ∀ᶠ p : Sites ι × P in 𝓝 (site f,q),
      0 < -(turn (p.1 u) p.2 (p.1 v) * turn (p.1 u) p.2 (p.1 w)) := by
    apply strict (by unfold turn; fun_prop)
    simp only [d,mul_neg,neg_neg]; exact mul_self_pos.mpr a
  have b' := arm reg bj l (q := q) (by rw [d]; exact neg_ne_zero.mpr a)
  have all := (arm reg be h a).and (b'.and opp)
  rw [Filter.Eventually,nhds_prod_eq] at all
  obtain ⟨U,hu,V,hv,sub⟩ := mem_prod_iff.mp all
  filter_upwards [hu] with g hg x nx ce cj
  obtain ⟨r,off,hr⟩ := pick_generic (generic_off (g u) x (Ne.symm nx))
    (show ∀ᶠ r in 𝓝 q, r ∈ V from hv)
  obtain ⟨p,t,n⟩ := sub (a := (g,r)) ⟨hg,hr⟩
  have on : turn (g u) r x ≠ 0 := by rw [turn_alt]; exact neg_ne_zero.mpr off
  have neg := neg_pos.mp n
  have m := ce.forces p on (left_ne_zero_of_mul neg.ne)
  have y := cj.forces t on (right_ne_zero_of_mul neg.ne)
  have w' := mul_pos m y
  rw [mul_mul_mul_comm] at w'
  exact (mul_neg_of_neg_of_pos neg (mul_self_pos.mpr on)).not_gt w'

#print axioms incident
end Polygon
