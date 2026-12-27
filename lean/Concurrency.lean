import Generic
noncomputable section
namespace Polygon
open Set Filter Topology

def wedge (a b c d : P) := (b.1-a.1)*(d.2-c.2)-(b.2-a.2)*(d.1-c.1)
def meet (a b c d e f : P) :=
  wedge a b c d * turn e f c + wedge c d e f * turn a b c

theorem meet_at (a b c d e f x : P) :
    meet a b c d e f = wedge a b c d * turn e f x + wedge c d e f * turn a b x +
      wedge e f a b * turn c d x := by
  unfold meet wedge turn; ring

theorem concurrent {a b c d e f x : P}
    (u : turn a b x = 0) (v : turn c d x = 0) (w : turn e f x = 0) :
    meet a b c d e f = 0 := by rw [meet_at _ _ _ _ _ _ x,u,v,w]; ring

theorem col_trans {a b x y : P} (ne : a ≠ b)
    (u : turn a b x = 0) (v : turn a b y = 0) : turn a x y = 0 := by
  unfold turn at *
  by_cases e : b.1-a.1 = 0
  · have h : b.2-a.2 ≠ 0 :=
      fun f => ne (Prod.ext (sub_eq_zero.mp e).symm (sub_eq_zero.mp f).symm)
    apply mul_left_cancel₀ h
    linear_combination (x.2-a.2)*v - (y.2-a.2)*u
  · apply mul_left_cancel₀ e
    linear_combination (x.1-a.1)*v - (y.1-a.1)*u

theorem col_pair {a b x y : P} (ne : a ≠ b)
    (u : turn a b x = 0) (v : turn a b y = 0) : turn x y a = 0 := by
  rw [rotate]; exact col_trans ne u v

theorem Planar.wedge_poly {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {a b c d : E → P} (u : Planar a) (v : Planar b) (w : Planar c) (z : Planar d) :
    Poly (fun t => wedge (a t) (b t) (c t) (d t)) :=
  ((v.1.sub u.1).mul (z.2.sub w.2)).sub ((v.2.sub u.2).mul (z.1.sub w.1))

theorem Planar.meet_poly {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {a b c d e f : E → P} (u : Planar a) (v : Planar b) (w : Planar c) (z : Planar d)
    (i : Planar e) (j : Planar f) :
    Poly (fun t => meet (a t) (b t) (c t) (d t) (e t) (f t)) :=
  ((u.wedge_poly v w z).mul (i.orient j w)).add ((w.wedge_poly z i j).mul (u.orient v w))

-- Evaluate the identity twice with the first translated cell on pq.
-- If the second line is transverse, the third line must pass through q
-- both times, which puts r on pq.
theorem translation_test (p q r x y z : P) (h : turn p q r ≠ 0) :
    ∀ᶠ t in residual P, ∀ N, turn p (x+t) N = 0 → turn q (y+t) N = 0 →
      turn r (z+t) N = 0 → wedge p q (x+t) (y+t) = 0 := by
  have poly := (Planar.const p).meet_poly ((Planar.const x).add Planar.id)
    (Planar.const q) ((Planar.const y).add Planar.id) (Planar.const r)
    ((Planar.const z).add Planar.id)
  filter_upwards [poly.generic] with t g N u v w
  have all := g (concurrent u v w)
  have eq : wedge p q (x+t) (y+t) = wedge p q x y := by
    unfold wedge; simp
  rw [eq]
  by_contra ne
  have a := all (q-x)
  have b := all (q+q-p-x)
  have first : turn r (z+(q-x)) q = 0 := by
    apply (mul_eq_zero.mp (show wedge p q x y * turn r (z+(q-x)) q = 0 from ?_)).resolve_left ne
    rw [add_sub_cancel] at a
    have k : wedge p q q (y+(q-x)) = wedge p q x y := by unfold wedge; simp; ring
    unfold meet at a
    rw [k,show turn p q q = 0 by unfold turn; ring,mul_zero,add_zero] at a
    exact a
  have second : turn r (z+(q+q-p-x)) q = 0 := by
    have k : wedge p (x+(q+q-p-x)) q (y+(q+q-p-x)) = 2*wedge p q x y := by
      unfold wedge; simp; ring
    have m : turn p (x+(q+q-p-x)) q = 0 := by unfold turn; simp; ring
    unfold meet at b
    rw [k,m,mul_zero,add_zero] at b
    exact (mul_eq_zero.mp b).resolve_left (mul_ne_zero two_ne_zero ne)
  apply h
  unfold turn at *
  simp only [Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub] at first second
  linear_combination first - second

theorem shifted_off (x a b : P) (ne : a ≠ b) :
    ∀ᶠ t in residual P, turn a b (x+t) ≠ 0 := by
  filter_upwards [((Planar.const a).orient (Planar.const b)
    ((Planar.const x).add Planar.id)).generic] with t g h
  obtain ⟨u,hu⟩ := pick_generic (x := x) (generic_off a b ne) (Eventually.of_forall fun _ => True.intro)
  exact hu.1 (by simpa using g h (u-x))

theorem shifted_pair (p x y : P) (ne : x ≠ y) :
    ∀ᶠ t in residual P, turn (x+t) (y+t) p ≠ 0 := by
  filter_upwards [(((Planar.const x).add Planar.id).orient
    ((Planar.const y).add Planar.id) (Planar.const p)).generic] with t g h
  obtain ⟨u,hu⟩ := pick_generic (x := p) (generic_off x y ne) (Eventually.of_forall fun _ => True.intro)
  apply hu.1
  have e := g h (p-u)
  unfold turn at *
  simp only [Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub] at e
  linear_combination e

#print axioms translation_test
end Polygon
