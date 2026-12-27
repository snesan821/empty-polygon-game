import Chart
noncomputable section
namespace Polygon
open Set Filter Topology

def Slope (k x y : ℝ) := 0 < x ∧ (k-1/20)*x < y ∧ y < (k+1/20)*x

theorem slope_near {α : Type} [TopologicalSpace α] {p : α} {f g : α → ℝ} {k : ℝ}
    (u : Continuous f) (v : Continuous g) (h : Slope k (f p) (g p)) :
    ∀ᶠ i in 𝓝 p, Slope k (f i) (g i) :=
  (strict u h.1).and ((lt_near (continuous_const.mul u) v h.2.1).and
    (lt_near v (continuous_const.mul u) h.2.2))

def rayQ (h v k : ℝ) (p r : P) := Slope k (h*(r.1-p.1)) (v*(r.2-p.2))

theorem ray_open (h v k : ℝ) : OpenRay (rayQ h v k) := by
  constructor
  · intro p r e
    unfold rayQ
    exact slope_near (by fun_prop) (by fun_prop) e
  intro p r u e t w
  have d : 0 < (r.1-p.1)*(u.1-p.1) := by linarith
  have m : 0 < (r.1-p.1)^2 := sq_pos_of_ne_zero (left_ne_zero_of_mul d.ne')
  obtain ⟨a,b,c⟩ := e
  have l : (r.1-p.1)^2*(v*(u.2-p.2)) =
      (r.1-p.1)*(u.1-p.1)*(v*(r.2-p.2)) := by
    unfold turn at t
    linear_combination v*(r.1-p.1)*t
  refine ⟨pos_of_mul_pos_right ?_ m.le,(mul_lt_mul_iff_right₀ m).mp ?_,
    (mul_lt_mul_iff_right₀ m).mp ?_⟩
  · linarith only [mul_pos d a]
  · linarith only [l,mul_lt_mul_of_pos_left b d]
  · linarith only [l,mul_lt_mul_of_pos_left c d]

abbrev Octant := Bool × Bool × Bool
def pol (b : Bool) : ℝ := if b then 1 else -1
def pitch (b : Bool) : ℝ := if b then 2 else 1/2
def idea (c : Octant) : P := (pol c.1,pol c.2.1*pitch c.2.2)
def aim (c : Octant) := rayQ (pol c.1) (pol c.2.1) (pitch c.2.2)

theorem pol_sign (b) : UnitSign (pol b) := by cases b <;> simp [UnitSign,pol]
theorem aim_idea (c) : aim c 0 (idea c) := by
  simp only [aim,rayQ,idea,Prod.fst_zero,Prod.snd_zero,sub_zero,← mul_assoc,
    (pol_sign _).sq,one_mul]
  unfold Slope
  constructor
  · norm_num
  constructor <;> linarith

theorem octant {h v k : ℝ} (a : UnitSign h) (b : UnitSign v) (z : k = 2 ∨ k = 1/2) :
    ∃ c : Octant, pol c.1 = h ∧ pol c.2.1 = v ∧ pitch c.2.2 = k := by
  have w (t) (q : UnitSign t) : ∃ i, pol i = t := q.elim (fun e => ⟨true,e.symm⟩)
    (fun e => ⟨false,e.symm⟩)
  obtain ⟨i,rfl⟩ := w _ a
  obtain ⟨j,rfl⟩ := w _ b
  exact z.elim (fun e => ⟨(i,j,true),rfl,rfl,e.symm⟩) (fun e => ⟨(i,j,false),rfl,rfl,e.symm⟩)

variable {s : ℕ} {D : Defense s 6} {a : Board} {p : P}

def Panorama (D : Defense s 6) (a : Board) (p : P) (V : Set P) (m : ℝ) :=
  ∀ (A : Chart), A.m = m → ∀ w ∈ V, ∀ u ∈ V, ∀ z ∈ V, ∀ h v k : ℝ,
    UnitSign h → UnitSign v → (k = 2 ∨ k = 1/2) →
    ∃ S : Set P, S.Finite ∧ CanSplit D a p S u z ∧
      ∀ x ∈ S, Slope k (h*(A.x x-A.x w)) (v*(A.y x-A.y w))

#print axioms ray_open
end Polygon
