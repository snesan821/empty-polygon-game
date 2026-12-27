import Reduction
noncomputable section
namespace Polygon
open Set Filter Topology

-- The pole is (0,o). A horizontal line through it is reserved at setup.
def Y (o : ℝ) (c : P) := c.2 - o
def dir (o : ℝ) (c : P) := c.1 / Y o c
def ray (o t y : ℝ) : P := (t*y,o+y)
def X (o : ℝ) (c a : P) := a.1 - dir o c * Y o a
def Z (c a : P) := a.2 - c.2

@[simp] theorem Y_ray (o t y : ℝ) : Y o (ray o t y) = y := by simp [Y,ray]
@[simp] theorem dir_ray {o t y : ℝ} (h : y ≠ 0) : dir o (ray o t y) = t := by
  simp [dir,ray,Y,h]
theorem coord {o : ℝ} {c : P} (hc : Y o c ≠ 0) : dir o c * Y o c = c.1 :=
  div_mul_cancel₀ _ hc
theorem X_dir {o : ℝ} {a : P} (ha : Y o a ≠ 0) (c : P) :
    X o c a = (dir o a - dir o c)*Y o a := by
  rw [sub_mul, coord ha]; rfl
theorem X_ne {o : ℝ} {a c : P} (ha : Y o a ≠ 0) (hd : dir o a ≠ dir o c) :
    X o c a ≠ 0 := by rw [X_dir ha]; exact mul_ne_zero (sub_ne_zero.mpr hd) ha
theorem X_ray (o : ℝ) (c : P) (t y : ℝ) :
    X o c (ray o t y) = (t-dir o c)*y := by
  simp only [X,ray]; unfold Y; dsimp; ring
theorem turn_X {o : ℝ} {c : P} (hc : Y o c ≠ 0) (a d : P) :
    turn c a d = X o c a * Z c d - Z c a * X o c d := by
  have eq := coord hc
  unfold turn X Z Y at *
  linear_combination (d.2-a.2)*eq

theorem turn_rem (c a d g : P) :
    turn g a d = turn c a d - turn c a g - turn c g d := by unfold turn; ring

def cross (o : ℝ) (c a d : P) := X o c a * X o c d < 0

def label (o : ℝ) (c a : P) : Bool := decide (0 < Y o c * X o c a)

theorem label_flip {o : ℝ} {c d : P} (hc : Y o c ≠ 0) (hd : Y o d ≠ 0)
    (ne : dir o d ≠ dir o c) : label o c d ≠ label o d c := by
  have e : Y o d * X o d c = -(Y o c * X o c d) := by
    rw [X_dir hd,X_dir hc]; ring
  have h := mul_ne_zero hc (X_ne hd ne)
  unfold label
  rw [e]
  rcases lt_or_gt_of_ne h with h|h <;> simp [h,not_lt_of_gt h]

theorem across {o : ℝ} {c a d : P} (hc : Y o c ≠ 0)
    (ha : X o c a ≠ 0) (hd : X o c d ≠ 0)
    (ne : label o c a ≠ label o c d) : cross o c a d := by
  have h₁ := mul_ne_zero hc ha
  have h₂ := mul_ne_zero hc hd
  have h : (Y o c * X o c a) * (Y o c * X o c d) < 0 := by
    unfold label at ne
    rcases lt_or_gt_of_ne h₁ with u|u <;> rcases lt_or_gt_of_ne h₂ with v|v
    · simp [not_lt_of_gt u,not_lt_of_gt v] at ne
    · exact mul_neg_of_neg_of_pos u v
    · exact mul_neg_of_pos_of_neg u v
    · simp [u,v] at ne
  rw [mul_mul_mul_comm] at h
  exact neg_of_mul_neg_right h (mul_self_pos.mpr hc).le

/-- Every member is an older Maker point. -/
structure Anchors (o : ℝ) (c : P) (A : Set P) : Prop where
  center : Y o c ≠ 0
  fin : A.Finite
  live : ∀ a ∈ A, Y o a ≠ 0
  off : ∀ a ∈ A, X o c a ≠ 0
  gp : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → turn c a b ≠ 0

-- Coordinates of a guard relative to c. The second parameter of p is a
-- positive step length. The first gives the horizontal tilt per step.
def guard (o : ℝ) (c : P) (q : ℝ) (p : P) : P :=
  (c.1 + p.2*(p.1 + dir o c*q),c.2+p.2*q)

theorem guard_X {o : ℝ} {c : P} (hc : Y o c ≠ 0) (q : ℝ) (p : P) :
    X o c (guard o c q p) = p.2*p.1 := by
  have eq := coord hc
  unfold X Y guard at *
  dsimp; linear_combination -eq
theorem guard_Z (o : ℝ) (c : P) (q : ℝ) (p : P) :
    Z c (guard o c q p) = p.2*q := by unfold Z guard; dsimp; ring

-- Use actual points for construction. Parameters for both radial signs
-- approach (0,0) as the step tends to zero on the exact ray.
def params (o : ℝ) (c : P) (q t y : ℝ) : P :=
  ((t-dir o c)*y / ((y-Y o c)/q), (y-Y o c)/q)

theorem guard_params {o : ℝ} {c : P} (hc : Y o c ≠ 0) {q t y : ℝ}
    (hq : q ≠ 0) (hy : y ≠ Y o c) :
    guard o c q (params o c q t y) = ray o t y := by
  have h := div_ne_zero (sub_ne_zero.mpr hy) hq
  have eq := coord hc
  ext <;> simp only [guard,params,ray]
  · rw [mul_add,mul_div_cancel₀ _ h,mul_left_comm _ (dir o c),div_mul_cancel₀ _ hq]
    linear_combination -eq
  · rw [div_mul_cancel₀ _ hq]; unfold Y; ring

-- An open condition true at the ideal direction and height.
def Region (o : ℝ) (c : P) (q : ℝ) (U : Set P) (g : P) :=
  ∃ p ∈ U, 0 < p.2 ∧ guard o c q p = g

def Inward (o : ℝ) (c : P) (U : Set P) := Region o c (-Y o c) U
def Outward (o : ℝ) (c : P) (U : Set P) := Region o c (Y o c) U

#print axioms guard_params
end Polygon
