import Split
noncomputable section
namespace Polygon
open Set Filter Topology

theorem lt_near {α : Type} [TopologicalSpace α] {p : α} {f g : α → ℝ}
    (u : Continuous f) (v : Continuous g) (h : f p < g p) : ∀ᶠ x in 𝓝 p, f x < g x :=
  (isOpen_lt u v).eventually_mem h

def UnitSign (h : ℝ) := h = 1 ∨ h = -1

variable {h v m : ℝ}
theorem UnitSign.nz (a : UnitSign h) : h ≠ 0 := by rcases a with rfl|rfl <;> norm_num
theorem UnitSign.sq (a : UnitSign h) : h*h = 1 := by rcases a with rfl|rfl <;> norm_num
theorem UnitSign.mul (a : UnitSign h) (b : UnitSign v) : UnitSign (h*v) := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> norm_num [UnitSign]

structure Chart where
  o : P
  m : ℝ
  h : ℝ
  v : ℝ
  hor : UnitSign h
  ver : UnitSign v

namespace Chart
variable (A : Chart)
def x (p : P) := A.h * (p.1-A.o.1)
def y (p : P) := A.v * (p.2-A.o.2-A.m*(p.1-A.o.1))
def point (u w : ℝ) : P := (A.o.1+A.h*u,A.o.2+A.m*(A.h*u)+A.v*w)

@[simp] theorem x_point (u w : ℝ) : A.x (A.point u w) = u := by
  simp [x,point,←mul_assoc,A.hor.sq]
@[simp] theorem y_point (u w : ℝ) : A.y (A.point u w) = w := by
  unfold y point
  dsimp; linear_combination w*A.ver.sq
@[simp] theorem x_o : A.x A.o = 0 := by simp [x]
@[simp] theorem y_o : A.y A.o = 0 := by simp [y]

def det (p q z : P) := (A.x q-A.x p)*(A.y z-A.y p) - (A.y q-A.y p)*(A.x z-A.x p)

theorem det_eq (p q z : P) : A.det p q z = (A.h*A.v)*turn p q z := by
  unfold det x y turn; ring

theorem bound {S : Set P} {z : P} (c : Cage S z) (i j t : ℝ)
    (u : ∀ w ∈ S, t ≤ i*A.x w + j*A.y w) : t ≤ i*A.x z + j*A.y z := by
  let b : P := (j*A.v,j*A.v*A.m-i*A.h)
  let q := A.o+b
  have f (w) : turn A.o q w = i*A.x w + j*A.y w := by
    unfold q turn x y b; simp; ring
  rw [← f]
  exact c _ _ _ (fun w hw => by rw [f]; exact u w hw)

/-- A support line hitting just one vertex leaves strict slack at every
other point of the cage. Tilt toward that point if equality is claimed. -/
theorem strict_bound {S : Set P} (fin : S.Finite) {z u : P} (c : Cage S z)
    (ne : z ≠ u) (i j : ℝ) (h : ∀ w ∈ S, w ≠ u → i*A.x u+j*A.y u < i*A.x w+j*A.y w) :
    i*A.x u+j*A.y u < i*A.x z+j*A.y z := by
  let a := A.x z-A.x u
  let b := A.y z-A.y u
  have pos : 0 < a^2+b^2 := by
    have n : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! k
      have eq := sub_eq_zero.mp (show A.x z-A.x u = 0 from k.1)
      have eq' := sub_eq_zero.mp (show A.y z-A.y u = 0 from k.2)
      unfold x at eq
      have e₁ := sub_left_inj.mp (mul_left_cancel₀ A.hor.nz eq)
      unfold y at eq'; rw [e₁] at eq'
      exact ne (Prod.ext e₁ (sub_left_inj.mp (sub_left_inj.mp (mul_left_cancel₀ A.ver.nz eq'))))
    rcases n with n|n
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero n) (sq_nonneg _)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero n)
  have near : ∀ᶠ t : ℝ in 𝓝 0, ∀ w ∈ S,
      (i-t*a)*A.x u+(j-t*b)*A.y u ≤ (i-t*a)*A.x w+(j-t*b)*A.y w := by
    refine fin.eventually_all.mpr fun w hw => ?_
    by_cases e : w = u
    · subst w; exact Eventually.of_forall fun _ => le_rfl
    have o : ∀ᶠ t : ℝ in 𝓝 0, (i-t*a)*A.x u+(j-t*b)*A.y u < (i-t*a)*A.x w+(j-t*b)*A.y w := by
      apply lt_near (by fun_prop) (by fun_prop)
      simpa using h w hw e
    exact o.mono fun _ f => f.le
  obtain ⟨t,ht,g⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (near.filter_mono nhdsWithin_le_nhds)).exists
  have k := A.bound c _ _ _ g
  have q := mul_pos ht pos
  unfold a b at *
  linarith only [k,q]

end Chart
#print axioms Chart.strict_bound
end Polygon
