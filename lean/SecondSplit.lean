import Stage
noncomputable section
namespace Polygon
open Set
variable {D : Defense 2 6} {a d e : Board} {p q b z : P} {V : Set P} {A : Chart} {v : ℝ}

structure Second (D : Defense 2 6) (a d e : Board) (p q b z : P) (V : Set P) (A : Chart)
    : Prop extends Stage D a d p q b V A, Tilt A q b z where
  vz : z ∈ V
  re : Reach D e
  move : Grows 2 d e 1
  played : e.maker = insert z d.maker

namespace Second
variable (g : Second D a d e p q b z V A)
include g

theorem right_of : A.x z < A.x q := by linarith [g.limit,g.high]

theorem new_blue {S : Set P} {u w : P} (hit : Blocker a p S u z e w)
    (l : w ≠ A.o) (r : w ≠ q) : w ∈ e.breaker \ a.breaker := by
  have n : w ≠ p := fun j => g.anchor.elim (fun h => l (j.trans h)) (fun h => r (j.trans h))
  have old := mt hit.old n
  refine ⟨Or.resolve_left hit.on ?_,fun h => old (Or.inr h)⟩
  rw [g.played,g.red]
  rintro (i|i|i|i)
  · exact hit.apart.2 i
  · exact l i
  · exact r i
  exact old (Or.inl i)

theorem steep (sv : UnitSign v) (w : P)
    (s : Slope 2 (-1*(A.x w-A.x A.o)) (v*(A.y w-A.y A.o))) :
    0 < - -1*v*A.det A.o z w := by
  simp only [A.x_o,A.y_o,sub_zero] at s
  have u := mul_lt_mul_of_pos_left (show 3/2*(-1*A.x w) < v*A.y w by linarith [s.1,s.2.1]) g.start
  have t := mul_lt_mul_of_pos_right g.slope s.1
  have h := mul_pos g.high s.1
  unfold Chart.det
  rw [A.x_o,A.y_o]
  rcases sv with rfl|rfl <;> linarith

theorem shallow (sv : UnitSign v) (w : P)
    (s : Slope (1/2) (1*(A.x w-A.x q)) (v*(A.y w-A.y q))) :
    0 < -1*v*A.det q z w := by
  rw [g.base,sub_zero,one_mul] at s
  have u := mul_lt_mul_of_pos_left (show 2/5*(A.x w-A.x q) < v*A.y w by linarith [s.1,s.2.1])
    (sub_pos.mpr g.right_of)
  have t := mul_lt_mul_of_pos_right g.limit s.1
  have h := mul_pos g.high s.1
  unfold Chart.det
  rw [g.base]
  rcases sv with rfl|rfl <;> linarith

theorem left_reply (sv : UnitSign v) :
    ∃ w ∈ e.breaker \ a.breaker, w ≠ b ∧ A.x w < A.x z ∧ 0 < v*A.det A.o z w := by
  have ml : A.o ∈ e.maker := by rw [g.played,g.red]; simp
  have mz : z ∈ e.maker := by rw [g.played]; simp
  have dir : 0 < -1*(A.x A.o-A.x z) := by simpa using g.start
  obtain ⟨S,w,hit,x,y,_⟩ := request g.fan g.re (g.growth.maker.trans g.move.maker)
    ml mz g.left g.vz (Or.inr rfl) sv (Or.inl rfl) dir (g.steep sv)
  have l : A.x w < A.x z := by linarith
  exact ⟨w,g.new_blue hit hit.apart.1 (fun eq => (l.trans g.right_of).ne (congrArg A.x eq)),
    fun eq => (l.trans g.before).ne (congrArg A.x eq),l,by simpa using y⟩

theorem right_reply (sv : UnitSign v) :
    ∃ w ∈ e.breaker \ a.breaker, w ≠ b ∧ A.x z < A.x w ∧ 0 < -v*A.det q z w := by
  have mr : q ∈ e.maker := by rw [g.played,g.red]; simp
  have mz : z ∈ e.maker := by rw [g.played]; simp
  have dir : 0 < 1*(A.x q-A.x z) := by simpa using g.right_of
  obtain ⟨S,w,hit,x,y,far⟩ := request g.fan g.re (g.growth.maker.trans g.move.maker)
    mr mz g.right g.vz (Or.inl rfl) sv (Or.inr rfl) dir (g.shallow sv)
  have r : A.x z < A.x w := by linarith
  have low : A.y z+3/5*A.x z ≤ 3/5*A.x w + 1*A.y w := by
    apply A.bound hit.inside
    rintro t (i|i|i)
    · rw [i,g.base]; linarith [g.limit,g.high]
    · rw [i]; linarith
    have s := far t i
    rw [g.base,sub_zero,one_mul] at s
    rcases sv with rfl|rfl <;> linarith [g.limit,g.high,s.1,s.2.1,s.2.2]
  refine ⟨w,g.new_blue hit ?_ hit.apart.1,?_,r,by simpa using y⟩
  · intro h; rw [h,A.x_o] at r; exact g.start.not_ge r.le
  intro h; rw [h] at low; linarith [g.miss,g.below]

end Second
#print axioms Second.left_reply
#print axioms Second.right_reply
end Polygon
