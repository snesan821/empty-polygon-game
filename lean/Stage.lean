import FirstSplit
noncomputable section
namespace Polygon
open Set Filter Topology
variable {D : Defense 2 6} {a d e : Board} {p q b z : P} {V : Set P} {A : Chart} {m : ℝ}

structure Stage (D : Defense 2 6) (a d : Board) (p q b : P) (V : Set P) (A : Chart) : Prop where
  fan : Panorama D a p V A.m
  ov : IsOpen V
  left : A.o ∈ V
  right : q ∈ V
  anchor : p = A.o ∨ p = q
  base : A.y q = 0
  inside : 0 < A.x b
  close : 2*A.x b ≤ A.x q
  below : A.y b < 0
  near : A.point (A.x b/2) (A.x b/2) ∈ V
  rd : Reach D d
  growth : Grows 2 a d 1
  red : d.maker = insert A.o (insert q a.maker)
  blue : b ∈ d.breaker \ a.breaker

theorem stage (o : Opening D a d p q V m) :
    ∃ w b A, Stage D a d p w b V A := by
  obtain ⟨b,hb,l,r,up⟩ := interior_reply o
  have eq : d.maker = insert p (insert q a.maker) := by rw [insert_comm,insert_eq_of_mem o.red,o.red']
  by_cases h : 2*(b.1-p.1) ≤ q.1-p.1
  · let A : Chart := ⟨p,m,1,-1,Or.inl rfl,Or.inr rfl⟩
    have pos : 0 < A.x b := by simp [A,Chart.x,l]
    refine ⟨q,b,A,o.fan,o.ov,o.pv,o.qv,Or.inl rfl,?_,pos,?_,?_,?_,o.rd,o.growth,eq,hb⟩
    · simp [A,Chart.y,o.base]
    · simpa [Chart.x,A] using h
    · simpa [A,Chart.y] using up
    apply o.near A rfl (Or.inl rfl) _ (half_pos pos)
    simp only [Chart.x,A,one_mul]; linarith
  let A : Chart := ⟨q,m,-1,-1,Or.inr rfl,Or.inr rfl⟩
  have pos : 0 < A.x b := by simp [A,Chart.x,r]
  refine ⟨p,b,A,o.fan,o.ov,o.qv,o.pv,Or.inr rfl,?_,pos,?_,?_,?_,o.rd,o.growth,?_,hb⟩
  · simp only [A,Chart.y]; linarith [o.base]
  · simp only [A,Chart.x]; linarith
  · simp only [A,Chart.y]; linarith [o.base]
  · apply o.near A rfl (Or.inr rfl) _ (half_pos pos)
    simp only [Chart.x,A]; linarith
  · rw [insert_comm] at eq; exact eq

structure Tilt (A : Chart) (q b z : P) : Prop where
  start : 0 < A.x z
  before : A.x z < A.x b
  high : 0 < A.y z
  slope : A.y z < 3/2*A.x z
  limit : A.y z < 2/5*(A.x q-A.x z)
  miss : 3/5*(A.x b-A.x z) < A.y z

theorem choose_tilt (g : Stage D a d p q b V A) : ∃ z ∈ V, Legal d.all z ∧ Tilt A q b z := by
  let w := A.point (A.x b/2) (A.x b/2)
  have test : ∀ᶠ z in 𝓝 w, Tilt A q b z := by
    have nb : ∀ᶠ z in 𝓝 w, 0 < A.x z ∧ A.x z < A.x b ∧ 0 < A.y z ∧
        A.y z < 3/2*A.x z ∧ A.y z < 2/5*(A.x q-A.x z) ∧ 3/5*(A.x b-A.x z) < A.y z := by
      repeat' apply Eventually.and
      all_goals
        apply lt_near (by (try unfold Chart.x); (try unfold Chart.y); fun_prop)
          (by (try unfold Chart.x); (try unfold Chart.y); fun_prop)
        simp only [w,Chart.x_point,Chart.y_point]
        linarith [g.inside,g.close]
    exact nb.mono fun _ ⟨i,j,k,l,m,n⟩ => ⟨i,j,k,l,m,n⟩
  obtain ⟨z,leg,u,t⟩ := pick_generic (generic_legal g.rd.fin g.rd.gp)
    ((g.ov.eventually_mem g.near).and test)
  exact ⟨z,u,leg,t⟩

#print axioms stage
#print axioms choose_tilt
end Polygon
