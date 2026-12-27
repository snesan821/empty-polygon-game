import Press
noncomputable section
namespace Polygon
open Set
variable {s : ℕ} {D : Defense s 6} {a d : Board} {p q u z : P} {V : Set P}
  {A : Chart} {h v m : ℝ}

theorem first_split (o : Opening D a d p q V m) (eq : A.m = m)
    (p0 : A.y p = 0) (q0 : A.y q = 0) (u0 : A.y u = 0) (z0 : A.y z = 0)
    (mu : u ∈ d.maker) (mz : z ∈ d.maker) (vu : u ∈ V) (vz : z ∈ V)
    (sh : UnitSign h) (sv : UnitSign v) (dir : 0 < h*(A.x u-A.x z)) :
    ∃ w ∈ d.breaker \ a.breaker, 0 < h*(A.x w-A.x z) ∧ 0 < v*A.y w := by
  have det (w) : -h*v*A.det u z w = h*(A.x u-A.x z)*(v*A.y w) := by
    unfold Chart.det; rw [u0,z0]; ring
  have side (w) (g : Slope 2 (h*(A.x w-A.x u)) (v*(A.y w-A.y u))) :
      0 < -h*v*A.det u z w := by
    rw [det]
    apply mul_pos dir
    rw [u0,sub_zero] at g
    linarith [g.1,g.2.1]
  obtain ⟨S,w,b,x,y,_⟩ := request (A := A) (eq.symm ▸ o.fan) o.rd o.growth.maker
    mu mz vu vz sh sv (Or.inl rfl) dir side
  rw [det] at y
  have high := pos_of_mul_pos_right y dir.le
  have n : w ≠ p := by rintro rfl; simp [p0] at high
  have no : w ∉ a.all := mt b.old n
  refine ⟨w,⟨?_,fun k => no (Or.inr k)⟩,x,high⟩
  apply Or.resolve_left b.on
  rw [o.red']
  rintro (e|e)
  · rw [e,q0] at high; simp at high
  exact no (Or.inl e)

theorem at_most_two {R : Set P} (fin : R.Finite) (small : R.ncard ≤ 2)
    {i j k : P} (hi : i ∈ R) (hj : j ∈ R) (hk : k ∈ R) (ne : j ≠ k) (ne' : i ≠ k) :
    i = j := by
  by_contra e
  have sub : ({i,j,k} : Set P) ⊆ R := insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
  have le := (ncard_le_ncard sub fin).trans small
  rw [ncard_insert_of_notMem (by simp [e,ne']),ncard_pair ne] at le
  contradiction

theorem interior_reply {D : Defense 2 6} (o : Opening D a d p q V m) :
    ∃ w ∈ d.breaker \ a.breaker, p.1 < w.1 ∧ w.1 < q.1 ∧ 0 < w.2-p.2-m*(w.1-p.1) := by
  let A : Chart := ⟨p,m,1,1,Or.inl rfl,Or.inl rfl⟩
  have p0 : A.y p = 0 := A.y_o
  have q0 : A.y q = 0 := by simp [A,Chart.y,o.base]
  have mp := o.growth.maker o.red
  have mq : q ∈ d.maker := by rw [o.red']; exact Or.inl rfl
  have l : 0 < -1*(A.x p-A.x q) := by simpa [Chart.x,A] using o.pos
  have r : 0 < 1*(A.x q-A.x p) := by simpa [Chart.x,A] using o.pos
  obtain ⟨i,hi,x,y⟩ := first_split o rfl p0 q0 p0 q0 mp mq o.pv o.qv (Or.inr rfl) (Or.inl rfl) l
  obtain ⟨k,hk,_,w⟩ := first_split o rfl p0 q0 p0 q0 mp mq o.pv o.qv (Or.inr rfl) (Or.inr rfl) l
  obtain ⟨j,hj,u,v⟩ := first_split o rfl p0 q0 q0 p0 mq mp o.qv o.pv (Or.inl rfl) (Or.inl rfl) r
  have fin := o.rd.fin.subset (show d.breaker \ a.breaker ⊆ d.all from fun _ m => Or.inr m.1)
  have e := at_most_two fin (by simpa using o.growth.replies) hi hj hk
    (by intro e; rw [e] at v; linarith) (by intro e; rw [e] at y; linarith)
  subst j
  simp only [A,Chart.x,Chart.y,one_mul] at x u y
  exact ⟨i,hi,by linarith,by linarith,y⟩

#print axioms interior_reply
end Polygon
