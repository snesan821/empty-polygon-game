import Opening
noncomputable section
namespace Polygon
open Set
variable {s : ℕ} {D : Defense s 6} {a d : Board} {p u z : P} {V : Set P}
  {A : Chart} {h v k c : ℝ} {S : Set P}

theorem press (split : CanSplit D a p S u z) (r : Reach D d) (sub : a.maker ⊆ d.maker)
    (mu : u ∈ d.maker) (mz : z ∈ d.maker) (ne : u ≠ z) (nz : c ≠ 0)
    (side : ∀ w ∈ S, 0 < c * A.det u z w) :
    ∃ w, Blocker a p S u z d w ∧ 0 < c * A.det u z w := by
  let b := c * (A.h*A.v)
  have eq (w) : c*A.det u z w = b*turn u z w := by rw [Chart.det_eq,← mul_assoc]
  simp only [eq] at side ⊢
  have n : b ≠ 0 := mul_ne_zero nz (mul_ne_zero A.hor.nz A.ver.nz)
  have test : (∀ w ∈ S, 0 < turn u z w) ∨ (∀ w ∈ S, turn u z w < 0) := by
    rcases lt_or_gt_of_ne n with l|l
    · exact Or.inr fun w hw => neg_of_mul_pos_right (side w hw) l.le
    exact Or.inl fun w hw => pos_of_mul_pos_right (side w hw) l.le
  obtain ⟨w,hit⟩ := split _ r sub mu mz ne test
  refine ⟨_,hit,lt_of_le_of_ne ?_ (mul_ne_zero n hit.off).symm⟩
  rcases lt_or_gt_of_ne n with l|l
  · apply mul_nonneg_of_nonpos_of_nonpos l.le
    apply hit.inside.upper
    rintro x (e|e|e)
    · rw [e]; simp [turn]
    · rw [e]; simp [turn]; linarith
    exact (neg_of_mul_pos_right (side x e) l.le).le
  apply mul_nonneg l.le
  apply hit.inside
  rintro x (e|e|e)
  · rw [e]; simp [turn]
  · rw [e]; simp [turn]; linarith
  exact (pos_of_mul_pos_right (side x e) l.le).le

theorem request (f : Panorama D a p V A.m) (r : Reach D d) (sub : a.maker ⊆ d.maker)
    (mu : u ∈ d.maker) (mz : z ∈ d.maker) (vu : u ∈ V) (vz : z ∈ V)
    (sh : UnitSign h) (sv : UnitSign v) (sk : k = 2 ∨ k = 1/2)
    (dir : 0 < h*(A.x u-A.x z))
    (side : ∀ w, Slope k (h*(A.x w-A.x u)) (v*(A.y w-A.y u)) → 0 < -h*v*A.det u z w) :
    ∃ S w, Blocker a p S u z d w ∧ 0 < h*(A.x w-A.x z) ∧ 0 < -h*v*A.det u z w ∧
      ∀ x ∈ S, Slope k (h*(A.x x-A.x u)) (v*(A.y x-A.y u)) := by
  obtain ⟨S,fin,t,g⟩ := f A rfl u vu u vu z vz _ _ _ sh sv sk
  have ne : u ≠ z := by rintro rfl; simp at dir
  obtain ⟨w,b,y⟩ := press t r sub mu mz ne (mul_ne_zero (neg_ne_zero.mpr sh.nz) sv.nz)
    (fun x hx => side x (g x hx))
  refine ⟨_,w,b,?_,y,g⟩
  have strict := A.strict_bound ((fin.insert z).insert u) b.inside b.apart.2 h 0 (by
    rintro x (e|e|e) out
    · rw [e]; linarith
    · exact (out e).elim
    linarith [(g x e).1])
  linarith

#print axioms request
end Polygon
