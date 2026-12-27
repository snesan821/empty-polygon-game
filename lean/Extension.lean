import Polygon
noncomputable section
namespace Polygon
open Set Filter Topology

def halfway (a b : P) : P := ((a.1+b.1)/2,(a.2+b.2)/2)

theorem Four.around {l a b r : P} (h : Four l a b r) :
    ∀ᶠ z in 𝓝 (halfway a b), 0 < turn a z b → Five l a z b r := by
  obtain ⟨u,v,w,x⟩ := h
  have ok : ∀ᶠ z in 𝓝 (halfway a b),
      0 < turn l a z ∧ 0 < turn l z b ∧ 0 < turn l z r ∧
      0 < turn a z r ∧ 0 < turn z b r := by
    refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_)))
    all_goals
      apply strict (by unfold turn; fun_prop)
      unfold turn halfway at *
      dsimp; linarith
  exact ok.mono fun _ ⟨i,j,k,m,n⟩ e => ⟨⟨u,v,w,x⟩,i,j,k,e,m,n⟩

theorem outside_near {l a b r x : P} (h : ¬ Cage {l,a,b,r} x) :
    ∀ᶠ z in 𝓝 (halfway a b), ¬ Cage {l,a,z,b,r} x := by
  unfold Cage at h
  push Not at h
  obtain ⟨p,q,t,k,v⟩ := h
  have e : ∀ᶠ z in 𝓝 (halfway a b), turn p q x < turn p q z := by
    have m := k a (by simp)
    have n := k b (by simp)
    apply IsOpen.eventually_mem (isOpen_lt (continuous_const (y := turn p q x))
      (show Continuous (turn p q) by unfold turn; fun_prop))
    change turn p q x < turn p q (halfway a b)
    unfold turn halfway at *; dsimp; linarith
  filter_upwards [e] with z hz g
  apply (lt_min v hz).not_ge
  apply g p q
  rintro y (m|m|m|m|m)
  · exact le_trans (min_le_left ..) (k _ (Or.inl m))
  · exact le_trans (min_le_left ..) (k _ (Or.inr (Or.inl m)))
  · rw [m]; exact min_le_right ..
  · exact le_trans (min_le_left ..) (k _ (Or.inr (Or.inr (Or.inl m))))
  · exact le_trans (min_le_left ..) (k _ (Or.inr (Or.inr (Or.inr m))))

theorem positive_near {a b : P} (ne : a ≠ b) {F : P → Prop} (h : ∀ᶠ z in 𝓝 (halfway a b), F z) :
    ∃ z, 0 < turn a z b ∧ F z := by
  let g (t : ℝ) : P :=
    ((a.1+b.1)/2 + t*(b.2-a.2),(a.2+b.2)/2 - t*(b.1-a.1))
  have ct : Continuous g := by unfold g; fun_prop
  have close := ct.tendsto 0
  rw [show g 0 = halfway a b by simp [g,halfway]] at close
  obtain ⟨t,ht,mem⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    ((close.eventually h).filter_mono nhdsWithin_le_nhds)).exists
  have pos : 0 < (b.1-a.1)^2+(b.2-a.2)^2 := by
    by_cases e : b.1 = a.1
    · have y : b.2 ≠ a.2 := fun k => ne (Prod.ext e.symm k.symm)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr y))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr e)) (sq_nonneg _)
  refine ⟨g t,?_,mem⟩
  convert mul_pos ht pos using 1
  unfold turn g; dsimp; ring

/-- A protected empty quadrilateral after a reply would immediately win. -/
theorem extension {s : ℕ} {D : Defense s 5} {d : Board} (rd : Reach D d)
    {l a b r : P} (h : Four l a b r) (m : ({l,a,b,r} : Set P) ⊆ d.maker) :
    ∃ x ∈ d.all, x ∉ ({l,a,b,r} : Set P) ∧ Cage {l,a,b,r} x := by
  by_contra! clear
  have emp : ∀ᶠ z in 𝓝 (halfway a b), ∀ x ∈ d.all,
      x ∉ ({l,a,b,r} : Set P) → ¬ Cage {l,a,z,b,r} x := by
    refine rd.fin.eventually_all.mpr fun x hx => ?_
    by_cases e : x ∈ ({l,a,b,r} : Set P)
    · exact Eventually.of_forall fun _ n => (n e).elim
    · exact (outside_near (clear _ hx e)).mono fun _ u _ => u
  obtain ⟨y,hy,g⟩ := positive_near (distinct h.1).2.1
    (h.around.and emp).eventually_nhds
  have openY : ∀ᶠ z in 𝓝 y, 0 < turn a z b := by
    apply strict (by unfold turn; fun_prop)
    exact hy
  obtain ⟨z,leg,pos,w,out⟩ := pick_generic (generic_legal rd.fin rd.gp) (openY.and g)
  have eq : ({l,a,z,b,r} : Set P) = insert z {l,a,b,r} := by
    ext; simp only [mem_insert_iff,mem_singleton_iff]; tauto
  apply rd.deny leg
  apply (w pos).win
  · rw [eq]; exact insert_subset_insert m
  · rw [play_all]
    intro x hx c
    rw [eq]
    rcases hx with e|e
    · exact Or.inl e
    · exact Or.inr (by by_contra n; exact out x e n c)

#print axioms extension
end Polygon
