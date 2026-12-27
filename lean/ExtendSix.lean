import Six
noncomputable section
namespace Polygon
open Set Filter Topology

theorem Five.around {l a b r t : P} (h : Five l a b r t) :
    ∀ᶠ z in 𝓝 (halfway a b), 0 < turn a z b → Six l a z b r t := by
  have ok : ∀ᶠ z in 𝓝 (halfway a b),
      0 < turn l a z ∧ 0 < turn l z b ∧ 0 < turn l z r ∧
      0 < turn l z t ∧ 0 < turn a z r ∧ 0 < turn a z t ∧
      0 < turn z b r ∧ 0 < turn z b t ∧ 0 < turn z r t := by
    obtain ⟨⟨u,v,w,x⟩,i,j,k,m,n,o⟩ := h
    repeat' apply Eventually.and
    all_goals
      apply strict (by unfold turn; fun_prop)
      unfold turn halfway at *
      dsimp; linarith
  exact ok.mono fun _ ⟨i,j,k,m,n,o,p,q,s⟩ e => ⟨h,i,j,k,m,e,n,o,p,q,s⟩

theorem outside_five {l a b r t x : P} (h : ¬ Cage {l,a,b,r,t} x) :
    ∀ᶠ z in 𝓝 (halfway a b), ¬ Cage {l,a,z,b,r,t} x := by
  unfold Cage at h
  push Not at h
  obtain ⟨p,q,u,k,v⟩ := h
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
  rintro y (m|m|m|m)
  · exact le_trans (min_le_left ..) (k _ (Or.inl m))
  · exact le_trans (min_le_left ..) (k _ (Or.inr (Or.inl m)))
  · rw [m]; exact min_le_right ..
  · exact le_trans (min_le_left ..) (k _ (Or.inr (Or.inr m)))

theorem extend_six {s : ℕ} {D : Defense s 6} {d : Board} (rd : Reach D d)
    {l a b r t : P} (h : Five l a b r t) (m : ({l,a,b,r,t} : Set P) ⊆ d.maker) :
    ∃ x ∈ d.all, x ∉ ({l,a,b,r,t} : Set P) ∧ Cage {l,a,b,r,t} x := by
  by_contra! clear
  have emp : ∀ᶠ z in 𝓝 (halfway a b), ∀ x ∈ d.all,
      x ∉ ({l,a,b,r,t} : Set P) → ¬ Cage {l,a,z,b,r,t} x := by
    refine rd.fin.eventually_all.mpr fun x hx => ?_
    by_cases e : x ∈ ({l,a,b,r,t} : Set P)
    · exact Eventually.of_forall fun _ n => (n e).elim
    · exact (outside_five (clear _ hx e)).mono fun _ u _ => u
  obtain ⟨y,hy,g⟩ := positive_near (distinct h.2.1).2.1
    (h.around.and emp).eventually_nhds
  have openY : ∀ᶠ z in 𝓝 y, 0 < turn a z b := by
    apply strict (by unfold turn; fun_prop)
    exact hy
  obtain ⟨z,leg,pos,w,out⟩ := pick_generic (generic_legal rd.fin rd.gp) (openY.and g)
  have eq : ({l,a,z,b,r,t} : Set P) = insert z {l,a,b,r,t} := by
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

#print axioms extend_six
end Polygon
