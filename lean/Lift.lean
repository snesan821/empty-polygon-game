import Fan
noncomputable section
namespace Polygon
open Set Filter Topology
variable {ι : Type} [Fintype ι] {f : Sites ι} {b : Edge ι → P} {E : Finset (Edge ι)}
  {a : Board} {s k : ℕ} {D : Defense s k}

structure Clear (a : Board) (E : Finset (Edge ι)) (f : Sites ι) (b : Edge ι → P)
    (g : Sites ι) : Prop where
  old : ∀ e ∈ E, ∀ x ∈ a.all, Cage (shape f b g e) x → x ∈ shape f b g e
  new : ∀ e ∈ E, ∀ u, Cage (shape f b g e) (g u) → g u ∈ shape f b g e
  overlap : ∀ i ∈ E, ∀ j ∈ E, ∀ k ∈ E, i ≠ j → i ≠ k → j ≠ k →
    ∀ x, (∀ e ∈ E, ∀ u, Incident u e → x ≠ g u) → Cage (shape f b g i) x → Cage (shape f b g j) x →
      Cage (shape f b g k) x → False

omit [Fintype ι] in
theorem shared_or_mixed (i j : Edge ι) :
    (∃ u, Incident u i ∧ Incident u j) ∨ Mixed i j := by
  by_cases l : i.1 = j.1
  · exact Or.inl ⟨_,Or.inl rfl,Or.inl (congrArg Sum.inl l)⟩
  by_cases r : i.2 = j.2
  · exact Or.inl ⟨_,Or.inr rfl,Or.inr (congrArg Sum.inr r)⟩
  exact Or.inr ⟨l,r⟩

theorem clear_near (reg : Regular f) (r : Reach D a)
    (fixed : ∀ e ∈ E, mid f e ∈ a.maker ∧ b e ∈ a.maker ∧ Between f e (b e)) :
    ∀ᶠ g in 𝓝 (site f), Clear a E f b g := by
  have old : ∀ᶠ g in 𝓝 (site f), ∀ e ∈ E, ∀ x ∈ a.all,
      Cage (shape f b g e) x → x ∈ shape f b g e := by
    refine E.finite_toSet.eventually_all.mpr fun e he => r.fin.eventually_all.mpr fun x hx => ?_
    obtain ⟨m,y,v⟩ := fixed e he
    by_cases l : line f e x = 0
    · exact Eventually.of_forall fun g _ =>
        (line_only reg r.gp m y v hx l).elim (fun k => Or.inr (Or.inl k))
          (fun k => Or.inr (Or.inr (Or.inl k)))
    exact (thin_exclude v (continuous_const (y := x)) l).mono fun _ no z => (no z).elim
  have new : ∀ᶠ g in 𝓝 (site f), ∀ e ∈ E, ∀ u,
      Cage (shape f b g e) (g u) → g u ∈ shape f b g e := by
    refine E.finite_toSet.eventually_all.mpr fun e he => eventually_all.mpr fun u => ?_
    by_cases h : Incident u e
    · rcases h with rfl|rfl <;> exact Eventually.of_forall fun _ _ => by simp [shape]
    exact (thin_exclude (fixed e he).2.2 (continuous_apply u)
      (fun m => h ((reg.on_site e u).mp m))).mono fun _ no z => (no z).elim
  have tri' : ∀ᶠ g in 𝓝 (site f), ∀ i ∈ E, ∀ j ∈ E, ∀ k ∈ E, i ≠ j → i ≠ k → j ≠ k →
      ∀ x, (∀ e ∈ E, ∀ u, Incident u e → x ≠ g u) → Cage (shape f b g i) x → Cage (shape f b g j) x →
      Cage (shape f b g k) x → False := by
    refine E.finite_toSet.eventually_all.mpr fun i hi => E.finite_toSet.eventually_all.mpr
      fun j hj => E.finite_toSet.eventually_all.mpr fun k hk => ?_
    by_cases ne : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · have vi := (fixed i hi).2.2
      have vj := (fixed j hj).2.2
      have vk := (fixed k hk).2.2
      rcases shared_or_mixed i j with ⟨u,h,l⟩|ij
      · exact (incident reg vi vj ne.1 h l).mono fun _ z _ _ _ x n p q _ => z x (n i hi u h) p q
      rcases shared_or_mixed i k with ⟨u,h,l⟩|ik
      · exact (incident reg vi vk ne.2.1 h l).mono fun _ z _ _ _ x n p _ q => z x (n i hi u h) p q
      rcases shared_or_mixed j k with ⟨u,h,l⟩|jk
      · exact (incident reg vj vk ne.2.2 h l).mono fun _ z _ _ _ x n _ p q => z x (n j hj u h) p q
      exact (thin_three vi vj vk (reg.tri_ne i j k ij ik jk)).mono fun _ z _ _ _ x _ => z x
    · exact Eventually.of_forall fun _ i j k => (ne ⟨i,j,k⟩).elim
  filter_upwards [old,new,tri'] with g h i j
  exact ⟨h,i,j⟩

def Lifted (a : Board) (E : Finset (Edge ι)) (f : Sites ι) (b : Edge ι → P)
    (g : Sites ι) :=
  Clear a E f b g ∧ ∀ e ∈ E, ConvexFour (g (left e)) (mid f e) (b e) (g (right e))

theorem lift_inside {Z : Sites ι → Prop} (openZ : ∀ᶠ g in 𝓝 (site f), Z g)
    (reg : Regular f) (r : Reach D a)
    (fixed : ∀ e ∈ E, mid f e ∈ a.maker ∧ b e ∈ a.maker ∧ Between f e (b e)) :
    ∃ g, ∀ᶠ p in 𝓝 g, Lifted a E f b p ∧ Z p := by
  have ct : Continuous (raise f) := by unfold raise; fun_prop
  have h := ct.tendsto 0
  rw [show raise f 0 = site f by funext i; simp [raise]] at h
  have u := h.eventually ((clear_near reg r fixed).and openZ).eventually_nhds
  obtain ⟨t,ht,w⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (u.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨raise f t,?_⟩
  have four : ∀ᶠ p in 𝓝 (raise f t), ∀ e ∈ E, ConvexFour (p (left e)) (mid f e) (b e) (p (right e)) :=
    (E.finite_toSet.eventually_all.mpr fun e he =>
    around_convex (raised_four reg (fixed e he).2.2 ht))
  filter_upwards [w,four] with g a c
  exact ⟨⟨a.1,c⟩,a.2⟩

theorem lift (reg : Regular f) (r : Reach D a)
    (fixed : ∀ e ∈ E, mid f e ∈ a.maker ∧ b e ∈ a.maker ∧ Between f e (b e)) :
    ∃ g, ∀ᶠ p in 𝓝 g, Lifted a E f b p := by
  obtain ⟨g,h⟩ := lift_inside (Z := fun _ => True) (Eventually.of_forall fun _ => trivial) reg r fixed
  exact ⟨_,h.mono fun _ v => v.1⟩

/-- Realize an open constraint on an entire finite family. After each point
the remaining choices still have an open neighborhood, whatever the replies. -/
theorem realize {α : Type} (I : Finset α) (r : Reach D a) (g : α → P) (F : (α → P) → Prop)
    (nb : ∀ᶠ p in 𝓝 g, F p) :
    ∃ d p, Reach D d ∧ Grows s a d I.card ∧ F p ∧
      (∀ i ∉ I, p i = g i) ∧ d.maker = a.maker ∪ p '' (I : Set α) := by
  classical
  induction I using Finset.induction_on generalizing a g with
  | empty => exact ⟨a,g,r,Grows.zero ..,nb.self_of_nhds,fun _ _ => rfl,by simp⟩
  | @insert i I ni ih =>
    have ct : Continuous (fun x => Function.update g i x) := by
      apply continuous_pi
      intro j
      by_cases h : j = i
      · subst j; simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne h]; exact continuous_const
    have c := ct.tendsto (g i)
    simp only [Function.update_eq_self] at c
    obtain ⟨x,l,m⟩ := pick_generic (generic_legal r.fin r.gp) (c.eventually nb.eventually_nhds)
    obtain ⟨b,rb,u,k⟩ := r.play l
    obtain ⟨d,p,rd,v,h,y,z⟩ := ih rb _ m
    rw [Finset.card_insert_of_notMem ni,add_comm]
    refine ⟨d,p,rd,u.trans v rd.fin,h,?_,?_⟩
    · intro j hj
      obtain ⟨ne,out⟩ := not_or.mp (mt Finset.mem_insert.mpr hj)
      rw [y j out,Function.update_of_ne ne]
    · rw [z,k,Finset.coe_insert,image_insert_eq,y i ni,Function.update_self,union_insert,insert_union]

#print axioms lift
#print axioms realize
end Polygon
