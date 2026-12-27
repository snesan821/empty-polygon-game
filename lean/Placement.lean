import Lines
noncomputable section
namespace Polygon
open Set Filter Topology

structure Table (o : ℝ) (M B : Set P) : Prop where
  fin : (M ∪ B).Finite
  gp : GP (M ∪ B)
  pole : ((0,o) : P) ∉ M ∪ B
  dis : Disjoint M B

structure More (o : ℝ) (M B C : Set P) (n : ℕ) : Prop extends Table o M C where
  sub : B ⊆ C
  cost : (C \ B).ncard ≤ n

-- An old interval only needs attention if a *new* single line appears in it.
def Quiet (o : ℝ) (M B C : Set P) :=
  ∀ t, Single o (M ∪ C) t → Single o (M ∪ B) t

variable {o t : ℝ} {M B C D : Set P} {n m : ℕ}

theorem More.trans (h : More o M B C n) (k : More o M C D m) :
    More o M B D (n+m) := by
  have f := k.fin.subset (show D ⊆ M ∪ D from subset_union_right)
  refine ⟨k.toTable,h.sub.trans k.sub,?_⟩
  have s : D \ B ⊆ (C \ B) ∪ (D \ C) := by
    intro a ha
    by_cases e : a ∈ C
    · exact Or.inl ⟨e,ha.2⟩
    · exact Or.inr ⟨ha.1,e⟩
  exact (ncard_le_ncard s (((f.subset k.sub).sdiff).union f.sdiff)).trans
    ((ncard_union_le _ _).trans (Nat.add_le_add h.cost k.cost))

theorem More.weaken (h : More o M B C n) (e : n ≤ m) : More o M B C m :=
  { h with cost := h.cost.trans e }

theorem More.batch (h : More o M B C n) :
    ∃ r, Batch n (M ∪ B) r ∧ B ∪ (r : Set P) = C := by
  have f := h.fin.subset (show C \ B ⊆ M ∪ C from fun _ hx => Or.inr hx.1)
  refine ⟨f.toFinset,?_⟩
  unfold Batch
  rw [Finite.coe_toFinset]
  have eq : B ∪ (C \ B) = C := union_sdiff_cancel h.sub
  refine ⟨⟨by rw [← ncard_eq_toFinset_card _ f]; exact h.cost,?_,?_⟩,eq⟩
  · apply Set.disjoint_left.mpr
    rintro a (ha|ha) hx
    · exact Set.disjoint_left.mp h.dis ha hx.1
    · exact hx.2 ha
  · rw [union_assoc,eq]; exact h.gp

theorem Table.zero (h : Table o M B) : More o M B B 0 :=
  ⟨h,Subset.rfl,by simp⟩

theorem Table.add (h : Table o M B) {a : P} (ha : Legal (M ∪ B) a)
    (ne : a ≠ (0,o)) : More o M B (insert a B) 1 := by
  have eq : M ∪ insert a B = insert a (M ∪ B) := by rw [union_insert]
  refine ⟨⟨by rw [eq]; exact h.fin.insert _,by rw [eq]; exact ha.2,
    by rw [eq]; exact fun e => (mem_insert_iff.mp e).elim (Ne.symm ne) h.pole,?_⟩,
    subset_insert _ _,?_⟩
  · apply Set.disjoint_left.mpr
    rintro x hx (rfl|k)
    · exact ha.1 (Or.inl hx)
    · exact Set.disjoint_left.mp h.dis hx k
  · have s : insert a B \ B ⊆ {a} := fun _ hx => (mem_insert_iff.mp hx.1).resolve_right hx.2
    exact (ncard_le_ncard s).trans (by simp)

theorem Quiet.trans (h : Quiet o M B C) (k : Quiet o M C D) :
    Quiet o M B D := fun t s => h t (k t s)

theorem single_old {a : P} (ha : Y o a ≠ 0) (h : Single o (M ∪ insert a B) t)
    (ne : t ≠ dir o a) : Single o (M ∪ B) t := by
  rw [union_insert] at h
  exact ⟨h.1.sub (subset_insert ..),fun u => h.2 (u.add (fun l => ne ((on_iff ha).mp l).symm))⟩

theorem quiet_full {a : P} (ha : Y o a ≠ 0)
    (full : ¬ Room o (M ∪ insert a B) (dir o a)) : Quiet o M B (insert a B) :=
  fun _ h => single_old ha h (fun e => full (e ▸ h.1))

theorem pair_quiet {a b : P} (ha : Y o a ≠ 0) (hb : Y o b ≠ 0)
    (ea : dir o a = t) (eb : dir o b = t) (ne : a ≠ b) : Quiet o M B (insert b (insert a B)) := by
  intro s hs
  have diff : s ≠ t := by
    rintro rfl
    exact ne (hs.1 ⟨Or.inr (Or.inr (Or.inl rfl)),(on_iff ha).mpr ea⟩
      ⟨Or.inr (Or.inl rfl),(on_iff hb).mpr eb⟩)
  exact single_old ha (single_old hb hs (by rwa [eb])) (by rwa [ea])

/-- Regions permit every sufficiently close prescribed line. The sign of
the height is fixed as well, so tilt toward a specified side is meaningful. -/
theorem region_lines {c : P} {q : ℝ} {U : Set P} (hc : Y o c ≠ 0)
    (hq : q ≠ 0) (hU : U ∈ 𝓝 (0 : P)) :
    ∀ᶠ t in 𝓝 (dir o c), ∀ S : Set P, S.Finite → GP S → Room o S t →
      ∃ g, Legal S g ∧ 0 < Y o g*Y o c ∧ dir o g = t ∧ Region o c q U g := by
  have v : ∀ᶠ e : ℝ in 𝓝 0, ((0,e) : P) ∈ interior U ∧ 0 < (Y o c+e*q)*Y o c := by
    apply Eventually.and
    · exact (show Continuous (fun e : ℝ => ((0,e) : P)) by fun_prop).continuousAt
        (x := 0) (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hU))
    · apply strict (by fun_prop); simpa using mul_self_pos.mpr hc
  obtain ⟨e,he,⟨eu,es⟩,_⟩ := choose_offset ∅ finite_empty (m := 0) (k := 1) one_ne_zero
    (D := fun e => ((0,e) : P) ∈ interior U ∧ 0 < (Y o c+e*q)*Y o c) (v.mono fun _ hv _ => hv)
  let y := Y o c+e*q
  have ye : (y-Y o c)/q = e := by simp [y,hq]
  have yn : y ≠ Y o c := by simp [y, he.ne',hq]
  -- Use an interior neighborhood even if U itself isn't open.
  have eu' : ((0,e) : P) ∈ interior U := by exact eu
  have a : ∀ᶠ p : P in 𝓝 (dir o c,y), params o c q p.1 p.2 ∈ U ∧
      p.2 ≠ Y o c ∧ 0 < p.2*Y o c ∧ 0 < (p.2-Y o c)/q := by
    have ct : ContinuousAt (fun p : P => params o c q p.1 p.2) (dir o c,y) := by
      unfold params; fun_prop (disch := simp [ye,he.ne'])
    refine Eventually.and ?_ ?_
    · apply ct.eventually
      exact mem_interior_iff_mem_nhds.mp (by simpa [params,ye] using eu')
    · refine Eventually.and ?_ (Eventually.and ?_ ?_)
      · exact (isClosed_singleton.isOpen_compl.preimage continuous_snd).eventually_mem yn
      · apply strict (by fun_prop); exact es
      · apply strict (by fun_prop); rwa [ye]
  obtain ⟨I,hI,J,hJ,ok⟩ := split_nb (F := fun t y => params o c q t y ∈ U ∧
      y ≠ Y o c ∧ 0 < y*Y o c ∧ 0 < (y-Y o c)/q) a
  filter_upwards [hI] with t ht S fin gp room
  obtain ⟨z,hz,mem,out⟩ := choose_offset _ (finite_illegal fin gp room) (m := y) one_ne_zero
    (D := fun z => y+z*1 ∈ J) (by
      have a := (show Continuous (fun z : ℝ => y+z*1) by fun_prop).tendsto 0
      exact (a.eventually (show ∀ᶠ x in 𝓝 (y+0*1), x ∈ J by simpa using hJ)).mono
        fun _ e _ => e)
  obtain ⟨hu,ne,s,p⟩ := ok _ ht _ mem
  exact ⟨_,not_not.mp out,by rw [Y_ray]; exact s,dir_ray (left_ne_zero_of_mul s.ne'),
    _,hu,p,guard_params hc hq ne⟩

#print axioms region_lines
end Polygon
