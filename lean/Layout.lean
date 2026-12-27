import Collision
noncomputable section
namespace Polygon
open Set Filter Topology

-- D indexes the old centres. M also includes the incoming point during a turn.
structure Layout (o : ℝ) (D : Set P) (A : P → Set P) (M B : Set P) (r : P → ℝ) : Prop where
  atC : ∀ c ∈ D, Station o c (A c) M B (r c)
  apart : ∀ c ∈ D, ∀ a ∈ D, c ≠ a →
    Disjoint (Band (dir o c) (r c)) (Band (dir o a) (r a))

def Outside (o : ℝ) (D : Set P) (r : P → ℝ) (t : ℝ) :=
  ∀ c ∈ D, t ∉ Band (dir o c) (r c)

variable {o : ℝ} {D M B C : Set P} {c d : P} {A : P → Set P} {r : P → ℝ}

theorem center_mem {x r : ℝ} (hr : 0 < r) : x ∈ Band x r :=
  show |x-x| ≤ r by simpa using hr.le

theorem Layout.avoid (L : Layout o D A M B r) (cm : c ∈ D)
    (a : P) (am : a ∈ D) (ne : a ≠ c) : dir o a ∉ Band (dir o c) (r c) :=
  fun h => Set.disjoint_left.mp (L.apart a am c cm ne) (center_mem (L.atC a am).pos) h

theorem Outside.around {t : ℝ} (h : Outside o D r t) (fin : D.Finite) :
    ∀ᶠ s in 𝓝 t, Outside o D r s := by
  unfold Outside
  refine fin.eventually_all.mpr fun c hc => ?_
  exact (isClosed_le (show Continuous (fun s : ℝ => |s-dir o c|) by fun_prop)
    (continuous_const (y := r c))).isOpen_compl.eventually_mem (h _ hc)

theorem choose_band {t : ℝ} {F : ℝ → Prop} (h : ∀ᶠ s in 𝓝 t, F s) :
    ∃ u, 0 < u ∧ ∀ s ∈ Band t u, F s := by
  obtain ⟨ε,p,m⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨ε/2,half_pos p,fun _ hs => m (by rw [Real.dist_eq]; exact lt_of_le_of_lt hs (half_lt_self p))⟩

theorem Layout.shrink (L : Layout o M A M B r) (cm : c ∈ M)
    (hit : dir o d ∈ Band (dir o c) (r c)) (yd : Y o d ≠ 0)
    (sub : B ⊆ C) (q : Quiet o (insert d M) B C)
    {u : ℝ} (ur : u < r c) (out : dir o d ∉ Band (dir o c) u)
    (new : Station o c (A c) (insert d M) C u) :
    ∃ s, Layout o M A (insert d M) C s ∧ Outside o M s (dir o d) := by
  classical
  let s (a : P) := if a = c then u else r a
  have sm (a : P) : Band (dir o a) (s a) ⊆ Band (dir o a) (r a) := by
    intro t h
    by_cases e : a = c
    · subst a; simp only [s,ite_true] at h; exact le_trans h ur.le
    · simpa [s,e] using h
  have outside : Outside o M s (dir o d) := by
    intro a ha e
    by_cases ac : a = c
    · subst a; exact out (by simpa [s] using e)
    exact Set.disjoint_left.mp (L.apart a ha c cm ac) (sm _ e) hit
  refine ⟨s,⟨?_,fun a ha b hb ne => (L.apart a ha b hb ne).mono (sm a) (sm b)⟩,outside⟩
  intro a ha
  by_cases ac : a = c
  · subst a; simpa [s] using new
  simp only [s,ite_eq_right ac]
  refine (L.atC a ha).move sub ?_
  intro t ht k
  have old := q _ k
  rw [insert_union,← union_insert] at old
  exact single_old yd old (by rintro rfl; exact Set.disjoint_left.mp (L.apart a ha c cm ac) ht hit)

theorem prepare_inside (L : Layout o M A M B r) (cm : c ∈ M)
    (hit : dir o d ∈ Band (dir o c) (r c))
    (T : Table o (insert d M) B) (H : Anchors o d M) (hc : Anchors o c (A c))
    (leg : Legal (M ∪ B) d) (full : ¬ Room o (M ∪ B) (dir o c))
    (ne : dir o d ≠ dir o c) :
    ∃ C s, More o (insert d M) B C 2 ∧ Layout o M A (insert d M) C s ∧
      Outside o M s (dir o d) ∧ Ticket o d M C := by
  have onD := (on_iff H.center).mpr (rfl : dir o d = dir o d)
  have room := leg.room onD
  by_cases free : Free o (M ∪ B) (dir o d)
  · have h : ∀ᶠ t in 𝓝 (dir o c), |t-dir o c| < r c ∧ |t-dir o c| < |dir o d-dir o c| ∧
        (t ≠ dir o c → Free o (insert d M ∪ B) t) := by
      refine Eventually.and ?_ (Eventually.and ?_ (free_around T.fin T.pole _))
      · apply IsOpen.eventually_mem (isOpen_lt (show Continuous (fun t : ℝ => |t-dir o c|) by fun_prop)
          (continuous_const (y := r c)))
        simpa using (L.atC c cm).pos
      · apply IsOpen.eventually_mem (isOpen_lt (show Continuous (fun t : ℝ => |t-dir o c|) by fun_prop)
          (continuous_const (y := |dir o d-dir o c|)))
        simpa using abs_pos.mpr (sub_ne_zero.mpr ne)
    obtain ⟨u,p,a⟩ := choose_band h
    have edge := a (dir o c+u) (by show |dir o c+u-dir o c| ≤ u; simp [abs_of_pos p])
    rw [add_sub_cancel_left,abs_of_pos p] at edge
    obtain ⟨C,mc,q,keep,post⟩ := renew T hc (L.atC c cm).post.2 p
    have st : Station o c (A c) (insert d M) C u := by
      refine Station.clean p post ?_
      intro t ht k
      have sub : M ∪ B ⊆ insert d M ∪ C := union_subset_union (subset_insert ..) mc.sub
      exact (q _ k).2 ((a _ ht).2.2 (fun e => full (e ▸ k.1.sub sub)))
    obtain ⟨s,l,v⟩ := L.shrink cm hit H.center mc.sub q edge.1 edge.2.1.not_ge st
    -- A pair used to renew c must not occupy the incoming line.
    have fresh : Room o (insert d M ∪ C) (dir o d) := by
      apply keep
      rw [insert_union]
      exact ⟨free.insert d,fun e => e d (Or.inl rfl) onD⟩
    exact ⟨C,s,mc,l,v,Or.inl fresh⟩
  · obtain ⟨C,m,q,b,u,ur,out,new⟩ := collision T H hc.center (L.avoid cm) hit ne
      (L.atC c cm) ⟨room,free⟩ leg
    obtain ⟨s,l,v⟩ := L.shrink cm hit H.center m.sub q ur out new
    exact ⟨C,s,m,l,v,Or.inr b⟩

theorem prepare_outside (L : Layout o M A M B r) (out : Outside o M r (dir o d))
    (T : Table o (insert d M) B) (H : Anchors o d M) :
    ∃ C s, More o (insert d M) B C 2 ∧ Layout o M A (insert d M) C s ∧
      Outside o M s (dir o d) ∧ Ticket o d M C := by
  have keep (a : P) (ha : a ∈ M) (s : ℝ) (hs : s ∈ Band (dir o a) (r a))
      (k : Single o (insert d M ∪ B) s) : Single o (M ∪ B) s := by
    rw [insert_union,← union_insert] at k
    exact single_old H.center k (fun e => out _ ha (e ▸ hs))
  by_cases rm : Room o (insert d M ∪ B) (dir o d)
  · exact ⟨B,r,T.zero.weaken (by decide),
      ⟨fun a ha => (L.atC a ha).move Subset.rfl (keep a ha),L.apart⟩,out,Or.inl rm⟩
  obtain ⟨t,free,ne,_,e,clear⟩ := fresh_side T one_ne_zero
    ((out.around H.fin).and (clear_around H))
  obtain ⟨w,m,_,y,dw,cov⟩ := T.near_guard H (clear ne) free.room
  -- The new single is outside all old intervals.
  refine ⟨_,r,m.weaken (by decide),⟨?_,L.apart⟩,out,Or.inr ⟨?_,t,ne,w,Or.inl rfl,cov⟩⟩
  · intro a ha
    refine (L.atC a ha).move m.sub ?_
    intro u hu k
    exact keep a ha u hu (single_old y k (fun eq => e _ ha (eq.trans dw ▸ hu)))
  · exact fun h => rm (h.sub (union_subset_union Subset.rfl m.sub))

/-- At most two more points suffice for the new centre. -/
theorem complete (L : Layout o M A (insert d M) B r) (out : Outside o M r (dir o d))
    (T : Table o (insert d M) B) (H : Anchors o d M) (ticket : Ticket o d M B) :
    ∃ C u, More o (insert d M) B C 2 ∧ Layout o M A (insert d M) C r ∧
      ¬ Room o (insert d M ∪ C) (dir o d) ∧ Station o d M (insert d M) C u ∧
      ∀ t ∈ Band (dir o d) u, Outside o M r t := by
  obtain ⟨u,p,h⟩ := choose_band ((out.around H.fin).and (free_around T.fin T.pole _))
  have avoid := fun t ht => (h t ht).2
  have gap := fun t ht => (h t ht).1
  rcases ticket with room|⟨full,t,ne,w,hw,cov⟩
  · obtain ⟨C,m,f,st,s⟩ := install_empty T H (Or.inl rfl) room p avoid
    refine ⟨C,u,m,⟨?_,L.apart⟩,f,st,gap⟩
    intro a ha
    exact (L.atC a ha).move m.sub fun x hx k => (s x k).resolve_left (fun e => gap x e a ha hx)
  · obtain ⟨C,m,q,post⟩ := finish_tilted T H p ne hw cov
    have f : ¬ Room o (insert d M ∪ C) (dir o d) :=
      fun h => full (h.sub (union_subset_union Subset.rfl m.sub))
    refine ⟨C,u,m,⟨fun a ha => (L.atC a ha).move m.sub (fun x _ => q x),L.apart⟩,
      f,Station.clean p post ?_,gap⟩
    intro s hs k
    exact (q s k).2 (avoid s hs (fun e => f (e ▸ k.1)))

#print axioms prepare_inside
#print axioms complete
end Polygon
