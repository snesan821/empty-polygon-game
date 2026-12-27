import Layout
noncomputable section
namespace Polygon
open Set

def earlier (M : Set P) (b : P → ℕ) (c : P) := {a | a ∈ M ∧ b a < b c}
def fence (o : ℝ) : Set P := {(-1,o),(1,o)}

structure Frame (o : ℝ) (M B : Set P) where
  table : Table o M B
  bar : fence o ⊆ B
  live : ∀ c ∈ M, Y o c ≠ 0
  filled : ∀ c ∈ M, ¬ Room o (M ∪ B) (dir o c)
  born : P → ℕ
  age : ℕ
  past : ∀ c ∈ M, born c < age
  unique : Set.InjOn born M
  radius : P → ℝ
  layout : Layout o M (earlier M born) M B radius

variable {o : ℝ} {M B C : Set P} {c d : P}

theorem Frame.diff (F : Frame o M B) (cm : c ∈ M) (dm : d ∈ M) (ne : d ≠ c) :
    dir o d ≠ dir o c := by
  intro e
  exact F.layout.avoid cm d dm ne (by rw [e]; exact center_mem (F.layout.atC c cm).pos)

theorem Frame.anchors (F : Frame o M B) (cm : c ∈ M) :
    Anchors o c (earlier M F.born c) := by
  have neq (a : P) (ha : a ∈ earlier M F.born c) : a ≠ c :=
    fun e => ha.2.ne (congrArg F.born e)
  exact ⟨F.live c cm,F.table.fin.subset (fun _ h => Or.inl h.1),
    fun a h => F.live a h.1,fun a h => X_ne (F.live a h.1) (F.diff cm h.1 (neq a h)),
    fun a ha b hb ne => F.table.gp _ (Or.inl cm) _ (Or.inl ha.1) _ (Or.inl hb.1)
      (neq a ha).symm ne (neq b hb).symm⟩

theorem Frame.protected (F : Frame o M B) : Nonempty (Protected ⟨M,B⟩) := by
  refine ⟨⟨F.born,F.unique,label o,?_,?_⟩⟩
  · intro c cm d dm ne
    exact label_flip (F.live _ cm) (F.live _ dm) (F.diff cm dm (Ne.symm ne))
  intro c cm a ha b hb ab ac bc d dm ne diff
  obtain ⟨first,second⟩ := (F.layout.atC _ cm).post.1 a ⟨ha,ac⟩ b ⟨hb,bc⟩ ab
  have off (x : P) (h : x ∈ M) (e : x ≠ c) := X_ne (F.live x h) (F.diff cm h e)
  have ha' := off a ha (fun e => ac.ne (congrArg F.born e))
  have hb' := off b hb (fun e => bc.ne (congrArg F.born e))
  have hd := off d dm (Ne.symm ne)
  by_cases m : label o c a = label o c b
  · have r := lt_of_not_ge (show ¬ |dir o d-dir o c| ≤ F.radius c from
      F.layout.avoid cm d dm (Ne.symm ne))
    exact Or.inr (second d (F.live _ dm) r.le (across (F.live _ cm) ha' hd diff)
      (across (F.live _ cm) hb' hd (m ▸ diff)))
  · exact Or.inl (first (across (F.live _ cm) ha' hb' m))

theorem Frame.arrival (F : Frame o M B) (leg : Legal (M ∪ B) d) :
    Table o (insert d M) B ∧ Anchors o d M ∧ ∀ c ∈ M, dir o d ≠ dir o c := by
  have yd : Y o d ≠ 0 := by
    intro e
    have u : ((-1,o) : P) ∈ M ∪ B := Or.inr (F.bar (Or.inl rfl))
    have v : ((1,o) : P) ∈ M ∪ B := Or.inr (F.bar (Or.inr rfl))
    apply leg.2 _ (Or.inr u) _ (Or.inr v) _ (Or.inl rfl) (by simp; norm_num)
      (fun h => leg.1 (h ▸ v)) (fun h => leg.1 (h ▸ u))
    unfold Y at e
    simp [turn,e]
  have ne (c : P) (cm : c ∈ M) : dir o d ≠ dir o c :=
    fun h => F.filled _ cm (leg.room ((on_iff yd).mpr h))
  have t : Table o (insert d M) B := by
    refine ⟨by rw [insert_union]; exact F.table.fin.insert _,
      by rw [insert_union]; exact leg.2,?_,?_⟩
    · rw [insert_union]
      exact fun h => (mem_insert_iff.mp h).elim
        (fun e => yd (by rw [← e]; simp [Y])) F.table.pole
    · apply Set.disjoint_left.mpr
      rintro _ (rfl|h) k
      · exact leg.1 (Or.inr k)
      · exact Set.disjoint_left.mp F.table.dis h k
  exact ⟨t,⟨yd,F.table.fin.subset subset_union_left,F.live,
    fun a ha => X_ne (F.live _ ha) (ne a ha).symm,
    fun a ha b hb ab => leg.2 d (Or.inl rfl) a (Or.inr (Or.inl ha)) b
      (Or.inr (Or.inl hb)) (fun e => leg.1 (Or.inl (e.symm ▸ ha))) ab
      (fun e => leg.1 (Or.inl (e.symm ▸ hb)))⟩,ne⟩

theorem Frame.extend (F : Frame o M B) (leg : Legal (M ∪ B) d)
    (yd : Y o d ≠ 0) {r : P → ℝ} {u : ℝ} (mc : More o (insert d M) B C 4)
    (l : Layout o M (earlier M F.born) (insert d M) C r)
    (full : ¬ Room o (insert d M ∪ C) (dir o d))
    (st : Station o d M (insert d M) C u)
    (gap : ∀ t ∈ Band (dir o d) u, Outside o M r t) :
    Nonempty (Frame o (insert d M) C) := by
  classical
  let b (x : P) := if x = d then F.age else F.born x
  let s (x : P) := if x = d then u else r x
  have nd {x : P} (h : x ∈ M) : x ≠ d := fun e => leg.1 (Or.inl (e ▸ h))
  have old {x : P} (h : x ∈ M) : b x = F.born x := ite_eq_right (nd h)
  have os {x : P} (h : x ∈ M) : s x = r x := ite_eq_right (nd h)
  have bd : b d = F.age := by simp [b]
  have sd : s d = u := by simp [s]
  have past {x : P} (h : x ∈ M) : b x < b d := by rw [bd,old h]; exact F.past x h
  refine ⟨⟨mc.toTable,F.bar.trans mc.sub,?_,?_,b,F.age+1,?_,?_,s,⟨?_,?_⟩⟩⟩
  · rintro _ (rfl|h)
    · exact yd
    · exact F.live _ h
  · rintro _ (rfl|h)
    · exact full
    · exact fun w => F.filled _ h (w.sub (union_subset_union (subset_insert ..) mc.sub))
  · rintro _ (rfl|h)
    · rw [bd]; omega
    · rw [old h]; exact Nat.lt_succ_of_lt (F.past _ h)
  · rintro a (rfl|ha) e (rfl|he) eq
    · rfl
    · exact ((past he).ne eq.symm).elim
    · exact ((past ha).ne eq).elim
    · rw [old ha,old he] at eq; exact F.unique ha he eq
  · rintro a (h|ha)
    · change a = d at h; subst a
      have eq : earlier (insert d M) b d = M := by
        ext x
        exact ⟨fun k => (mem_insert_iff.mp k.1).resolve_left
          (fun e => k.2.ne (congrArg b e)),fun h => ⟨Or.inr h,past h⟩⟩
      rw [eq,sd]; exact st
    · have eq : earlier (insert d M) b a = earlier M F.born a := by
        ext x
        constructor
        · rintro ⟨rfl|h,lt⟩
          · exact ((past ha).not_ge lt.le).elim
          · rw [old h,old ha] at lt; exact ⟨h,lt⟩
        · rintro ⟨h,lt⟩
          exact ⟨Or.inr h,by rw [old h,old ha]; exact lt⟩
      rw [eq,os ha]; exact l.atC _ ha
  · rintro a (rfl|ha) e (rfl|he) ne
    · contradiction
    · rw [sd,os he]; exact Set.disjoint_left.mpr fun _ h k => gap _ h _ he k
    · rw [sd,os ha]; exact Set.disjoint_left.mpr fun _ h k => gap _ k _ ha h
    · rw [os ha,os he]; exact l.apart _ ha _ he ne

theorem Frame.step (F : Frame o M B) (leg : Legal (M ∪ B) d) :
    ∃ C, More o (insert d M) B C 4 ∧ Nonempty (Frame o (insert d M) C) := by
  obtain ⟨T,H,diff⟩ := F.arrival leg
  obtain ⟨E,r,m,l,out,ticket⟩ : ∃ E r, More o (insert d M) B E 2 ∧
      Layout o M (earlier M F.born) (insert d M) E r ∧ Outside o M r (dir o d) ∧
      Ticket o d M E := by
    by_cases h : Outside o M F.radius (dir o d)
    · exact prepare_outside F.layout h T H
    · unfold Outside at h
      push Not at h
      obtain ⟨c,cm,hit⟩ := h
      exact prepare_inside F.layout cm hit T H (F.anchors cm) leg (F.filled _ cm) (diff _ cm)
  obtain ⟨C,u,w,k,f,st,gap⟩ := complete l out m.toTable H ticket
  exact ⟨C,m.trans w,F.extend leg H.center (m.trans w) k f st gap⟩

#print axioms Frame.step
#print axioms Frame.protected
end Polygon
