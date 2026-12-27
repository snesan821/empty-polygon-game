import Lines
noncomputable section
namespace Polygon
open Set

/-- Reachable boards under a hypothetical defense. The strategy need not
give identical responses at the same board reached via two histories. -/
structure Defense (s k : ℕ) where
  σ : Strategy
  win : Defends (fun _ => s) k σ

variable {s k : ℕ} {D : Defense s k} {a b c : Board} {p : P} {m n : ℕ}

def Reach (D : Defense s k) (a : Board) := ∃ h, Follows D.σ h ∧ board h = a

theorem Defense.start (D : Defense s k) : Reach D Polygon.start := ⟨[],.nil,rfl⟩

theorem play_all (a : Board) (p : P) : (a.play p).all = insert p a.all :=
  insert_union ..

theorem reply_all (a : Board) (R : Finset P) : (a.reply R).all = a.all ∪ ↑R :=
  (union_assoc ..).symm

theorem Reach.valid (h : Reach D a) : a.all.Finite ∧ GP a.all ∧ Disjoint a.maker a.breaker := by
  obtain ⟨l,hl,rfl⟩ := h
  induction hl with
  | nil => simp [board,start,Board.all,GP]
  | @step l d prev leg ih =>
    have hr := (D.win _ prev _ leg).2
    rw [board,reply_all,play_all]
    refine ⟨(ih.1.insert _).union (Finset.finite_toSet _),by rw [← play_all]; exact hr.2.2,?_⟩
    apply Set.disjoint_left.mpr
    intro x hx hb
    rcases hb with hb|hb
    · rcases hx with hx|hx
      · exact leg.1 (Or.inr (hx ▸ hb))
      · exact Set.disjoint_left.mp ih.2.2 hx hb
    · exact Set.disjoint_left.mp hr.2.1 (Or.inl hx) hb

theorem Reach.fin (h : Reach D a) : a.all.Finite := h.valid.1
theorem Reach.gp (h : Reach D a) : GP a.all := h.valid.2.1

/-- A stretch of play, with at most n rounds. -/
structure Grows (s : ℕ) (a b : Board) (n : ℕ) : Prop where
  maker : a.maker ⊆ b.maker
  breaker : a.breaker ⊆ b.breaker
  points : (b.all \ a.all).ncard ≤ n*(s+1)
  replies : (b.breaker \ a.breaker).ncard ≤ n*s

theorem Grows.sub (h : Grows s a b n) : a.all ⊆ b.all :=
  union_subset_union h.maker h.breaker

theorem Grows.zero (s : ℕ) (a : Board) : Grows s a a 0 :=
  ⟨Subset.rfl,Subset.rfl,by simp,by simp⟩

theorem diff_bound {A B C : Set P} (bc : B ⊆ C) (fc : C.Finite) :
    (C \ A).ncard ≤ (B \ A).ncard + (C \ B).ncard := by
  have h : C \ A ⊆ B \ A ∪ C \ B := by
    intro x hx
    by_cases e : x ∈ B
    · exact Or.inl ⟨e,hx.2⟩
    · exact Or.inr ⟨hx.1,e⟩
  exact (ncard_le_ncard h ((fc.subset bc).sdiff.union fc.sdiff)).trans (ncard_union_le ..)

theorem Grows.trans (u : Grows s a b n) (v : Grows s b c m) (f : c.all.Finite) :
    Grows s a c (n+m) := by
  refine ⟨u.maker.trans v.maker,u.breaker.trans v.breaker,?_,?_⟩
  · rw [add_mul]
    exact (diff_bound v.sub f).trans (Nat.add_le_add u.points v.points)
  · rw [add_mul]
    exact (diff_bound v.breaker (f.subset subset_union_right)).trans (Nat.add_le_add u.replies v.replies)

theorem Grows.size (u : Grows s a b n) :
    b.all.ncard ≤ a.all.ncard + n*(s+1) := by
  have h := ncard_union_le a.all (b.all \ a.all)
  rw [union_sdiff_cancel u.sub] at h
  exact h.trans (Nat.add_le_add_left u.points _)

theorem Reach.deny (h : Reach D a) (q : Legal a.all p) : ¬ Hole k (a.play p) := by
  obtain ⟨l,hl,rfl⟩ := h
  exact (D.win _ hl _ q).1

theorem Reach.play (h : Reach D a) (q : Legal a.all p) :
    ∃ b, Reach D b ∧ Grows s a b 1 ∧ b.maker = insert p a.maker := by
  obtain ⟨l,hl,rfl⟩ := h
  let a := board l
  let R := D.σ l p
  have hr : R.card ≤ s := (D.win _ hl _ q).2.1
  refine ⟨(a.play p).reply R,⟨_,.step hl q,rfl⟩,
    ⟨subset_insert ..,subset_union_left,?_,?_⟩,rfl⟩
  · rw [reply_all,play_all,one_mul]
    have sub : (insert p a.all ∪ ↑R) \ a.all ⊆ insert p (R : Set P) := by
      rintro x ⟨(hx|hx)|hx,ne⟩
      · exact Or.inl hx
      · exact (ne hx).elim
      · exact Or.inr hx
    exact (ncard_le_ncard sub).trans ((ncard_insert_le _ _).trans
      (by simpa using Nat.add_le_add_right hr 1))
  · have sub : (a.breaker ∪ ↑R) \ a.breaker ⊆ (R : Set P) :=
      fun _ hx => Or.resolve_left hx.1 hx.2
    rw [one_mul]; exact (ncard_le_ncard sub).trans (by simp [hr])

/-- Deleting vertices preserves a hole, including exclusion of deleted vertices. -/
theorem Hole.smaller (h : Hole k a) (lo : 3 ≤ n) (hi : n ≤ k) : Hole n a := by
  obtain ⟨_,H,hk,sub,v,emp⟩ := h
  obtain ⟨J,j,hj⟩ := Finset.exists_subset_card_eq (hi.trans_eq hk.symm)
  have le : (J : Set P) ⊆ ↑H := j
  refine ⟨lo,J,hj,le.trans sub,?_,Set.Subset.antisymm ?_ ?_⟩
  · intro x hx z; exact v x (le hx) (convexHull_mono (sdiff_subset_sdiff le Subset.rfl) z)
  · rintro x ⟨hx,old⟩
    have xh : x ∈ (H : Set P) := emp ▸ (show x ∈ convexHull ℝ (H : Set P) ∩ a.all from
      ⟨convexHull_mono le hx,old⟩)
    by_contra e
    exact v x xh (convexHull_mono (show (J : Set P) ⊆ (H : Set P) \ {x} from
      fun _ hy => ⟨le hy,fun eq => e (eq ▸ hy)⟩) hx)
  · exact fun _ hx => ⟨subset_convexHull ℝ _ hx,Or.inl (sub (le hx))⟩

theorem Wins.larger (h : Wins s n) (lo : 3 ≤ n) (hi : n ≤ k) : Wins s k := by
  obtain ⟨σ,w⟩ := h
  exact ⟨σ,fun l hl d hd => ⟨fun f => (w l hl d hd).1 (f.smaller lo hi),(w l hl d hd).2⟩⟩

#print axioms Reach.play
#print axioms Wins.larger
end Polygon
