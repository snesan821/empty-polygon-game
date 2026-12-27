import Frame
noncomputable section
namespace Polygon
open Set

-- Before applying the generic turn theorem, book two of the first four
-- replies. The chosen pole depends only on the first Maker point.
def seed (o : ℝ) : Frame o ∅ (fence o) where
  table := by
    rw [show Table o ∅ (fence o) = Table o ∅ {(-1,o),(1,o)} from rfl]
    constructor
    · simp
    · simp only [empty_union]
      rintro _ (rfl|rfl) _ (rfl|rfl) _ (rfl|rfl) ab bc ac <;> contradiction
    · simp
    · simp
  bar := Subset.rfl
  live := by simp
  filled := by simp
  born := fun _ => 0
  age := 0
  past := by simp
  unique := by simp
  radius := fun _ => 1
  layout := ⟨by simp,by simp⟩

theorem seed_legal (d : P) : Legal (∅ ∪ fence (d.2-1)) d := by
  let o := d.2-1
  have y : d.2 ≠ o := by dsimp [o]; linarith
  apply legal_of (seed o).table.gp
  · simp [fence]; exact ⟨fun e => y (congrArg Prod.snd e),fun e => y (congrArg Prod.snd e)⟩
  simp only [empty_union,fence]
  rintro _ (rfl|rfl) _ (rfl|rfl) ne <;> try contradiction
  all_goals unfold turn; dsimp [o]; linarith

theorem first_turn (d : P) :
    ∃ C, More (d.2-1) (insert d ∅) ∅ C 4 ∧ Nonempty (Frame (d.2-1) (insert d ∅) C) := by
  let o := d.2-1
  let F := seed o
  have leg := seed_legal d
  obtain ⟨T,H,_⟩ := F.arrival leg
  have m : More o (insert d ∅) ∅ (fence o) 2 :=
    ⟨T,empty_subset _,by rw [sdiff_empty]; exact (ncard_insert_le _ _).trans (by simp)⟩
  have free : Free o (∅ ∪ fence o) (dir o d) := by
    rw [empty_union]
    rintro _ (rfl|rfl) <;> simp [L,Y]
  have room := free.insert d
  rw [← insert_union] at room
  have l : Layout o ∅ (earlier ∅ F.born) (insert d ∅) (fence o) F.radius := ⟨by simp,by simp⟩
  obtain ⟨C,u,w,k,f,st,gap⟩ := complete l (by intro _ h; contradiction) T H (Or.inl room)
  exact ⟨C,m.trans w,F.extend leg H.center (w.weaken (by decide)) k f st gap⟩

def Invariant (b : Board) :=
  b = start ∨ ∃ o, Nonempty (Frame o b.maker b.breaker)

theorem invariant_safe (b : Board) (h : Invariant b) :
    Disjoint b.maker b.breaker ∧ Nonempty (Protected b) := by
  rcases h with rfl|⟨o,⟨f⟩⟩
  · exact ⟨by simp [start],⟨⟨fun _ => 0,by simp [start],fun _ _ => false,
      by simp [start],by simp [start]⟩⟩⟩
  · exact ⟨f.table.dis,f.protected⟩

theorem invariant_step (b : Board) (h : Invariant b) (d : P) (leg : Legal b.all d) :
    ∃ r, Batch 4 (b.play d).all r ∧ Invariant ((b.play d).reply r) := by
  obtain ⟨o,C,m,k⟩ : ∃ o C, More o (insert d b.maker) b.breaker C 4 ∧
      Nonempty (Frame o (insert d b.maker) C) := by
    rcases h with rfl|⟨o,⟨f⟩⟩
    · exact ⟨_,first_turn d⟩
    · exact ⟨o,f.step leg⟩
  obtain ⟨r,hr,e⟩ := m.batch
  refine ⟨r,hr,Or.inr ⟨o,?_⟩⟩
  change Nonempty (Frame o (insert d b.maker) (b.breaker ∪ ↑r))
  rwa [e]

/-- A single strategy prevents every empty polygon with at least six
Maker vertices. Each finite history is checked *before* the next reply. -/
theorem four_replies : ∃ σ, ∀ k, 6 ≤ k → Defends (fun _ => 4) k σ := by
  exact uniform_strategy (I := Invariant) (Or.inl rfl) invariant_safe invariant_step

theorem upper : Upper := by
  obtain ⟨σ,h⟩ := four_replies
  exact fun k hk => ⟨σ,h k hk⟩

#print axioms four_replies
#print axioms upper
end Polygon
