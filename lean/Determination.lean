import Game
namespace Polygon

abbrev MakerStrategy := History → P

/-- An inductive winning tree. At a node Maker moves legally and wins
immediately or wins below every legal batch, with the same strategy. -/
inductive Forces (q : ℕ → ℕ) (k : ℕ) (τ : MakerStrategy) : History → Prop where
  | move (h : History) (legal : Legal (board h).all (τ h))
    (success : ¬ Hole k ((board h).play (τ h)) →
      ∀ r, Batch (q h.length) ((board h).play (τ h)).all r →
        Forces q k τ ((τ h,r)::h)) : Forces q k τ h

variable {q q' : ℕ → ℕ} {k : ℕ} {τ μ : MakerStrategy} {h : History}

theorem Forces.agree (t : Forces q k τ h)
    (same : ∀ l : History, μ (l++h) = τ (l++h)) : Forces q k μ h := by
  induction t with
  | move h leg _ ih =>
    have e : μ h = τ h := same []
    apply Forces.move h (by rwa [e])
    rw [e]
    exact fun n r hr => ih n _ hr (fun l => by simpa using same (l++[(τ h,r)]))

theorem Forces.restrict (t : Forces q k τ h) (le : ∀ n, q' n ≤ q n) : Forces q' k τ h := by
  induction t with
  | move h leg _ ih =>
    exact .move _ leg (fun n r hr => ih n r ⟨hr.1.trans (le _),hr.2⟩)

def atRound (n : ℕ) : History → Finset P
  | [] => ∅
  | (_,r)::l => if l.length = n then r else atRound n l

theorem atRound_append (h l : History) (p : P) (r : Finset P) :
    atRound h.length (l++(p,r)::h) = r := by
  induction l with
  | nil => simp [atRound]
  | cons a l ih =>
    simp [atRound,ih,show l.length+(h.length+1) ≠ h.length by omega]

theorem paste (p : P) (leg : Legal (board h).all p)
    (s : Hole k ((board h).play p) ∨
      ∀ r, Batch (q h.length) ((board h).play p).all r →
        ∃ τ, Forces q k τ ((p,r)::h)) :
    ∃ τ, Forces q k τ h := by
  classical
  rcases s with win|children
  · exact ⟨fun _ => p,.move _ leg (fun n => (n win).elim)⟩
  choose! μ good using children
  let τ : MakerStrategy := fun l =>
    if l.length = h.length then p else μ (atRound h.length l) l
  have e : τ h = p := by simp [τ]
  refine ⟨τ,.move _ (by rwa [e]) (fun _ => ?_)⟩
  rw [e]
  intro r hr
  apply (good r hr).agree
  intro l
  unfold τ
  simp [atRound_append,show l.length+(h.length+1) ≠ h.length by omega]

/-- If there is no winning tree, Breaker can always keep the game at
a history with no winning tree. No compactness of the move space is required. -/
theorem determined (no : ¬ ∃ σ, Defends q k σ) : ∃ τ, Forces q k τ [] := by
  classical
  let safe (h : History) := ¬ ∃ τ, Forces q k τ h
  have step (h) (p : P) (s : safe h) (l : Legal (board h).all p) :
      ∃ r, ¬ Hole k ((board h).play p) ∧ Batch (q h.length) ((board h).play p).all r ∧
        safe ((p,r)::h) := by
    have nw : ¬ Hole k ((board h).play p) := fun w => s (paste p l (Or.inl w))
    by_contra! f
    apply s
    apply paste p l
    right
    intro r hr
    exact not_not.mp (f r nw hr)
  choose! σ ok using step
  by_contra n
  apply no
  refine ⟨σ,fun h play p l => ?_⟩
  have sh : safe h := by
    clear l
    induction play with
    | nil => exact n
    | step _ leg ih => exact (ok _ _ ih leg).2.2
  exact ⟨(ok _ _ sh l).1,(ok _ _ sh l).2.1⟩

#print axioms determined
end Polygon
