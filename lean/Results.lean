import Strategies
import Fill
namespace Polygon

def Full (s : ℕ) (σ : Strategy) :=
  ∀ h, Follows σ h → ∀ d, Legal (board h).all d → (σ h d).card = s

theorem exact_step (b : Board) (h : Invariant b) (d : P) (leg : Legal b.all d) :
    ∃ r, Batch 4 (b.play d).all r ∧ r.card = 4 ∧ Invariant ((b.play d).reply r) := by
  obtain ⟨r,br,inv⟩ := invariant_step b h d leg
  rcases inv with empty|⟨o,⟨F⟩⟩
  · have p : d ∈ ((b.play d).reply r).maker := Or.inl rfl
    rw [empty] at p; contradiction
  obtain ⟨R,g,e,v⟩ := pad br F (4-r.card) (Nat.add_sub_of_le br.1)
  exact ⟨R,g,e,Or.inr ⟨o,v⟩⟩

/-- One strategy playing exactly four points on each turn, for all k. -/
theorem exact_four : ∃ σ, Full 4 σ ∧ ∀ k, 6 ≤ k → Defends (fun _ => 4) k σ := by
  classical
  choose! σ ok using (show ∀ (h : History) (d : P), Invariant (board h) → Legal (board h).all d →
    ∃ r, Batch 4 ((board h).play d).all r ∧ r.card = 4 ∧ Invariant (((board h).play d).reply r)
    from fun h d i => exact_step _ i d)
  have inv (h : History) (hf : Follows σ h) : Invariant (board h) := by
    induction hf with
    | nil => exact Or.inl rfl
    | step _ hd ih => exact (ok _ _ ih hd).2.2
  refine ⟨σ,fun _ hf _ hd => (ok _ _ (inv _ hf) hd).2.1,fun k hk h hf d hd => ?_⟩
  obtain ⟨dis,⟨p⟩⟩ := invariant_safe _ (inv h hf)
  exact ⟨p.denies dis hk d hd,(ok h d (inv h hf) hd).1⟩

theorem exact_speed_iff (k : ℕ) (hk : 3 ≤ k) :
    (∃ (s : ℕ) (σ : Strategy), 1 < s ∧ Full s σ ∧ Defends (fun _ => s) k σ) ↔ 6 ≤ k := by
  constructor
  · rintro ⟨s,σ,_,_,w⟩
    exact (speed_iff k hk).mp ⟨s,σ,w⟩
  intro h
  obtain ⟨σ,r,f⟩ := exact_four
  exact ⟨4,σ,by decide,r,f k h⟩

theorem hexagon_minimum : ∃ s : ℕ, (s = 3 ∨ s = 4) ∧ Wins s 6 ∧ ∀ n, Wins n 6 → s ≤ n := by
  have low (n : ℕ) (h : Wins n 6) : 3 ≤ n := by
    obtain ⟨σ,w⟩ := h
    by_contra! l
    apply two_fail
    refine ⟨σ,fun h hf d hd => ?_⟩
    obtain ⟨e,c,a⟩ := w h hf d hd
    exact ⟨e,c.trans (show n ≤ 2 by omega),a⟩
  by_cases h : Wins 3 6
  · exact ⟨3,Or.inl rfl,h,low⟩
  refine ⟨4,Or.inr rfl,upper 6 le_rfl,fun n w => ?_⟩
  have ne : n ≠ 3 := fun e => h (e ▸ w)
  have := low n w; omega

#check speed_iff
#check exact_speed_iff
#check four_replies
#check exact_four
#check maker_small
#check maker_six
#check scheduled_iff
#check hexagon_minimum
#print axioms speed_iff
#print axioms exact_speed_iff
#print axioms exact_four
#print axioms hexagon_minimum
end Polygon
