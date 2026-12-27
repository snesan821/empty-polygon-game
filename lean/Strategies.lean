import Determination
import Threshold
import Hexagon
namespace Polygon

/-- All reply traces, requiring a legal batch only when play continues. -/
def Trace (q : ℕ → ℕ) (k : ℕ) (τ : MakerStrategy) (H : ℕ → History) :=
  ∀ n, ¬ Hole k ((board (H n)).play (τ (H n))) →
    ∃ r, Batch (q (H n).length) ((board (H n)).play (τ (H n))).all r ∧
      H (n+1) = (τ (H n),r)::H n

theorem Forces.finite {q : ℕ → ℕ} {k : ℕ} {τ : MakerStrategy} {h : History}
    (t : Forces q k τ h) {H : ℕ → History} (tr : Trace q k τ H) {n : ℕ} (hn : H n = h) :
    ∃ m ≥ n, Hole k ((board (H m)).play (τ (H m))) ∧
      ∀ i, n ≤ i → i ≤ m → Legal (board (H i)).all (τ (H i)) := by
  induction t generalizing n with
  | move h leg _ ih =>
    subst h
    by_cases w : Hole k ((board (H n)).play (τ (H n)))
    · exact ⟨n,le_rfl,w,fun i hi l => (show i = n by omega) ▸ leg⟩
    obtain ⟨r,hr,e⟩ := tr n w
    obtain ⟨m,l,u,p⟩ := ih w r hr e
    refine ⟨m,by omega,u,fun i hi j => ?_⟩
    by_cases g : i = n
    · exact g ▸ leg
    exact p _ (by omega) j

theorem maker_small (s k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 5) :
    ∃ τ, ∀ q : ℕ → ℕ, (∀ n, q n ≤ s) → Forces q k τ [] := by
  have bad : ¬ Wins s k := fun h => pentagon s (h.larger lo hi)
  obtain ⟨τ,t⟩ := determined bad
  exact ⟨τ,fun _ l => t.restrict l⟩

theorem maker_six : ∃ τ, ∀ q : ℕ → ℕ, (∀ n, q n ≤ 2) → Forces q 6 τ [] := by
  obtain ⟨τ,t⟩ := determined two_fail
  exact ⟨τ,fun _ l => t.restrict l⟩

theorem scheduled_iff (k : ℕ) (hk : 3 ≤ k) :
    (∃ (q : ℕ → ℕ) (s : ℕ) (σ : Strategy), (∀ n, q n ≤ s) ∧ Defends q k σ) ↔ 6 ≤ k := by
  constructor
  · rintro ⟨q,s,σ,cap,h⟩
    apply (speed_iff k hk).mp
    refine ⟨s,σ,fun l hl d hd => ?_⟩
    obtain ⟨n,m,a⟩ := h l hl d hd
    exact ⟨n,m.trans (cap _),a⟩
  intro hi
  obtain ⟨σ,w⟩ := upper k hi
  exact ⟨fun _ => 4,4,σ,fun _ => le_rfl,w⟩

#print axioms Forces.finite
#print axioms maker_small
#print axioms maker_six
#print axioms scheduled_iff
end Polygon
