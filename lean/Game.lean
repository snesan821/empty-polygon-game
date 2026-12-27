import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Online bichromatic game. A strategy is fixed before the first history.
    A reply is a finite batch. Every ordering of a legal batch is legal. -/
noncomputable section
namespace Polygon
abbrev P := ℝ × ℝ

def turn (a b c : P) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def GP (S : Set P) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → turn a b c ≠ 0

structure Board where
  maker : Set P
  breaker : Set P

def Board.all (b : Board) := b.maker ∪ b.breaker
def start : Board := ⟨∅, ∅⟩
def Board.play (b : Board) (d : P) : Board := ⟨insert d b.maker, b.breaker⟩
def Board.reply (b : Board) (r : Finset P) : Board := ⟨b.maker, b.breaker ∪ ↑r⟩
def Legal (S : Set P) (p : P) := p ∉ S ∧ GP (insert p S)

def Batch (n : ℕ) (S : Set P) (r : Finset P) :=
  r.card ≤ n ∧ Disjoint S (r : Set P) ∧ GP (S ∪ (r : Set P))

def Vertices (H : Set P) := ∀ p ∈ H, p ∉ convexHull ℝ (H \ {p})

def Hole (k : ℕ) (b : Board) :=
  3 ≤ k ∧ ∃ H : Finset P, H.card = k ∧ (H : Set P) ⊆ b.maker ∧
    Vertices ↑H ∧ convexHull ℝ (H : Set P) ∩ b.all = (H : Set P)

-- Histories in reverse chronological order, containing both colours.
abbrev History := List (P × Finset P)
abbrev Strategy := History → P → Finset P
def board : History → Board
  | [] => start
  | (d,r) :: h => ((board h).play d).reply r

inductive Follows (σ : Strategy) : History → Prop
  | nil : Follows σ []
  | step {h d} : Follows σ h → Legal (board h).all d → Follows σ ((d,σ h d) :: h)

/-- Every finite prefix, evaluated before Breaker's batch. No unused allowance carries. -/
def Defends (quota : ℕ → ℕ) (k : ℕ) (σ : Strategy) :=
  ∀ h, Follows σ h → ∀ d, Legal (board h).all d →
    ¬ Hole k ((board h).play d) ∧
    Batch (quota h.length) ((board h).play d).all (σ h d)

def Wins (s k : ℕ) := ∃ σ, Defends (fun _ => s) k σ
def Threshold := ∀ k : ℕ, 3 ≤ k → ((∃ s : ℕ, Wins s k) ↔ 6 ≤ k)
def Upper := ∀ k : ℕ, 6 ≤ k → Wins 4 k
def Lower := ∀ s : ℕ, ¬ Wins s 5

#print axioms Wins
#print axioms Hole
end Polygon
