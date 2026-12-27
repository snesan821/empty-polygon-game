import Secure
noncomputable section
namespace Polygon
open Finset
open scoped Classical
variable {ι : Type} [DecidableEq ι] {E G : Finset (Edge ι)} {e j : Edge ι} {s : ℕ}

def Locked (G : Finset (Edge ι)) (u : Node ι) := ∃ i ∈ G, Incident u i
open scoped Classical in
def factor (s : ℕ) (G : Finset (Edge ι)) (u : Node ι) :=
  if Locked G u then s+1 else 1

def wt (s : ℕ) (G : Finset (Edge ι)) (e : Edge ι) :=
  factor s G (left e)*factor s G (right e)

def total (s : ℕ) (G E : Finset (Edge ι)) := ∑ e ∈ E, wt s G e

omit [DecidableEq ι] in
theorem factor_bounds (s : ℕ) (G : Finset (Edge ι)) (u : Node ι) :
    1 ≤ factor s G u ∧ factor s G u ≤ s+1 := by unfold factor; split <;> omega
omit [DecidableEq ι] in
theorem wt_bounds (s : ℕ) (G : Finset (Edge ι)) (i : Edge ι) :
    1 ≤ wt s G i ∧ wt s G i ≤ (s+1)^2 := by
  rw [pow_two]
  exact ⟨Nat.mul_le_mul (factor_bounds _ _ _).1 (factor_bounds _ _ _).1,
    Nat.mul_le_mul (factor_bounds _ _ _).2 (factor_bounds _ _ _).2⟩

theorem factor_new (s : ℕ) (G : Finset (Edge ι)) (e : Edge ι) (u : Node ι) :
    factor s (insert e G) u = if Incident u e then s+1 else factor s G u := by
  classical
  have h : Locked (insert e G) u ↔ Incident u e ∨ Locked G u := by simp [Locked]
  unfold factor
  by_cases k : Incident u e <;> simp [h,k]

theorem factor_mono (s : ℕ) (G : Finset (Edge ι)) (e : Edge ι) (u : Node ι) :
    factor s G u ≤ factor s (insert e G) u := by
  rw [factor_new]; split
  · exact (factor_bounds ..).2
  · exact le_rfl

theorem wt_mono (s : ℕ) (G : Finset (Edge ι)) (e j : Edge ι) :
    wt s G j ≤ wt s (insert e G) j :=
  Nat.mul_le_mul (factor_mono ..) (factor_mono ..)

theorem wt_gain {u : Node ι} (s : ℕ) (free : ¬ Locked G u)
    (h : Incident u e) (k : Incident u j) :
    (s+1)*wt s G j ≤ wt s (insert e G) j := by
  have a : factor s (insert e G) u = s+1 := by rw [factor_new,ite_eq_left h]
  have b : factor s G u = 1 := by simp [factor,free]
  unfold wt
  rcases k with rfl|rfl
  · rw [b,one_mul,a]; exact Nat.mul_le_mul_left _ (factor_mono ..)
  · rw [b,mul_one,a,mul_comm]; exact Nat.mul_le_mul_right _ (factor_mono ..)

theorem sum_at_most {α : Type} {S : Finset α} {w : α → ℕ} {n : ℕ}
    (h : ∀ i ∈ S, w i ≤ n) : ∑ i ∈ S, w i ≤ S.card*n := by
  simpa using sum_le_card_nsmul S w n h

theorem gain_bound {u : Node ι} (free : ¬ Locked G u)
    (maxi : ∀ i ∈ E, total s (insert i G) E ≤ total s (insert e G) E)
    (S : Finset (Edge ι)) (sub : S ⊆ E) (h : ∀ i ∈ S, Incident u i) :
    total s G S * s ≤ total s (insert e G) E - total s G E := by
  classical
  by_cases a : S.Nonempty
  · obtain ⟨i,hi⟩ := a
    have p : total s G E + total s G S * s ≤ total s (insert i G) E := by
      unfold total
      rw [← sum_sdiff sub (f := wt s G),← sum_sdiff sub (f := wt s (insert i G)),add_assoc,
        sum_mul,← sum_add_distrib]
      apply Nat.add_le_add
      · exact sum_le_sum fun j _ => wt_mono ..
      · apply sum_le_sum
        intro j hj
        rw [show wt s G j + wt s G j * s = (s+1)*wt s G j by ring]
        exact wt_gain s free (h _ hi) (h _ hj)
    have b := p.trans (maxi i (sub hi))
    omega
  · simp [total,not_nonempty_iff_eq_empty.mp a]

theorem site_exception {u : Node ι} (off : ¬ Incident u e) (i : Edge ι)
    (h : Incident u i) (chg : wt s (insert e G) i ≠ wt s G i) :
    i = Sum.elim (fun a => (a,e.2)) (fun b => (e.1,b)) u := by
  have near : Incident (left i) e ∨ Incident (right i) e := by
    by_contra! v
    apply chg; unfold wt; rw [factor_new,factor_new,ite_eq_right v.1,ite_eq_right v.2]
  rcases h with rfl|rfl
  · have k := near.resolve_left off
    simp [Incident,left,right] at k
    exact Prod.ext rfl k
  · have k := near.resolve_right off
    simp [Incident,left,right] at k
    exact Prod.ext k rfl

theorem site_loss {u : Node ι} (free : ¬ Locked (insert e G) u)
    (S : Finset (Edge ι)) (h : ∀ i ∈ S, Incident u i) :
    total s (insert e G) S ≤ total s G S + (s+1)^2 := by
  let x : Edge ι := Sum.elim (fun a => (a,e.2)) (fun b => (e.1,b)) u
  have off : ¬ Incident u e := fun m => free ⟨e,mem_insert_self ..,m⟩
  have b : total s (insert e G) S ≤ ∑ i ∈ S, (wt s G i + if x = i then (s+1)^2 else 0) := by
    apply sum_le_sum
    intro i hi
    by_cases k : wt s (insert e G) i = wt s G i
    · rw [k]; exact Nat.le_add_right ..
    · rw [ite_eq_left (show x = i from (site_exception off i (h i hi) k).symm)]
      exact (wt_bounds ..).2.trans (Nat.le_add_left ..)
  rw [sum_add_distrib,sum_ite_eq] at b
  exact b.trans (Nat.add_le_add_left (by split <;> simp) _)

#print axioms site_loss
end Polygon
