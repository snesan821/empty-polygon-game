import Game
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Polygon
open Set

def Inside (c a d g : P) :=
  0 < turn c a d * turn c a g ∧
  0 < turn c a d * turn c g d ∧
  0 < turn c a d * turn g a d

theorem inside_mem {c a d g : P} (h : Inside c a d g)
    {S : Set P} (hc : c ∈ S) (ha : a ∈ S) (hd : d ∈ S) : g ∈ convexHull ℝ S := by
  let T := turn c a d
  have nt : T ≠ 0 := left_ne_zero_of_mul (ne_of_gt h.1)
  let u := turn c g d / T
  let v := turn c a g / T
  let w := turn g a d / T
  have pos (x : ℝ) (hx : 0 < T*x) : 0 < x/T := by
    rw [← mul_div_mul_left x T nt]
    exact div_pos hx (mul_self_pos.mpr nt)
  have hu : 0 < u := pos _ h.2.1
  have hv : 0 < v := pos _ h.1
  have hw : 0 < w := pos _ h.2.2
  have huv := add_pos hu hv
  have sum : w + (u + v) = 1 := by
    dsimp [w,u,v]
    field_simp
    unfold T turn
    ring
  have eq : g = w • c + (u+v) • ((u/(u+v)) • a + (v/(u+v)) • d) := by
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ huv.ne',mul_div_cancel₀ _ huv.ne']
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      u,v,w] <;> field_simp <;> unfold T turn <;> ring
  rw [eq]
  apply convex_convexHull ℝ S (subset_convexHull ℝ S hc) _ hw.le huv.le sum
  exact convex_convexHull ℝ S (subset_convexHull ℝ S ha) (subset_convexHull ℝ S hd)
    (div_nonneg hu.le huv.le) (div_nonneg hv.le huv.le) (by rw [← add_div, div_self huv.ne'])

def Hit (B : Set P) (c a d : P) := ∃ g ∈ B, Inside c a d g

theorem Hit.mono {U V : Set P} {c a d : P} (h : Hit U c a d) (s : U ⊆ V) :
    Hit V c a d := by
  obtain ⟨g,hg,i⟩ := h
  exact ⟨g,s hg,i⟩

/-- Whenever two older points are on opposite sides there is a hit.
Otherwise every other point across the axis gives a hit with one of them. -/
structure Protected (b : Board) where
  born : P → ℕ
  unique : InjOn born b.maker
  side : P → P → Bool
  flip : ∀ c ∈ b.maker, ∀ d ∈ b.maker, c ≠ d → side c d ≠ side d c
  test : ∀ c ∈ b.maker, ∀ a ∈ b.maker, ∀ e ∈ b.maker, a ≠ e →
    born a < born c → born e < born c →
    ∀ d ∈ b.maker, c ≠ d → side c a ≠ side c d →
    Hit b.breaker c a e ∨ Hit b.breaker c a d ∨ Hit b.breaker c e d

theorem Protected.pierce {b : Board} (p : Protected b) (S : Finset P)
    (hs : (S : Set P) ⊆ b.maker) (h5 : 5 ≤ S.card) :
    ∃ g ∈ b.breaker, g ∈ convexHull ℝ (S : Set P) := by
  classical
  by_contra none
  have clear (c a d : P) (hc : c ∈ S) (ha : a ∈ S) (hd : d ∈ S) :
      ¬ Hit b.breaker c a d := by
    rintro ⟨g,hg,h⟩
    exact none ⟨g,hg,inside_mem h hc ha hd⟩
  obtain ⟨a,ha,ma⟩ := S.exists_min_image p.born (Finset.card_pos.mp (by omega))
  let T := S.erase a
  have ht : T.card + 1 = S.card := Finset.card_erase_add_one ha
  obtain ⟨e,he,me⟩ := T.exists_min_image p.born (Finset.card_pos.mp (by omega))
  let R := T.erase e
  have hr : R.card + 1 = T.card := Finset.card_erase_add_one he
  obtain ⟨ea,es⟩ := Finset.mem_erase.mp he
  have sub {i : P} (hi : i ∈ R) := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2
  have same {i j : P} (hi : i ∈ R) (hj : j ∈ R) (ne : i ≠ j) :
      p.side i a = p.side i j := by
    obtain ⟨ie,it⟩ := Finset.mem_erase.mp hi
    have ai : p.born a < p.born i := lt_of_le_of_ne (ma _ (sub hi))
      (fun h => (Finset.mem_erase.mp it).1 (p.unique (hs (sub hi)) (hs ha) h.symm))
    have ei : p.born e < p.born i := lt_of_le_of_ne (me _ it)
      (fun h => ie (p.unique (hs (sub hi)) (hs es) h.symm))
    by_contra diff
    rcases p.test i (hs (sub hi)) a (hs ha) e (hs es) ea.symm ai ei j (hs (sub hj)) ne diff
      with h | h | h
    · exact clear i a e (sub hi) ha es h
    · exact clear i a j (sub hi) ha (sub hj) h
    · exact clear i e j (sub hi) es (sub hj) h
  have unique : Set.InjOn (fun i => p.side i a) ↑R := by
    intro i hi j hj eq
    by_contra ne
    exact p.flip i (hs (sub hi)) j (hs (sub hj)) ne
      ((same hi hj ne).symm.trans (eq.trans (same hj hi (Ne.symm ne))))
  have bound := Finset.card_le_card_of_injOn (t := Finset.univ) _
    (fun i _ => Finset.mem_univ _) unique
  rw [Finset.card_univ,Fintype.card_bool] at bound
  omega

theorem Protected.denies {b : Board} (p : Protected b) (dis : Disjoint b.maker b.breaker)
    {k : ℕ} (hk : 6 ≤ k) (d : P) (leg : Legal b.all d) : ¬ Hole k (b.play d) := by
  classical
  rintro ⟨_,H,card,sub,_,empty⟩
  have hs : (↑(H.erase d) : Set P) ⊆ b.maker := by
    intro x hx
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hx
    exact (mem_insert_iff.mp (sub h)).resolve_left ne
  obtain ⟨g,hg,inside⟩ := p.pierce (H.erase d) hs
    (by rw [Finset.card_erase_eq_ite]; split <;> omega)
  have gH : g ∈ (H : Set P) := empty ▸
    (show g ∈ convexHull ℝ (H : Set P) ∩ (b.play d).all from
      ⟨convexHull_mono (show (↑(H.erase d) : Set P) ⊆ ↑H from Finset.erase_subset d H) inside,
        Or.inr hg⟩)
  rcases mem_insert_iff.mp (sub gH) with rfl|gm
  · exact leg.1 (Or.inr hg)
  · exact Set.disjoint_left.mp dis gm hg

theorem uniform_strategy {I : Board → Prop} (base : I start)
    (safe : ∀ b, I b → Disjoint b.maker b.breaker ∧ Nonempty (Protected b))
    (step : ∀ b, I b → ∀ d, Legal b.all d →
      ∃ r, Batch 4 (b.play d).all r ∧ I ((b.play d).reply r)) :
    ∃ σ, ∀ k, 6 ≤ k → Defends (fun _ => 4) k σ := by
  classical
  let σ : Strategy := fun h d =>
    if e : I (board h) ∧ Legal (board h).all d then (step _ e.1 d e.2).choose else ∅
  have good (h : History) (hi : I (board h)) (d : P) (hd : Legal (board h).all d) :
      Batch 4 ((board h).play d).all (σ h d) ∧ I (((board h).play d).reply (σ h d)) := by
    simp only [σ, dite_eq_left (And.intro hi hd)]
    exact (step _ hi d hd).choose_spec
  have inv (h : History) (hf : Follows σ h) : I (board h) := by
    induction hf with
    | nil => exact base
    | step _ hd ih => exact (good _ ih _ hd).2
  refine ⟨σ,fun k hk h hf d hd => ?_⟩
  obtain ⟨dis,⟨p⟩⟩ := safe _ (inv h hf)
  exact ⟨p.denies dis hk d hd,(good h (inv h hf) d hd).1⟩

#print axioms uniform_strategy
end Polygon
