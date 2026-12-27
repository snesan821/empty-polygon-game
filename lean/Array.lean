import Join
noncomputable section
namespace Polygon
open Finset Set Filter Topology
abbrev Sites (ι : Type) := (ι ⊕ ι) → P
abbrev Edge (ι : Type) := ι × ι
variable {ι : Type}

def left (e : Edge ι) : ι ⊕ ι := .inl e.1
def right (e : Edge ι) : ι ⊕ ι := .inr e.2
def mid (f : Sites ι) (e : Edge ι) : P := f (left e) + f (right e)

theorem poly_mid (e : Edge ι) : Planar (fun f : Sites ι => mid f e) :=
  (Planar.eval _).add (Planar.eval _)

section
variable [DecidableEq ι]

-- Test a proposed polynomial identity by counting how many ends a cell shares
-- with a specified cell. The exposing functional is 2 only on that cell.
def score (a b : Edge ι) : ℝ := (if b.1 = a.1 then 1 else 0) + (if b.2 = a.2 then 1 else 0)
def marker (a : Edge ι) : ι ⊕ ι → ℝ
  | .inl i => if i = a.1 then 1 else 0
  | .inr j => if j = a.2 then 1 else 0
def markers (a b : Edge ι) : Sites ι := fun i => (marker a i,marker b i)
theorem mid_markers (a b c : Edge ι) : mid (markers a b) c = (score a c,score b c) := rfl
theorem score_self (a : Edge ι) : score a a = 2 := by simp [score]; norm_num
theorem score_low (a b : Edge ι) : 0 ≤ score a b := by unfold score; split_ifs <;> norm_num
theorem score_off {a b : Edge ι} (h : a ≠ b) : score a b < 2 := by
  unfold score; split_ifs with x y
  · exact (h (Prod.ext x.symm y.symm)).elim
  all_goals norm_num
theorem score_zero {a b : Edge ι} (h : Mixed a b) : score a b = 0 := by
  simp [score,Ne.symm h.1,Ne.symm h.2]

theorem array_gp {a b c : Edge ι} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : ∀ f, turn (mid f a) (mid f b) (mid f c) = 0) : False := by
  have u := h (markers a b)
  have v := h (markers a c)
  simp only [mid_markers,turn,score_self] at u v
  rcases le_total (score a b) (score a c) with e|e
  · have w := mul_nonneg (sub_nonneg.mpr e) (sub_pos.mpr (score_off (Ne.symm ac))).le
    have z := mul_pos (sub_pos.mpr (score_off (Ne.symm bc))) (sub_pos.mpr (score_off ac))
    linarith only [w,z,v]
  · have w := mul_nonneg (sub_nonneg.mpr e) (sub_pos.mpr (score_off (Ne.symm ab))).le
    have z := mul_pos (sub_pos.mpr (score_off bc)) (sub_pos.mpr (score_off ab))
    linarith only [w,z,u]

theorem unique_mixed {a b c d : Edge ι} (ab : Mixed a b) (cd : Mixed c d)
    (h : ∀ f, wedge (mid f a) (mid f b) (mid f c) (mid f d) = 0) : Twins a b c d := by
  have match_end (i j k l : Edge ι) (ij : Mixed i j) (kl : Mixed k l)
      (u : wedge (mid (markers i k) i) (mid (markers i k) j)
        (mid (markers i k) k) (mid (markers i k) l) = 0) : i = k ∨ i = l := by
    simp only [mid_markers,wedge,score_self,score_zero ij,score_zero kl] at u
    by_contra! e
    have m (x y : Edge ι) : score x y ≤ 2 := by
      by_cases ne : x = y
      · rw [ne,score_self]
      · exact (score_off ne).le
    have v : |score k j - score k i| ≤ 2 := abs_le.mpr
      ⟨by linarith [m k i,score_low k j],by linarith [m k j,score_low k i]⟩
    have z : |score i l - score i k| < 2 := abs_lt.mpr
      ⟨by linarith [score_off e.1,score_low i l],by linarith [score_off e.2,score_low i k]⟩
    have w := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos v z (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at w
    linarith [(le_abs_self ((score k j - score k i)*(score i l - score i k)))]
  have m := match_end a b c d ab cd (h _)
  have n := match_end b a c d ⟨Ne.symm ab.1,Ne.symm ab.2⟩ cd (by
    have k := h (markers b c); unfold wedge at *; linear_combination -k)
  have ne : a ≠ b := fun e => ab.1 (congrArg Prod.fst e)
  rcases m with e|e <;> rcases n with k|k
  · exact (ne (e.trans k.symm)).elim
  · exact Or.inl ⟨e,k⟩
  · exact Or.inr ⟨e,k⟩
  · exact (ne (e.trans k.symm)).elim

end

/-- Simultaneous genericity stable in a neighborhood of the site list. -/
theorem Poly.stable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {f : E → ℝ} (h : Poly f) :
    ∀ᶠ x in residual E, ∀ᶠ y in 𝓝 x, f y = 0 → ∀ z, f z = 0 := by
  filter_upwards [h.generic] with x e
  by_cases u : f x = 0
  · exact Eventually.of_forall fun _ _ => e u
  exact ((isClosed_eq h.1 continuous_const).isOpen_compl.eventually_mem u).mono
    fun _ v w => (v w).elim

theorem all_finite₂ {α X : Type} [Finite α] [TopologicalSpace X]
    {F : X → α → Prop} (h : ∀ a, ∀ᶠ x in residual X, ∀ᶠ y in 𝓝 x, F y a) :
    ∀ᶠ x in residual X, ∀ᶠ y in 𝓝 x, ∀ a, F y a := by
  filter_upwards [eventually_all.mpr h] with x u
  exact eventually_all.mpr u

theorem generic_grid [Fintype ι] :
    ∀ᶠ f : Sites ι in residual _, ∀ᶠ g in 𝓝 f, Grid univ (mid g) := by
  classical
  have pair : ∀ᶠ f : Sites ι in residual _, ∀ᶠ g in 𝓝 f, ∀ a b,
      mid g a = mid g b → a = b := by
    refine all_finite₂ fun a => all_finite₂ fun b => ?_
    filter_upwards [((poly_mid a).1.sub (poly_mid b).1).stable] with f h
    filter_upwards [h] with g u e
    by_contra ne
    have k := u (sub_eq_zero.mpr (congrArg Prod.fst e)) (markers a a)
    simp only [mid_markers,score_self] at k
    linarith [score_off ne]
  have triple : ∀ᶠ f : Sites ι in residual _, ∀ᶠ g in 𝓝 f, ∀ a b c,
      a ≠ b → a ≠ c → b ≠ c → turn (mid g a) (mid g b) (mid g c) ≠ 0 := by
    refine all_finite₂ fun a => all_finite₂ fun b => all_finite₂ fun c => ?_
    filter_upwards [((poly_mid a).orient (poly_mid b) (poly_mid c)).stable] with f h
    exact h.mono fun _ u ab ac bc e => array_gp ab ac bc (u e)
  have mixed : ∀ᶠ f : Sites ι in residual _, ∀ᶠ g in 𝓝 f, ∀ a b c d, Mixed a b → Mixed c d →
      wedge (mid g a) (mid g b) (mid g c) (mid g d) = 0 → Twins a b c d := by
    refine all_finite₂ fun a => all_finite₂ fun b => all_finite₂ fun c => all_finite₂ fun d => ?_
    filter_upwards [((poly_mid a).wedge_poly (poly_mid b) (poly_mid c) (poly_mid d)).stable] with f h
    exact h.mono fun _ u ab cd e => unique_mixed ab cd (u e)
  filter_upwards [pair,triple,mixed] with f p t m
  filter_upwards [p,t,m] with g i j k
  exact ⟨fun a _ b _ => i a b,fun a _ b _ c _ => j a b c,fun a _ b _ c _ d _ => k a b c d⟩

#print axioms generic_grid
end Polygon
