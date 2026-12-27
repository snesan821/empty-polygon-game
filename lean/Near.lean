import Far
noncomputable section
namespace Polygon
open Set Filter Topology

theorem split_nb {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {a : A} {b : B} {F : A → B → Prop} (h : ∀ᶠ u : A × B in 𝓝 (a,b), F u.1 u.2) :
    ∃ U ∈ 𝓝 a, ∃ V ∈ 𝓝 b, ∀ i ∈ U, ∀ j ∈ V, F i j := by
  unfold Filter.Eventually at h
  rw [nhds_prod_eq] at h
  obtain ⟨r,hr,s,hs,rs⟩ := Filter.mem_prod_iff.mp h
  exact ⟨r,hr,s,hs,fun i hi j hj => rs (a := (i,j)) ⟨hi,hj⟩⟩

theorem turn_pole {o : ℝ} {c : P} (hc : Y o c ≠ 0) (a : P) :
    turn c a (0,o) = -Y o c * X o c a := by
  rw [turn_X hc]; simp [X,Y,Z]; ring

theorem strict {A : Type} [TopologicalSpace A] {a : A} {f : A → ℝ}
    (hf : Continuous f) (h : 0 < f a) : ∀ᶠ i in 𝓝 a, 0 < f i :=
  (isOpen_lt continuous_const hf).eventually_mem h

/-- A guard on the exact inward ray or tilted to the anchor side
works for all arrivals close to the pole on the opposite side. -/
theorem inward_local {o : ℝ} {c a : P} (hc : Y o c ≠ 0) (ha : X o c a ≠ 0) :
    ∀ᶠ u : P × P in 𝓝 ((0 : P), ((0,o) : P)), 0 < u.1.2 →
      0 ≤ X o c a*u.1.1 → cross o c a u.2 →
      Inside c a u.2 (guard o c (-Y o c) u.1) := by
  let C := Y o c
  let x := X o c a
  let T (d : P) := turn c a d
  have base : T (0,o) = -C*x := turn_pole hc a
  have nz := mul_ne_zero (neg_ne_zero.mpr hc) ha
  have first : ∀ᶠ u : P × P in 𝓝 ((0 : P), ((0,o) : P)),
      0 < T u.2 * (x*(-C)-Z c a*u.1.1) := by
    apply strict (by unfold T turn; fun_prop)
    simp only [base,Prod.fst_zero,mul_zero,sub_zero,mul_comm x (-C)]
    exact mul_self_pos.mpr nz
  have side : ∀ᶠ u : P × P in 𝓝 ((0 : P), ((0,o) : P)),
      0 < T u.2*C*(-x) ∧ 0 < T u.2*Z c u.2*x := by
    apply Eventually.and
    · apply strict (by unfold T turn; fun_prop)
      rw [base]
      convert mul_self_pos.mpr nz using 1; unfold C x; ring
    · apply strict (by unfold T Z turn; fun_prop)
      rw [base,show Z c (0,o) = -C by unfold Z C Y; dsimp; ring]
      convert mul_self_pos.mpr nz using 1; unfold C x; ring
  have last : ∀ᶠ u : P × P in 𝓝 ((0 : P), ((0,o) : P)),
      0 < T u.2 * turn (guard o c (-C) u.1) a u.2 := by
    apply strict (by unfold T turn guard; fun_prop)
    rw [show guard o c (-C) 0 = c by simp [guard]]
    exact mul_self_pos.mpr (show T (0,o) ≠ 0 by rw [base]; exact nz)
  filter_upwards [first,side,last] with u h1 hs h3 ht hx hop
  have e : 0 < T u.2*C*X o c u.2 := by
    apply pos_of_mul_pos_left _ (mul_self_nonneg x)
    convert mul_pos hs.1 (neg_pos.mpr hop) using 1; unfold x; ring
  have f : 0 ≤ T u.2 * Z c u.2 * u.1.1 := by
    apply nonneg_of_mul_nonneg_left _ (mul_self_pos.mpr ha)
    convert mul_nonneg hs.2.le hx using 1; unfold x; ring
  refine ⟨?_,?_,h3⟩
  · rw [turn_X hc a (guard ..),guard_X hc,guard_Z]
    convert mul_pos h1 ht using 1; unfold T C x; ring
  · rw [turn_X hc (guard ..),guard_X hc,guard_Z]
    convert mul_pos (add_pos_of_nonneg_of_pos f e) ht using 1; unfold T C; ring

theorem inward_all {o : ℝ} {c : P} {A : Set P} (H : Anchors o c A) :
    ∃ U ∈ 𝓝 (0 : P), ∃ V ∈ 𝓝 ((0,o) : P), ∀ i ∈ U, ∀ d ∈ V,
      ∀ a ∈ A, 0 < i.2 → 0 ≤ X o c a*i.1 → cross o c a d →
        Inside c a d (guard o c (-Y o c) i) := by
  apply split_nb
  exact H.fin.eventually_all.mpr fun a ha => inward_local H.center (H.off a ha)

-- An additional near-pole guard, on ray t, for anchors on its side.
def Covers (o : ℝ) (c : P) (A : Set P) (t : ℝ) (w : P) :=
  ∀ a ∈ A, 0 < X o c a * ((t-dir o c)*Y o c) → Inside c a (0,o) w

def ClearRay (o : ℝ) (c : P) (A : Set P) (t : ℝ) :=
  t ≠ dir o c ∧ ∀ a ∈ A, 0 < X o c a * (a.1-t*Y o a)

theorem w_local {o t : ℝ} {c a : P} (hc : Y o c ≠ 0)
    (side : 0 < X o c a * ((t-dir o c)*Y o c))
    (beyond : 0 < X o c a * (a.1-t*Y o a)) :
    ∀ᶠ e in 𝓝 (0 : ℝ), 0 < e → Inside c a (0,o) (ray o t (e*Y o c)) := by
  have nz := mul_ne_zero (neg_ne_zero.mpr hc) (left_ne_zero_of_mul beyond.ne')
  have h : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < turn c a (0,o) * turn c a (ray o t (e*Y o c)) := by
    apply strict (by unfold turn ray; fun_prop)
    simp only [zero_mul,ray,mul_zero,add_zero,turn_pole hc]
    exact mul_self_pos.mpr nz
  filter_upwards [h] with e h he
  have eq := coord hc
  refine ⟨h,?_,?_⟩
  · rw [turn_pole hc,turn_pole hc,X_ray]
    convert mul_pos (mul_pos he side) (mul_self_pos.mpr hc) using 1; ring
  · rw [turn_pole hc]
    have id : turn (ray o t (e*Y o c)) a (0,o) = -(e*Y o c)*(a.1-t*Y o a) := by
      unfold turn ray Y; dsimp; ring
    rw [id]
    convert mul_pos (mul_pos he beyond) (mul_self_pos.mpr hc) using 1; ring

theorem w_all {o t : ℝ} {c : P} {A : Set P} (H : Anchors o c A) (ct : ClearRay o c A t) :
    ∀ᶠ e in 𝓝 (0 : ℝ), 0 < e → Covers o c A t (ray o t (e*Y o c)) := by
  have all : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ a ∈ A, 0 < X o c a * ((t-dir o c)*Y o c) →
      0 < e → Inside c a (0,o) (ray o t (e*Y o c)) := by
    refine H.fin.eventually_all.mpr fun a ha => ?_
    by_cases h : 0 < X o c a * ((t-dir o c)*Y o c)
    · exact (w_local H.center h (ct.2 a ha)).mono fun _ k _ => k
    · exact Eventually.of_forall fun _ f => (h f).elim
  exact all.mono fun _ h he a ha hs => h a ha hs he

theorem Covers.near {o t : ℝ} {c w : P} {A : Set P} (h : Covers o c A t w) (f : A.Finite) :
    ∀ᶠ d in 𝓝 ((0,o) : P), ∀ a ∈ A, 0 < X o c a * ((t-dir o c)*Y o c) → Inside c a d w := by
  refine f.eventually_all.mpr fun a ha => ?_
  by_cases hs : 0 < X o c a * ((t-dir o c)*Y o c)
  · have hi := h a ha hs
    have m : ∀ᶠ d in 𝓝 ((0,o) : P), Inside c a d w := by
      unfold Inside
      refine Eventually.and ?_ (Eventually.and ?_ ?_)
      · apply strict (by unfold turn; fun_prop); exact hi.1
      · apply strict (by unfold turn; fun_prop); exact hi.2.1
      · apply strict (by unfold turn; fun_prop); exact hi.2.2
    exact m.mono fun _ e _ => e
  · exact Eventually.of_forall fun _ e => (hs e).elim

#print axioms inward_all
#print axioms Covers.near
end Polygon
