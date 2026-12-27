import Axis
noncomputable section
namespace Polygon
open Set Filter Topology

/-- z = (vertical difference / transverse coordinate, reciprocal transverse
coordinate). Factoring the positive step out keeps the tests open at zero. -/
def Works (x y q : ℝ) (p z : P) :=
  let T := x*z.1-y
  let A := x*q-y*p.1
  let D := p.1*z.1-q
  0 < (T*A)*(-x) ∧ 0 < T*D ∧ 0 < T*(T-p.2*(z.2*A+D))

theorem Works.open_test (x y q : ℝ) {U : Type} [TopologicalSpace U] {f g : U → P}
    (hf : Continuous f) (hg : Continuous g) :
    IsOpen {u | Works x y q (f u) (g u)} := by
  unfold Works
  simp only [ofPred_and]
  exact (isOpen_lt continuous_const (by fun_prop)).inter
    ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop)))

theorem Works.ideal {x y q : ℝ} {z : P} (hx : x ≠ 0) (hq : q ≠ 0)
    (ht : x*z.1-y ≠ 0) :
    Works x y (-q) 0 z ∨ Works x y q 0 z := by
  have ok (r : ℝ) (h : 0 < (x*z.1-y)*(-r)) : Works x y r 0 z := by
    simp only [Works,Prod.fst_zero,Prod.snd_zero,mul_zero,sub_zero,zero_mul,zero_sub]
    refine ⟨?_,h,mul_self_pos.mpr ht⟩
    convert mul_pos h (mul_self_pos.mpr hx) using 1
    ring
  rcases lt_or_gt_of_ne (mul_ne_zero ht hq) with h|h
  · exact Or.inr (ok q (by rwa [mul_neg,neg_pos]))
  · exact Or.inl (ok (-q) (by rwa [neg_neg]))

def normD (o : ℝ) (c d : P) : P := (Z c d / X o c d, 1 / X o c d)

theorem Works.hit {o q : ℝ} {c a d p : P} (hc : Y o c ≠ 0)
    (opp : cross o c a d) (hp : 0 < p.2)
    (h : Works (X o c a) (Z c a) q p (normD o c d)) :
    Inside c a d (guard o c q p) := by
  let x := X o c a
  let y := Z c a
  let l := X o c d
  let z := normD o c d
  let T := x*z.1-y
  let A := x*q-y*p.1
  let D := p.1*z.1-q
  have hl : l ≠ 0 := right_ne_zero_of_mul opp.ne
  have hh : 0 < T*A*(-x) ∧ 0 < T*D ∧ 0 < T*(T-p.2*(z.2*A+D)) := h
  have base : turn c a d = T*l := by
    rw [turn_X hc]
    change x * Z c d - y*l = (x*(Z c d/l)-y)*l
    rw [sub_mul,mul_assoc,div_mul_cancel₀ _ hl]
  have ga : turn c a (guard o c q p) = p.2*A := by
    rw [turn_X hc,guard_X hc,guard_Z]; unfold A x y; ring
  have gd : turn c (guard o c q p) d = p.2*D*l := by
    rw [turn_X hc,guard_X hc,guard_Z]
    change p.2*p.1*Z c d-p.2*q*l = p.2*(p.1*(Z c d/l)-q)*l
    field_simp
  have rem : turn (guard o c q p) a d = (T-p.2*(z.2*A+D))*l := by
    rw [turn_rem c,base,ga,gd]
    change _ = (T-p.2*((1/l)*A+D))*l
    field_simp
    ring
  unfold Inside
  rw [base,ga,gd,rem]
  have side : 0 < -x*l := by rw [neg_mul, neg_pos]; exact opp
  have first : 0 < T*A*l := by
    apply pos_of_mul_pos_left _ (mul_self_nonneg (-x))
    convert mul_pos hh.1 side using 1; ring
  refine ⟨?_,?_,?_⟩
  · convert mul_pos first hp using 1; ring
  · convert mul_pos (mul_pos hh.2.1 hp) (mul_self_pos.mpr hl) using 1; ring
  · convert mul_pos hh.2.2 (mul_self_pos.mpr hl) using 1; ring

-- Compactness is used only on a box of two bounded real ratios.
theorem square_tube {K : Set P} (hk : IsCompact K)
    {F : P → P → P → Prop} (op : IsOpen {u : (P × P) × P | F u.1.1 u.1.2 u.2})
    (good : ∀ z ∈ K, F 0 0 z) :
    ∃ U ∈ 𝓝 (0 : P), ∀ i ∈ U, ∀ j ∈ U, ∀ z ∈ K, F i j z := by
  obtain ⟨u,v,hu,_,sub,kv,h⟩ := generalized_tube_lemma (isCompact_singleton
    (x := ((0,0) : P × P))) hk op (by
      rintro ⟨ij,z⟩ ⟨hi,hz⟩
      change ij = (0,0) at hi
      subst ij; exact good z hz)
  have nb := hu.mem_nhds (sub (mem_singleton _))
  rw [nhds_prod_eq] at nb
  obtain ⟨r,hr,s,hs,rs⟩ := Filter.mem_prod_iff.mp nb
  exact ⟨r ∩ s,inter_mem hr hs,fun i hi j hj z hz => h (a := ((i,j),z))
    ⟨rs ⟨hi.1,hj.2⟩,kv hz⟩⟩

def box (M : ℝ) : Set P := Icc (-M) M ×ˢ Icc (-M) M

def One (o : ℝ) (c a i j z : P) :=
  Works (X o c a) (Z c a) (-Y o c) i z ∨ Works (X o c a) (Z c a) (Y o c) j z

theorem open_one (o : ℝ) (c a : P) :
    IsOpen {u : (P × P) × P | One o c a u.1.1 u.1.2 u.2} := by
  unfold One; rw [ofPred_or]
  exact (Works.open_test _ _ _ (by fun_prop) (by fun_prop)).union
    (Works.open_test _ _ _ (by fun_prop) (by fun_prop))

theorem One.hit {o : ℝ} {c a d i j : P} (hc : Y o c ≠ 0) (opp : cross o c a d)
    (hi : 0 < i.2) (hj : 0 < j.2) (h : One o c a i j (normD o c d)) :
    Hit {guard o c (-Y o c) i,guard o c (Y o c) j} c a d := by
  rcases h with h|h
  · exact ⟨_,by simp,h.hit hc opp hi⟩
  · exact ⟨_,by simp,h.hit hc opp hj⟩

theorem far_two {o : ℝ} {c a b : P} (hc : Y o c ≠ 0) (ha : X o c a ≠ 0)
    (hb : X o c b ≠ 0) (hab : turn c a b ≠ 0) (M : ℝ) :
    ∃ U ∈ 𝓝 (0 : P), ∀ i ∈ U, ∀ j ∈ U, ∀ z ∈ box M,
      One o c a i j z ∨ One o c b i j z := by
  apply square_tube (isCompact_Icc.prod isCompact_Icc)
  · rw [ofPred_or]; exact (open_one o c a).union (open_one o c b)
  intro z _
  by_cases h : X o c a * z.1 - Z c a = 0
  · right
    apply Works.ideal hb hc
    intro e; apply hab; rw [turn_X hc]
    linear_combination X o c b*h - X o c a*e
  · exact Or.inl (Works.ideal ha hc h)

theorem far_fixed {o : ℝ} {c a b : P} (hc : Y o c ≠ 0) (ha : X o c a ≠ 0)
    (hb : X o c b ≠ 0) (hab : turn c a b ≠ 0) :
    ∃ U ∈ 𝓝 (0 : P), ∀ i ∈ U, ∀ j ∈ U, One o c a i j (normD o c b) := by
  let z := normD o c b
  obtain ⟨U,hU,h⟩ := square_tube (F := One o c a) (isCompact_singleton (x := z))
    (open_one o c a) (by
      rintro _ rfl
      apply Works.ideal ha hc
      change X o c a * (Z c b / X o c b) - Z c a ≠ 0
      rw [← mul_div_assoc,div_sub' hb, mul_comm (X o c b) (Z c a)]
      exact div_ne_zero (by rw [turn_X hc] at hab; exact hab) hb)
  exact ⟨U,hU,fun i hi j hj => h i hi j hj z rfl⟩

#print axioms far_two
#print axioms Works.hit
end Polygon
