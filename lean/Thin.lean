import Extension
noncomputable section
namespace Polygon
open Filter Topology Set

variable {ι : Type} {f : Sites ι} {b : Edge ι → P} {e i j k : Edge ι}
def shape (f : Sites ι) (b : Edge ι → P) (g : Sites ι) (e : Edge ι) : Set P :=
  {g (left e), mid f e, b e, g (right e)}

-- Every actual or perturbed hull stays in a thin strip about its line.
theorem thin (v : Between f e (b e)) {V : Set ℝ} (h : V ∈ 𝓝 (0:ℝ)) :
    ∀ᶠ g in 𝓝 (site f), ∀ x, Cage (shape f b g e) x → line f e x ∈ V := by
  obtain ⟨ε,p,nb⟩ := Metric.mem_nhds_iff.mp h
  have side (u : Node ι) (a : Incident u e) :
      ∀ᶠ g in 𝓝 (site f), |line f e (g u)| < ε/2 := by
    apply IsOpen.eventually_mem (isOpen_lt
      (show Continuous (fun g : Sites ι => |line f e (g u)|) by unfold line turn; fun_prop)
      (continuous_const (y := ε/2)))
    simpa [a.on] using half_pos p
  filter_upwards [side _ (Or.inl rfl),side _ (Or.inr rfl)] with g l r x c
  apply nb
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  apply lt_of_le_of_lt _ (half_lt_self p)
  apply c.abs
  rintro y (a|a|a|a)
  · rw [a]; exact l.le
  · rw [a]; change |line f e (mid f e)| ≤ _; rw [line_mid,abs_zero]; exact (half_pos p).le
  · rw [a]; change |line f e (b e)| ≤ _; rw [v.1,abs_zero]; exact (half_pos p).le
  · change y = g (right e) at a; rw [a]; exact r.le

theorem thin_exclude (v : Between f e (b e)) {p : Sites ι → P}
    (ct : Continuous p) (off : line f e (p (site f)) ≠ 0) :
    ∀ᶠ g in 𝓝 (site f), ¬ Cage (shape f b g e) (p g) := by
  obtain ⟨U,V,u,w,hu,hv,d⟩ := t2_separation (Ne.symm off)
  have t : Continuous fun g => line f e (p g) := by unfold line turn; fun_prop
  filter_upwards [thin v (u.mem_nhds hu),(w.preimage t).mem_nhds hv] with g h k c
  exact Set.disjoint_left.mp d (h _ c) k

theorem thin_three (vi : Between f i (b i)) (vj : Between f j (b j))
    (vk : Between f k (b k)) (ne : tri f i j k ≠ 0) :
    ∀ᶠ g in 𝓝 (site f), ∀ x, Cage (shape f b g i) x → Cage (shape f b g j) x →
      Cage (shape f b g k) x → False := by
  let w (a c : Edge ι) := wedge (Lp f a) (Rp f a) (Lp f c) (Rp f c)
  let F (x y z : ℝ) := w i j*z + w j k*x + w k i*y
  have open0 : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0,0,0), F p.1 p.2.1 p.2.2 ≠ tri f i j k := by
    apply IsOpen.eventually_mem (isClosed_eq
      (show Continuous (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) by unfold F; fun_prop)
      (continuous_const (y := tri f i j k))).isOpen_compl
    change F 0 0 0 ≠ _
    simpa [F] using Ne.symm ne
  obtain ⟨A,ha,B,hb,c⟩ := split_nb (F := fun x (p : P) => F x p.1 p.2 ≠ tri f i j k) open0
  rw [nhds_prod_eq] at hb
  obtain ⟨X,hx,Y,hy,sub⟩ := mem_prod_iff.mp hb
  filter_upwards [thin vi ha,thin vj hx,thin vk hy] with g a u v x ci cj ck
  exact c _ (a x ci) (line f j x,line f k x) (sub ⟨u x cj,v x ck⟩) (meet_at _ _ _ _ _ _ x).symm

def raise (f : Sites ι) (t : ℝ) : Sites ι := fun u => ((site f u).1, (site f u).2+t)

def ConvexFour (l a b r : P) := Four l a b r ∨ Four r b a l

theorem raised_four [Fintype ι] (h : Regular f) (v : Between f e (b e)) {t : ℝ} (p : 0 < t) :
    ConvexFour (raise f t (left e)) (mid f e) (b e) (raise f t (right e)) := by
  have l := h.mid_lt e
  have m := line_mid f e
  have k := v.1
  have z : turn (Lp f e) (mid f e) (b e) = 0 := col_trans (h.ends e) m k
  have a : turn (mid f e) (b e) (Rp f e) = 0 := same_line (h.ends e)
    (fun eq => v.2.1.ne (congrArg (along f e) eq)) m k (by unfold turn; ring)
  have d := h.sep e
  have bt := v.2.1
  unfold along at bt
  change ConvexFour ((Lp f e).1,(Lp f e).2+t) (mid f e) (b e) ((Rp f e).1,(Rp f e).2+t)
  unfold line at k m
  rcases lt_or_gt_of_ne d with d|d
  · left
    have g := mul_pos p (sub_pos.mpr d)
    have y := mul_pos p (sub_pos.mpr (lt_of_mul_lt_mul_left bt (sub_pos.mpr d).le))
    unfold Four turn at *
    dsimp; refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,z,k,m,g,y]
  · right
    have g := mul_pos p (sub_pos.mpr d)
    have lt : (b e).1 < (mid f e).1 := by
      by_contra! no
      linarith only [bt,mul_nonneg (sub_pos.mpr d).le (sub_nonneg.mpr no)]
    have y := mul_pos p (sub_pos.mpr lt)
    unfold Four turn at *
    dsimp; refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,z,k,m,g,y]

theorem around_four (a b : P) (i j : Node ι) {u : Sites ι}
    (h : Four (u i) a b (u j)) :
    ∀ᶠ g in 𝓝 u, Four (g i) a b (g j) := by
  unfold Four
  refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_))
  all_goals apply strict (by unfold turn; fun_prop)
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem around_convex {u : Sites ι} {a b : P} {i j : Node ι} (h : ConvexFour (u i) a b (u j)) :
    ∀ᶠ g in 𝓝 u, ConvexFour (g i) a b (g j) := by
  rcases h with h|h
  · exact (around_four _ _ _ _ h).mono fun _ e => Or.inl e
  · exact (around_four _ _ _ _ h).mono fun _ e => Or.inr e

#print axioms thin_three
#print axioms raised_four
end Polygon
