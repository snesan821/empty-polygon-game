import Dense
noncomputable section
namespace Polygon
open Filter Topology Finset

variable {ι : Type} {f : Sites ι} {e j : Edge ι} {a b : Board} {x : P}

def Available (a : Board) (f : Sites ι) (e : Edge ι) :=
  mid f e ∈ a.maker ∧ ∀ x ∈ a.all, line f e x = 0 → x = mid f e

def along (f : Sites ι) (e : Edge ι) (p : P) :=
  ((Rp f e).1-(Lp f e).1)*p.1

def Between (f : Sites ι) (e : Edge ι) (p : P) :=
  line f e p = 0 ∧ along f e (mid f e) < along f e p ∧ along f e p < along f e (Rp f e)

def Fixed (a : Board) (f : Sites ι) (e : Edge ι) :=
  mid f e ∈ a.maker ∧ ∃ p ∈ a.maker, Between f e p

theorem Fixed.keep (h : Fixed a f e) (sub : a.maker ⊆ b.maker) : Fixed b f e := by
  obtain ⟨m,p,k,q⟩ := h; exact ⟨sub m,p,sub k,q⟩

theorem line_mid (f : Sites ι) (e : Edge ι) : line f e (mid f e) = 0 := by
  simp [line,Lp,Rp,turn,site,mid]; ring

theorem Incident.on {u : Node ι} (h : Incident u e) (f : Sites ι) : line f e (site f u) = 0 := by
  rcases h with rfl|rfl <;> simp [line,Lp,Rp,turn]; ring

theorem lr_ne (e : Edge ι) : left e ≠ right e := by simp [left,right]

theorem incident_pair (e j : Edge ι) (ne : e ≠ j) :
    ¬ Incident (left e) j ∨ ¬ Incident (right e) j := by
  simp only [Incident,left,right,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,or_false,false_or]
  exact or_iff_not_imp_left.mpr fun h k => ne (Prod.ext (not_not.mp h) k)

theorem turn_alt (a b c : P) : turn a c b = -turn a b c := by unfold turn; ring

theorem same_line {p q x y z : P} (ne : p ≠ q) (_xy : x ≠ y)
    (u : turn p q x = 0) (v : turn p q y = 0) (w : turn p q z = 0) :
    turn x y z = 0 := by
  rw [turn_rem p,col_trans ne v w,col_trans ne v u,col_trans ne u w]; ring

variable [Fintype ι]
theorem Regular.mid_lt (h : Regular f) (e : Edge ι) :
    along f e (Lp f e) < along f e (mid f e) ∧ along f e (mid f e) < along f e (Rp f e) := by
  have u := mul_self_pos.mpr (sub_ne_zero.mpr (h.sep e).symm)
  simp only [along,mid,Lp,Rp,site,Prod.smul_fst,smul_eq_mul,Prod.fst_add] at *
  constructor <;> linarith

theorem Regular.ends (h : Regular f) (e : Edge ι) : Lp f e ≠ Rp f e :=
  fun he => (h.sep e) (congrArg Prod.fst he)

theorem Regular.on_site (h : Regular f) (e : Edge ι) (u : Node ι) :
    line f e (site f u) = 0 ↔ Incident u e := by
  refine ⟨fun m => ?_,fun k => k.on f⟩
  by_contra n
  exact h.gp _ _ _ (lr_ne e) (fun z => n (Or.inl z.symm)) (fun z => n (Or.inr z.symm)) m

theorem Regular.off_mid (h : Regular f) {u : Node ι} (i : Incident u e) :
    site f u ≠ mid f e := by
  rcases i with rfl|rfl
  · exact fun eq => (h.mid_lt e).1.ne (congrArg (along f e) eq)
  · exact fun eq => (h.mid_lt e).2.ne (congrArg (along f e) eq.symm)

theorem Regular.off_second (h : Regular f) {u : Node ι} (i : Incident u e)
    (v : Between f e x) : site f u ≠ x := by
  rcases i with rfl|rfl
  · exact fun eq => ((h.mid_lt e).1.trans v.2.1).ne (congrArg (along f e) eq)
  · exact fun eq => v.2.2.ne (congrArg (along f e) eq.symm)

theorem Regular.unique_cross (h : Regular f) (ne : e ≠ j) {y : P}
    (xe : line f e x = 0) (xj : line f j x = 0) (ye : line f e y = 0)
    (yj : line f j y = 0) : x = y := by
  by_contra n
  have both (u : Node ι) (i : Incident u e) : Incident u j := by
    apply (h.on_site j u).mp
    have ax : turn x y (Lp f j) = 0 := col_pair (h.ends j) xj yj
    have bx : turn x y (Rp f j) = 0 := col_pair (Ne.symm (h.ends j))
      (by rw [swap,show turn _ _ _ = 0 from xj,neg_zero])
      (by rw [swap,show turn _ _ _ = 0 from yj,neg_zero])
    exact same_line n (h.ends j) ax bx (same_line (h.ends e) n xe ye (i.on f))
  exact (incident_pair e j ne).elim (fun u => u (both _ (Or.inl rfl)))
    (fun u => u (both _ (Or.inr rfl)))

theorem Regular.incident_cross (h : Regular f) {u : Node ι} (i : Incident u e) (k : Incident u j)
    (ne : e ≠ j) (xe : line f e x = 0) (xj : line f j x = 0) : x = site f u :=
  h.unique_cross ne xe xj (i.on _) (k.on _)

theorem Regular.two_lines (h : Regular f) (no : ∀ u, x ≠ site f u)
    (E : Finset (Edge ι)) : (E.filter fun e => line f e x = 0).card ≤ 2 := by
  have mix {a b : Edge ι} (ne : a ≠ b) (u : line f a x = 0) (v : line f b x = 0) :
      Mixed a b :=
    ⟨fun e => no (left a) (h.incident_cross (Or.inl rfl)
      (Or.inl (congrArg Sum.inl e)) ne u v),
     fun e => no (right a) (h.incident_cross (Or.inr rfl)
      (Or.inr (congrArg Sum.inr e)) ne u v)⟩
  apply card_two
  intro a ha b hb c hc ab ac bc
  have u := (mem_filter.mp ha).2
  have v := (mem_filter.mp hb).2
  have w := (mem_filter.mp hc).2
  exact h.tri_ne a b c (mix ab u v) (mix ac u w) (mix bc v w) (concurrent u v w)

theorem line_only (h : Regular f) (gp : GP a.all) {y : P}
    (hm : mid f e ∈ a.maker) (hy : y ∈ a.maker) (v : Between f e y)
    (hx : x ∈ a.all) (l : line f e x = 0) : x = mid f e ∨ x = y := by
  have n : mid f e ≠ y := fun eq => v.2.1.ne (congrArg (along f e) eq)
  by_contra! z
  exact gp _ (Or.inl hm) _ (Or.inl hy) _ hx n z.2.symm z.1.symm
    (same_line (h.ends e) n (line_mid ..) v.1 l)

theorem Fixed.safe (w : Fixed a f e) (h : Regular f) (gp : GP a.all) {u : Node ι}
    (i : Incident u e) : site f u ∉ a.all := by
  obtain ⟨m,y,hy,v⟩ := w
  intro k
  exact (line_only h gp m hy v k (i.on f)).elim (h.off_mid i) (h.off_second i v)

#print axioms Regular.two_lines
end Polygon
