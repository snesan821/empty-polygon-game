import Edges
noncomputable section
namespace Polygon
open Filter Topology Finset
variable {ι : Type} {s k : ℕ} {D : Defense s k}
  {f : Sites ι} {e j : Edge ι} {a b : Board} {x : P}

def pivot (f : Sites ι) (t : P) : Sites ι :=
  Sum.elim (fun i => f (.inl i)-t) (fun j => f (.inr j)+t)

theorem pivot_mid (t : P) : mid (pivot f t) e = mid f e := by
  simp [mid,pivot,left,right]

theorem pivot_free (f : Sites ι) (e : Edge ι) (x : P) :
    ∀ᶠ t in residual P, line (pivot f t) e x = 0 → x = mid f e := by
  have u : Planar (fun t => Lp (pivot f t) e) :=
    ((Planar.const (f (left e))).sub Planar.id).scale 2
  have v : Planar (fun t => Rp (pivot f t) e) :=
    ((Planar.const (f (right e))).add Planar.id).scale 2
  filter_upwards [(u.orient v (Planar.const x)).generic] with t h ht
  have a := h ht (0,0)
  have b := h ht (1,0)
  have c := h ht (0,1)
  simp only [turn,Lp,Rp,site,pivot,mid,left,right,Sum.elim_inl,Sum.elim_inr,Prod.smul_fst,
    Prod.smul_snd,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,smul_eq_mul] at a b c ⊢
  apply Prod.ext <;> dsimp <;> linarith

variable [Fintype ι]
theorem pivot_all {E : Finset (Edge ι)} (r : Reach D a) (h : Good f) (own : Owned a f E) :
    ∃ g : Sites ι, Regular g ∧ ∀ e ∈ E, Available a g e := by
  have u : ∀ᶠ t in residual P, ∀ e ∈ E, ∀ x ∈ a.all, line (pivot f t) e x = 0 → x = mid f e :=
    E.finite_toSet.eventually_all.mpr fun e _ => r.fin.eventually_all.mpr fun x _ => pivot_free f e x
  have ct : Continuous (pivot f) := by
    apply continuous_pi
    rintro (i|j) <;> simp only [pivot,Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  obtain ⟨t,q,g⟩ := pick_generic u (h.keep ct (by funext i; cases i <;> simp [pivot]))
  refine ⟨_,g.reg,fun e he => ?_⟩
  unfold Available
  rw [pivot_mid]
  exact ⟨own e he,q e he⟩

def piece (f : Sites ι) (e : Edge ι) (t : ℝ) :=
  mid f e + t • (Rp f e - mid f e)

omit [Fintype ι] in
theorem piece_poly (f : Sites ι) (e : Edge ι) : Planar (piece f e) := by
  constructor
  · refine ⟨by unfold piece; fun_prop,fun x y => ⟨Polynomial.C (mid f e).1 +
      (Polynomial.C x + Polynomial.X * Polynomial.C (y-x)) *
      Polynomial.C ((Rp f e).1-(mid f e).1),fun t => ?_⟩⟩
    simp [piece]
  · refine ⟨by unfold piece; fun_prop,fun x y => ⟨Polynomial.C (mid f e).2 +
      (Polynomial.C x + Polynomial.X * Polynomial.C (y-x)) *
      Polynomial.C ((Rp f e).2-(mid f e).2),fun t => ?_⟩⟩
    simp [piece]

omit [Fintype ι] in
theorem piece_line (f : Sites ι) (e : Edge ι) (t : ℝ) : line f e (piece f e t) = 0 := by
  simp [line,turn,piece,mid,Lp,Rp,site]; ring

omit [Fintype ι] in
theorem piece_ends {p q : P} (u : ∀ t, turn p q (piece f e t) = 0) :
    turn p q (mid f e) = 0 ∧ turn p q (Rp f e) = 0 :=
  ⟨by simpa [piece] using u 0,by simpa [piece] using u 1⟩

theorem Available.clear (v : Available a f e) (h : Regular f)
    {p q : P} (hp : p ∈ a.all) (hq : q ∈ a.all) (ne : p ≠ q) :
    ∀ᶠ t in residual ℝ, turn p q (piece f e t) ≠ 0 := by
  filter_upwards [((Planar.const p).orient (Planar.const q) (piece_poly f e)).generic] with t g ht
  obtain ⟨u,w⟩ := piece_ends (g ht)
  have l (x : P) (hx : turn p q x = 0) : line f e x = 0 := by
    have e' : mid f e ≠ Rp f e := fun eq => (h.mid_lt e).2.ne (congrArg (along f e) eq)
    have lr : turn (Lp f e) (Rp f e) (Rp f e) = 0 := by unfold turn; ring
    have m := same_line ne e' u w hx
    have j := col_pair (h.ends e) (line_mid f e) lr
    have k : turn (mid f e) (Rp f e) (Rp f e) = 0 := by unfold turn; ring
    exact same_line e' (h.ends e) j k m
  exact ne ((v.2 _ hp (l _ (by simp [turn]))).trans
    (v.2 _ hq (l _ (by unfold turn; ring))).symm)

theorem second_point (r : Reach D a) (h : Regular f) (v : Available a f e) :
    ∃ p, Legal a.all p ∧ Between f e p ∧ ∀ j, e ≠ j → line f j p ≠ 0 := by
  have u : ∀ᶠ t in residual ℝ, ∀ p ∈ a.all, ∀ q ∈ a.all,
      p ≠ q → turn p q (piece f e t) ≠ 0 := by
    refine r.fin.eventually_all.mpr fun p hp => r.fin.eventually_all.mpr fun q hq => ?_
    by_cases ne : p ≠ q
    · exact (v.clear h hp hq ne).mono fun _ k _ => k
    · exact Eventually.of_forall fun _ k => (ne k).elim
  have w : ∀ᶠ t in residual ℝ, ∀ j, e ≠ j → line f j (piece f e t) ≠ 0 := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [((Planar.const (Lp f j)).orient (Planar.const (Rp f j))
      (piece_poly f e)).generic] with t g ne ht
    obtain ⟨i,l⟩ := piece_ends (g ht)
    have k := h.unique_cross ne (line_mid f e) i (Incident.on (u := right e) (Or.inr rfl) f) l
    exact (h.mid_lt e).2.ne (congrArg (along f e) k)
  obtain ⟨t,⟨clear,off⟩,lo,hi⟩ := pick_generic (u.and w)
    (show ∀ᶠ t in 𝓝 (1/2 : ℝ), 0 < t ∧ t < 1 from
      isOpen_Ioo.mem_nhds (by constructor <;> norm_num))
  have d := sub_pos.mpr (h.mid_lt e).2
  have b : Between f e (piece f e t) := by
    refine ⟨piece_line ..,?_⟩
    unfold along at d ⊢
    simp only [piece,Prod.fst_add,Prod.smul_fst,smul_eq_mul,Prod.fst_sub]
    constructor <;> linarith [mul_pos lo d,mul_lt_of_lt_one_left d hi]
  exact ⟨_,legal_of r.gp (fun hp => b.2.1.ne
    (congrArg (along f e) (v.2 _ hp b.1).symm)) clear,b,off⟩

theorem secure_one (r : Reach D a) (h : Regular f) (v : Available a f e) :
    ∃ b, Reach D b ∧ Grows s a b 1 ∧ Fixed b f e ∧
      ∀ j, e ≠ j → Available a f j →
        (∀ x ∈ b.breaker \ a.breaker, line f j x ≠ 0) → Available b f j := by
  obtain ⟨p,l,bt,off⟩ := second_point r h v
  obtain ⟨b,rb,u,m⟩ := r.play l
  refine ⟨b,rb,u,⟨u.maker v.1,p,by rw [m]; exact Or.inl rfl,bt⟩,?_⟩
  intro j ne old fresh
  refine ⟨u.maker old.1,?_⟩
  rintro x (mx|bx) lx
  · rw [m] at mx
    rcases mx with rfl|y
    · exact (off _ ne lx).elim
    · exact old.2 _ (Or.inl y) lx
  · by_cases k : x ∈ a.breaker
    · exact old.2 _ (Or.inr k) lx
    · exact (fresh x ⟨bx,k⟩ lx).elim

#print axioms pivot_all
#print axioms secure_one
end Polygon
