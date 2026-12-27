import Game

/-! Calculations specific to the paper. The integer proof is independent of this file. -/
namespace Speed
open Polygon

-- Section 2. The strip calculation uses cyclic edge tests.
def Inside (a b c p : P) :=
  0 < turn a b c * turn a b p ∧ 0 < turn b c a * turn b c p ∧
  0 < turn c a b * turn c a p

/-- Two distinct earlier slopes cover every incoming slope with a uniform gap. -/
theorem separation (a b z gap : ℝ) (hab : 2*gap ≤ b-a) :
    gap ≤ z-a ∨ gap ≤ b-z := by
  by_cases h : gap ≤ z-a
  · exact Or.inl h
  · right; linarith

-- Column offsets are -u, x. The guard is at (p,q) relative to c.
-- Parameters i and j allow either axis to be reflected.
def pt (c : P) (i j v w : ℝ) : P := (c.1+i*v, c.2+j*w)

theorem guard (c : P) (i j u x a z p q r gap h : ℝ)
    (hi : i*i = 1) (hj : j*j = 1)
    (hr : 0 < r) (hu : r ≤ u) (hx : r ≤ x)
    (hg : 0 < gap) (haz : gap ≤ z - a)
    (hh : 4*h < r*gap)
    (hp : 0 < q - p*z) (hp' : q - p*z < 2*h)
    (hq : 0 < q - p*a) (hq' : q - p*a < 2*h) :
    Inside c (pt c i j (-u) (-u*a)) (pt c i j x (x*z)) (pt c i j p q) := by
  have U := lt_of_lt_of_le hr hu
  have X := lt_of_lt_of_le hr hx
  have G := lt_of_lt_of_le hg haz
  have T : 0 < u*x*(z-a) := mul_pos (mul_pos U X) G
  have A := mul_pos X hp
  have B := mul_pos U hq
  have l₁ : 2*(q-p*z) < u*(z-a) := by
    have e := mul_le_mul hu haz hg.le U.le
    linarith
  have l₂ : 2*(q-p*a) < x*(z-a) := by
    have e := mul_le_mul hx haz hg.le X.le
    linarith
  have C : 0 < u*x*(z-a) - x*(q-p*z) - u*(q-p*a) := by
    linarith only [mul_lt_mul_of_pos_left l₁ X, mul_lt_mul_of_pos_left l₂ U]
  have unit : i*j*(i*j) = 1 := by
    calc
      _ = (i*i)*(j*j) := by ring
      _ = 1 := by rw [hi,hj,one_mul]
  have sign (w : ℝ) (hw : 0 < w) :
      0 < (-i*j*(u*x*(z-a)))*(-i*j*w) := by
    rw [show (-i*j*(u*x*(z-a)))*(-i*j*w) = i*j*(i*j)*(u*x*(z-a)*w) by ring,
        unit, one_mul]
    exact mul_pos T hw
  unfold Inside turn pt
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · convert sign _ B using 1; ring
  · convert sign _ C using 1; ring
  · convert sign _ A using 1; ring

-- The last three of five points cannot all have extreme abscissas.
def Extreme (x y z : ℝ) := (x < y ∧ x < z) ∨ (y < x ∧ z < x)

theorem three_extremes (x y z : ℝ) (a : Extreme x y z)
    (b : Extreme y x z) (c : Extreme z x y) : False := by
  rcases a with ⟨_,_⟩ | ⟨_,_⟩ <;>
    rcases b with ⟨_,_⟩ | ⟨_,_⟩ <;>
    rcases c with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith

-- An order-free reduction at the end of a round. The first two points are a,b.
-- For each later c, both lists of earlier slopes need only include a,b.
def Between (x y z : ℝ) := (x < y ∧ y < z) ∨ (z < y ∧ y < x)

theorem extreme_of_unpierced (a b c d e : ℝ)
    (ha : a ≠ c) (hb : b ≠ c) (hd : d ≠ c) (he : e ≠ c)
    (first : ¬ Between a c b)
    (second : ∀ w, w = d ∨ w = e →
      ¬ ((a < c ∧ b < c ∧ c < w) ∨ (w < c ∧ c < a ∧ c < b))) :
    Extreme c d e := by
  have h (w : ℝ) (hw : w = d ∨ w = e) (hne : w ≠ c) : (a < c ↔ w < c) := by
    have N := second w hw
    unfold Between at first
    rcases lt_or_gt_of_ne ha with A|A <;>
      rcases lt_or_gt_of_ne hb with B|B <;>
      rcases lt_or_gt_of_ne hne with W|W <;>
      simp [A, B, W, not_lt_of_gt A, not_lt_of_gt B, not_lt_of_gt W] at first N ⊢
  have D := h d (Or.inl rfl) hd
  have E := h e (Or.inr rfl) he
  by_cases H : a < c
  · exact Or.inr ⟨D.mp H, E.mp H⟩
  · exact Or.inl ⟨lt_of_le_of_ne (le_of_not_gt (mt D.mpr H)) hd.symm,
                  lt_of_le_of_ne (le_of_not_gt (mt E.mpr H)) he.symm⟩

theorem two_strips (top bot k : ℕ) (T : top ≤ 4) (B : bot ≤ 4)
    (K : 10 ≤ k) (size : k ≤ top + bot + 1) : False := by omega

-- Section 4. The normalized determinant and the printed exclusion estimate.
-- Cauchy and the count of mixed pairs bound the number H of exclusions
-- from lines joining one old and one new point.
theorem space (m t H Q : ℝ) (hm : 1 ≤ m) (ht : 0 ≤ t) (ht' : 32*t ≤ m)
    (bound : H ≤ m^2) (pairs : Q ≤ 2*m^3 + 2*t + 2*m*H)
    (cauchy : H^2 ≤ t*Q) :
    H + t*t + t*m < m^2 := by
  have M : 0 ≤ m := by linarith
  have M2 : m ≤ m^2 := by nlinarith
  have M3 : m^2 ≤ m^3 := by nlinarith [mul_le_mul_of_nonneg_left M2 M]
  have M4 : 0 < m^4 := by positivity
  have Q' : Q ≤ 5*m^3 := by
    nlinarith [mul_le_mul_of_nonneg_left bound M]
  have R : H^2 ≤ 5*m^4/32 := by
    nlinarith only [cauchy, mul_le_mul_of_nonneg_left Q' ht,
      mul_le_mul_of_nonneg_right ht' (show 0 ≤ m^3 by positivity)]
  have L : H < m^2/2 := by
    by_contra! bad
    nlinarith only [R, M4, mul_self_le_mul_self (show 0 ≤ m^2/2 by positivity) bad]
  nlinarith [mul_self_le_mul_self (show 0 ≤ 32*t by positivity) ht',
    mul_le_mul_of_nonneg_right ht' M]

-- If any two corresponding segments fail to be parallel, specialize the
-- translation twice. In affine coordinates the old triple is (0,0),(1,0),(0,1).
-- The targets are t, t+(a,b), t+(c,d). Rows of the determinant are lines.
-- Direct expansion via the determinant of the 3 line equations.
def concurrence (a b c d x y : ℝ) : ℝ :=
   (-y)*((x+a-1)*(-(x+c)) - (y+b)*(x+c)) -
     x*((-(y+b))*(-(x+c)) - (y+b)*(1-y-d))

theorem translates (a b c d : ℝ)
    (H : ∀ x y, concurrence a b c d x y = 0) : b = 0 ∧ c = 0 ∧ a = d := by
  have h₁ := H 1 0
  have h₂ := H (-a) (-b)
  have h₃ := H 0 1
  have h₄ := H (-c) (-d)
  have h₅ := H 1 1
  have h₆ := H 2 1
  have h₇ := H 1 2
  unfold concurrence at *
  have C : b = 0 := by linarith only [h₁,H 2 0]
  have B : c = 0 := by linarith only [h₃,H 0 2]
  exact ⟨C, B, by subst b; subst c; linarith⟩

-- Section 5. The paper chooses a site of maximum incident weight.
def cost (s : ℕ) := (2*s+1)*(s+1)^2+2*s*(s+1)

-- An endpoint with total incident weight L is activated. The selected
-- edge and s replies can remove at most the indicated weights.
theorem one_step (s old new L : ℕ)
    (change : old + s*L ≤ new + (s+1)^2 + s*(L+2*(s+1)+2*(s+1)^2)) :
    old ≤ new + cost s := by
  unfold cost
  nlinarith

theorem many_selected (s n edges : ℕ) (hn : 0 < n)
    (budget : (8*s*cost s+1)*n ≤ 2*cost s*edges) :
    4*n*s < edges := by
  by_contra! h
  nlinarith only [Nat.mul_le_mul_left (cost s) h, budget, hn]

-- Proposition 8. The geometry supplies the four disjoint sets.
/-- Four disjoint demands with no old witness force four new replies. -/
theorem four_demands {s : ℕ} (B : Set P) (R : Fin s → P)
    (area : Fin 4 → Set P)
    (clear : ∀ i, Disjoint (area i) B)
    (separate : ∀ i j, i ≠ j → Disjoint (area i) (area j))
    (served : ∀ i, ∃ p ∈ B ∪ Set.range R, p ∈ area i) : 4 ≤ s := by
  have W (i : Fin 4) : ∃ j, R j ∈ area i := by
    obtain ⟨p, hp, hi⟩ := served i
    rcases hp with h|⟨j,rfl⟩
    · exact False.elim (Set.disjoint_left.mp (clear i) hi h)
    · exact ⟨j,hi⟩
  choose f hf using W
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have h := hf i
    rw [eq] at h
    exact Set.disjoint_left.mp (separate i j ne) h (hf j)
  simpa using Fintype.card_le_of_injective f inj

end Speed

#print axioms Speed.guard
#print axioms Speed.separation
#print axioms Speed.three_extremes
#print axioms Speed.extreme_of_unpierced
#print axioms Speed.two_strips
#print axioms Speed.translates
#print axioms Speed.space
#print axioms Speed.one_step
#print axioms Speed.many_selected
#print axioms Speed.four_demands

/-! The last split in Theorem 2. These checks start from slopes and
strict supporting half-planes. They do not construct the preceding star. -/
namespace Speed.Split
open Polygon

theorem cases4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

-- m and n are the slopes of pe and er. f,g,h,k are the signed
-- vertical displacements per unit of *absolute* horizontal displacement.
def nearLeft (v m n f g h k : ℝ) :=
  (0 < v ∧ v ≤ 1/4 ∧ m = -1 ∧ 0 < n ∧ n ≤ 1/3) ∧
  (19/10 < f ∧ f < 21/10) ∧ (4/10 < g ∧ g < 6/10) ∧
  (4/10 < h ∧ h < 6/10) ∧ (-21/10 < k ∧ k < -19/10)

def nearRight (v m n f g h k : ℝ) :=
  (3/4 ≤ v ∧ v < 1 ∧ -1/3 ≤ m ∧ m < 0 ∧ n = 1) ∧
  (4/10 < f ∧ f < 6/10) ∧ (-6/10 < g ∧ g < -4/10) ∧
  (19/10 < h ∧ h < 21/10) ∧ (-21/10 < k ∧ k < -19/10)

theorem slopes (v m n f g h k : ℝ)
    (table : nearLeft v m n f g h k ∨ nearRight v m n f g h k) :
    -f < m ∧ m < -g ∧ -g < n ∧ n < h ∧ n < -k ∧
    (v ≤ 1/4 → h < 3/5) ∧ (3/4 ≤ v → f < 3/5 ∧ g < 3/5) := by
  unfold nearLeft nearRight at table
  rcases table with ⟨⟨_,_,_,_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩ |
    ⟨⟨_,_,_,_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩ <;>
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      fun _ => by linarith, fun _ => ⟨by linarith, by linarith⟩⟩

-- Necessary open half-planes for interiors in table order.
def region (v m n : ℝ) (i : Fin 4) (p : P) : Prop :=
  let x := p.1
  let y := p.2
  let left := x < v ∧ n*(x-1) < y ∧ (3/4 ≤ v → y < -(1-v)+3/5*(v-x))
  match i with
  | 0 => left ∧ m*x < y
  | 1 => left ∧ y < m*x
  | 2 => v < x ∧ n*(x-1) < y ∧ (v ≤ 1/4 → y < -v+3/5*(x-v))
  | 3 => x < 1 ∧ y < n*(x-1)

theorem separate (v m n : ℝ) (i j : Fin 4) (p : P)
    (hi : region v m n i p) (hj : region v m n j p) : i = j := by
  rcases cases4 i with rfl|rfl|rfl|rfl <;>
    rcases cases4 j with rfl|rfl|rfl|rfl <;>
    first | rfl | (simp only [region] at hi hj; grind)

theorem outside (v m n : ℝ) (hn : 0 < n) (i : Fin 4) (x y : ℝ)
    (hx : 1 < x) (hy : y < 0) : ¬ region v m n i (x,y) := by
  have h := mul_pos hn (sub_pos.mpr hx)
  rcases cases4 i with rfl|rfl|rfl|rfl <;> simp [region] <;> intros <;> linarith

theorem misses (v m n u w : ℝ) (hn : 0 < n) (hu : 0 < u) (hu' : u < 1)
    (hw : 0 < w) (choice : (u ≤ 1/2 ∧ v = u/2) ∨ (1/2 ≤ u ∧ v = (1+u)/2))
    (i : Fin 4) : ¬ region v m n i (u,w) := by
  have h := mul_neg_of_pos_of_neg hn (sub_neg.mpr hu')
  intro hit
  rcases cases4 i with rfl|rfl|rfl|rfl <;> simp [region] at hit
  · rcases hit with ⟨⟨_,_,upper⟩,_⟩
    rcases choice with ⟨_,_⟩|⟨_,_⟩
    · linarith
    · linarith [upper (by linarith)]
  · rcases hit with ⟨⟨_,_,upper⟩,_⟩
    rcases choice with ⟨_,_⟩|⟨_,_⟩
    · linarith
    · linarith [upper (by linarith)]
  · rcases hit with ⟨_,_,upper⟩
    rcases choice with ⟨_,_⟩|⟨_,_⟩
    · linarith [upper (by linarith)]
    · linarith
  · linarith

theorem survives (v m n : ℝ) (points : Fin 3 → P) :
    ∃ i : Fin 4, ∀ j, ¬ region v m n i (points j) := by
  by_contra! h
  choose f hf using h
  have inj : Function.Injective f := by
    intro i j eq
    exact separate v m n i j _ (hf i) (eq.symm ▸ hf j)
  have bad := Fintype.card_le_of_injective f inj
  simp at bad

end Speed.Split
#print axioms Speed.Split.slopes
#print axioms Speed.Split.separate
#print axioms Speed.Split.outside
#print axioms Speed.Split.misses
#print axioms Speed.Split.survives
