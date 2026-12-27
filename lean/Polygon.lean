import Many
noncomputable section
namespace Polygon
open Set Filter Topology

/-- Membership in every closed oriented half-plane containing S. We need
only the forward implication from Mathlib's convex hull. -/
def Cage (S : Set P) (x : P) :=
  ∀ p q : P, ∀ t : ℝ, (∀ a ∈ S, t ≤ turn p q a) → t ≤ turn p q x

theorem hull_cage {S : Set P} {x : P} (h : x ∈ convexHull ℝ S) : Cage S x := by
  intro p q t all
  suffices Convex ℝ {a | t ≤ turn p q a} from convexHull_min (fun a ha => all a ha) this h
  intro a ha b hb u v hu hv sum
  change t ≤ turn p q a at ha
  change t ≤ turn p q b at hb
  change t ≤ turn p q (u • a + v • b)
  have e : turn p q (u • a + v • b) = u*turn p q a + v*turn p q b := by
    simp only [turn,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination (q.1*p.2 - q.2*p.1)*sum
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left ha hu,mul_le_mul_of_nonneg_left hb hv,
    congrArg (fun z => z*t) sum]

theorem Cage.upper {S : Set P} {x : P} (h : Cage S x) (p q : P) (t : ℝ)
    (u : ∀ a ∈ S, turn p q a ≤ t) : turn p q x ≤ t := by
  have k := h q p (-t) fun a ha => by rw [swap]; exact neg_le_neg (u a ha)
  rwa [swap, neg_le_neg_iff] at k

theorem Cage.abs {S : Set P} {x : P} (h : Cage S x) (p q : P) (t : ℝ)
    (u : ∀ a ∈ S, |turn p q a| ≤ t) : |turn p q x| ≤ t :=
  abs_le.mpr ⟨h p q _ (fun _ ha => (abs_le.mp (u _ ha)).1),
    h.upper p q _ (fun _ ha => (abs_le.mp (u _ ha)).2)⟩

def Four (l a b r : P) :=
  0 < turn l a b ∧ 0 < turn l a r ∧ 0 < turn l b r ∧ 0 < turn a b r

def Five (l a z b r : P) :=
  Four l a b r ∧ 0 < turn l a z ∧ 0 < turn l z b ∧ 0 < turn l z r ∧
  0 < turn a z b ∧ 0 < turn a z r ∧ 0 < turn z b r

theorem Five.rot {l a z b r : P} (h : Five l a z b r) : Five a z b r l := by
  obtain ⟨⟨u,v,w,x⟩,i,j,k,m,n,o⟩ := h
  exact ⟨⟨n,by rwa [rotate],by rwa [rotate],by rwa [rotate]⟩,m,x,by rwa [rotate],o,
    by rwa [rotate],by rwa [rotate]⟩

theorem Five.first {l a z b r : P} (h : Five l a z b r) :
    l ∉ convexHull ℝ ({l,a,z,b,r} \ {l} : Set P) := by
  intro k
  have w := hull_cage k r a 0 (by
    rintro x ⟨hx,ne⟩
    rcases hx with e|e|e|e|e
    · exact (ne e).elim
    · rw [e]; unfold turn; linarith
    · rw [e,← rotate]; exact h.2.2.2.2.2.1.le
    · rw [e,← rotate]; exact h.1.2.2.2.le
    · change x = r at e; rw [e]; simp [turn])
  rw [swap,rotate] at w
  linarith [h.1.2.1]

theorem Five.vertices {l a z b r : P} (h : Five l a z b r) :
    Vertices {l,a,z,b,r} := by
  have rot (a b c d e : P) : ({a,b,c,d,e} : Set P) = {b,c,d,e,a} := by
    ext; simp only [mem_insert_iff,mem_singleton_iff]; tauto
  intro x hx
  rcases hx with e|e|e|e|e
  · rw [e]; exact h.first
  · rw [e,rot]; exact h.rot.first
  · rw [e,rot,rot a]; exact h.rot.rot.first
  · rw [e,rot,rot a,rot z]; exact h.rot.rot.rot.first
  · change x = r at e
    rw [e,rot,rot a,rot z,rot b]; exact h.rot.rot.rot.rot.first

theorem distinct {a b c : P} (h : 0 < turn a b c) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> simp [turn] at h; linarith

theorem Five.win {l a z b r : P} {d : Board} (h : Five l a z b r)
    (m : ({l,a,z,b,r} : Set P) ⊆ d.maker)
    (empty : ∀ x ∈ d.all, Cage {l,a,z,b,r} x → x ∈ ({l,a,z,b,r} : Set P)) :
    Hole 5 d := by
  classical
  refine ⟨by decide,{l,a,z,b,r},?_,?_,?_,?_⟩
  · obtain ⟨la,az,lz⟩ := distinct h.2.1
    obtain ⟨_,ab,lb⟩ := distinct h.1.1
    obtain ⟨_,ar,lr⟩ := distinct h.1.2.1
    obtain ⟨zb,br,zr⟩ := distinct h.2.2.2.2.2.2
    rw [Finset.card_insert_of_notMem (by simp [la,lz,lb,lr]),
      Finset.card_insert_of_notMem (by simp [az,ab,ar]),
      Finset.card_insert_of_notMem (by simp [zb,zr]),
      Finset.card_insert_of_notMem (by simpa using br),Finset.card_singleton]
  · simpa using m
  · simpa using h.vertices
  · simp only [Finset.coe_insert,Finset.coe_singleton]
    exact Subset.antisymm (fun x hx => empty x hx.2 (hull_cage hx.1))
      (fun x hx => ⟨subset_convexHull ℝ _ hx,Or.inl (m hx)⟩)

#print axioms Five.win
end Polygon
