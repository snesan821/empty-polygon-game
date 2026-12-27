import Shield
noncomputable section
namespace Polygon
open Set Filter Topology

theorem rotate (a b c : P) : turn b c a = turn a b c := by unfold turn; ring
theorem swap (a b c : P) : turn b a c = -turn a b c := by unfold turn; ring

theorem legal_of {S : Set P} {d : P} (gp : GP S) (fresh : d ∉ S)
    (off : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → turn a b d ≠ 0) : Legal S d := by
  refine ⟨fresh,?_⟩
  rintro a (rfl|ha) b (rfl|hb) c (rfl|hc) ab bc ac <;> try contradiction
  · rw [← rotate]; exact off _ hb _ hc bc
  · rw [swap,← rotate]; exact neg_ne_zero.mpr (off _ ha _ hc ac)
  · exact off _ ha _ hb ab
  · exact gp _ ha _ hb _ hc ab bc ac

def L (o t : ℝ) : Set P := {a | a.1 = t*Y o a}
theorem on_ray (o t y : ℝ) : ray o t y ∈ L o t := by
  change t*y = t*Y o (ray o t y); rw [Y_ray]
theorem on_iff {o t : ℝ} {a : P} (ha : Y o a ≠ 0) : a ∈ L o t ↔ dir o a = t :=
  (div_eq_iff ha).symm
theorem on_ne {o t : ℝ} {a : P} (h : a ∈ L o t) (ne : a ≠ (0,o)) : Y o a ≠ 0 := by
  intro e
  apply ne
  ext
  · change a.1 = t*Y o a at h; simpa [e] using h
  · exact sub_eq_zero.mp e

def Room (o : ℝ) (S : Set P) (t : ℝ) := (S ∩ L o t).Subsingleton
def Free (o : ℝ) (S : Set P) (t : ℝ) := ∀ a ∈ S, a ∉ L o t
def Single (o : ℝ) (S : Set P) (t : ℝ) := Room o S t ∧ ¬ Free o S t

variable {o t : ℝ} {a b : P} {S T : Set P}
theorem Room.sub (h : Room o T t) (s : S ⊆ T) : Room o S t :=
  fun _ ha _ hb => h ⟨s ha.1,ha.2⟩ ⟨s hb.1,hb.2⟩
theorem Free.sub (h : Free o T t) (s : S ⊆ T) : Free o S t :=
  fun a ha => h a (s ha)
theorem Free.room (h : Free o S t) : Room o S t :=
  fun _ ha => (h _ ha.1 ha.2).elim
theorem Free.add (h : Free o S t) (u : a ∉ L o t) : Free o (insert a S) t := by
  rintro _ (rfl|ha)
  · exact u
  · exact h _ ha
theorem Free.insert (h : Free o S t) (a : P) : Room o (insert a S) t := by
  rintro _ ⟨rfl|ha,la⟩ _ ⟨rfl|hb,lb⟩
  · rfl
  · exact (h _ hb lb).elim
  · exact (h _ ha la).elim
  · exact (h _ ha la).elim

theorem room_free (h : Room o (insert a S) t) (la : a ∈ L o t) (na : a ∉ S) :
    Free o S t := by
  intro b hb lb
  exact na ((h ⟨Or.inr hb,lb⟩ ⟨Or.inl rfl,la⟩) ▸ hb)

theorem collinear (ha : a ∈ L o t) (hb : b ∈ L o t) {d : P} (hd : d ∈ L o t) :
    turn a b d = 0 := by
  unfold L Y at ha hb hd
  simp only [mem_ofPred_eq] at ha hb hd
  unfold turn; rw [ha,hb,hd]; ring

theorem Legal.room {d : P} (h : Legal S d) (hd : d ∈ L o t) :
    Room o S t := by
  intro a ha b hb
  by_contra e
  exact h.2 a (Or.inr ha.1) b (Or.inr hb.1) d (Or.inl rfl) e
    (fun eq => h.1 (eq ▸ hb.1)) (fun eq => h.1 (eq ▸ ha.1))
    (collinear ha.2 hb.2 hd)

theorem free_around (fin : S.Finite) (pole : ((0,o) : P) ∉ S) (u : ℝ) :
    ∀ᶠ t in 𝓝 u, t ≠ u → Free o S t := by
  have all : ∀ᶠ t in 𝓝 u, ∀ a ∈ S, t ≠ u → a ∉ L o t := by
    refine fin.eventually_all.mpr fun a ha => ?_
    by_cases e : dir o a = u
    · exact Eventually.of_forall fun t nt l =>
        nt (((on_iff (on_ne l (fun eq => pole (eq ▸ ha)))).mp l).symm.trans e)
    · filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
        (show u ∈ ({dir o a} : Set ℝ)ᶜ from Ne.symm e)] with t ht _ l
      exact ht (((on_iff (on_ne l (fun eq => pole (eq ▸ ha)))).mp l).symm)
  exact all.mono fun _ h ne a ha => h a ha ne

theorem affine_forbidden (ne : a ≠ b) (h : a ∉ L o t ∨ b ∉ L o t) :
    {y | turn a b (ray o t y) = 0}.Subsingleton := by
  intro u hu v hv
  by_contra diff
  simp only [mem_ofPred_eq,turn,ray] at hu hv
  have e : b.1-a.1 = t*(b.2-a.2) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr diff)
    linear_combination hu - hv
  have y : b.2-a.2 ≠ 0 := by
    intro g; apply ne; rw [g,mul_zero] at e
    exact Prod.ext (sub_eq_zero.mp e).symm (sub_eq_zero.mp g).symm
  have la : a.1 = t*(a.2-o) := by
    apply mul_right_cancel₀ y
    rw [e] at hu; linear_combination hu
  have lb : b.1 = t*(b.2-o) := by linear_combination e + la
  exact h.elim (· la) (· lb)

/-- On a line with at most one occupant, only finitely many heights fail. -/
theorem finite_illegal (fin : S.Finite) (gp : GP S) (room : Room o S t) :
    {y | ¬ Legal S (ray o t y)}.Finite := by
  let bad (a b : P) := {y | a ≠ b ∧ turn a b (ray o t y) = 0}
  have f (a : P) (ha : a ∈ S) (b : P) (hb : b ∈ S) : (bad a b).Finite := by
    by_cases e : a = b
    · simp [bad,e]
    · have h : a ∉ L o t ∨ b ∉ L o t := or_iff_not_imp_left.mpr
        fun k l => e (room ⟨ha,not_not.mp k⟩ ⟨hb,l⟩)
      exact (affine_forbidden e h).finite.subset fun _ hy => hy.2
  refine ((fin.image (Y o)).union (fin.biUnion fun a ha => fin.biUnion (f a ha))).subset ?_
  intro y hy
  by_contra m
  apply hy
  apply legal_of gp
  · exact fun k => m (Or.inl ⟨_,k,Y_ray ..⟩)
  intro a ha b hb ne eq
  exact m (Or.inr (mem_biUnion ha (mem_biUnion hb ⟨ne,eq⟩)))

theorem choose_offset (F : Set ℝ) (fin : F.Finite) {m k : ℝ} (hk : k ≠ 0)
    {D : ℝ → Prop} (h : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < e → D e) :
    ∃ e, 0 < e ∧ D e ∧ m+e*k ∉ F := by
  have ev : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < e → m+e*k ∉ F := by
    have all : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ y ∈ F, 0 < e → m+e*k ≠ y := by
      refine fin.eventually_all.mpr fun y _ => ?_
      by_cases hy : m = y
      · exact Eventually.of_forall fun e he eq => mul_ne_zero he.ne' hk (by
          simpa [← hy] using eq)
      · exact ((isClosed_singleton.isOpen_compl.preimage
          (show Continuous (fun e : ℝ => m+e*k) by fun_prop)).eventually_mem
          (show (0:ℝ) ∈ (fun e : ℝ => m+e*k) ⁻¹' ({y} : Set ℝ)ᶜ by simpa using hy)).mono
            fun _ he _ => he
    exact all.mono fun _ he hp hf => he _ hf hp rfl
  obtain ⟨e,⟨hd,hf⟩,he⟩ := (((h.and ev).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  exact ⟨e,he,hd he,hf he⟩

#print axioms finite_illegal
end Polygon
