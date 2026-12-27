import Near
noncomputable section
namespace Polygon
open Set Filter Topology

def Near (o : ℝ) (c : P) (A B V : Set P) :=
  ∀ d ∈ V, ∀ a ∈ A, cross o c a d → Hit B c a d

def Shield (o : ℝ) (c : P) (A B : Set P) (r : ℝ) :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
    (cross o c a b → Hit B c a b) ∧
    ∀ d, Y o d ≠ 0 → r ≤ |dir o d-dir o c| →
      cross o c a d → cross o c b d → Hit B c a d ∨ Hit B c b d

theorem Near.mono {o : ℝ} {c : P} {A B V D : Set P} (h : Near o c A B V) (s : B ⊆ D) :
    Near o c A D V := fun d hd a ha e => (h d hd a ha e).mono s

theorem Shield.mono {o r : ℝ} {c : P} {A B D : Set P} (h : Shield o c A B r) (s : B ⊆ D) :
    Shield o c A D r := fun a ha b hb ne =>
  ⟨fun e => ((h a ha b hb ne).1 e).mono s, fun d hd hr e f =>
    ((h a ha b hb ne).2 d hd hr e f).imp (Hit.mono · s) (Hit.mono · s)⟩

/-- Away from the pole, an angular exclusion bounds both ratios. -/
theorem ratio_bound (o : ℝ) (c : P) {r : ℝ} (hr : 0 < r)
    {V : Set P} (hv : V ∈ 𝓝 ((0,o) : P)) :
    ∃ M, ∀ d, Y o d ≠ 0 → r ≤ |dir o d-dir o c| → d ∉ V → normD o c d ∈ box M := by
  have cont : Continuous (fun p : P => (p.1+dir o c*p.2,o+p.2)) := by fun_prop
  have mem : ∀ᶠ p : P in 𝓝 ((0,0) : P), (p.1+dir o c*p.2,o+p.2) ∈ V :=
    (cont.tendsto _).eventually (by simpa using hv)
  obtain ⟨ε,he,hs⟩ := Metric.eventually_nhds_iff.mp mem
  let δ := min ε (r*ε)
  have hδ : 0 < δ := lt_min he (mul_pos hr he)
  refine ⟨1/r + |Y o c|/δ + 1/δ,?_⟩
  intro d hd sep out
  have ge : r*|Y o d| ≤ |X o c d| := by
    rw [X_dir hd,abs_mul]; exact mul_le_mul_of_nonneg_right sep (abs_nonneg _)
  have large : δ ≤ |X o c d| := by
    by_contra! h
    have h1 := h.trans_le (min_le_left _ _)
    have h2 := lt_of_mul_lt_mul_left (ge.trans_lt (h.trans_le (min_le_right _ _))) hr.le
    apply out
    have m := hs (y := (X o c d,Y o d)) (by
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]
      exact ⟨h1,h2⟩)
    simpa [X,Y] using m
  have hp := hδ.trans_le large
  have inv : |1 / X o c d| ≤ 1/δ := by
    rw [abs_div,abs_one]; exact one_div_le_one_div_of_le hδ large
  have b1 : |Y o d| / |X o c d| ≤ 1/r :=
    (div_le_div_iff₀ hp hr).mpr (by simpa [mul_comm] using ge)
  have b2 := div_le_div_of_nonneg_left (abs_nonneg (Y o c)) hδ large
  have b3 : |Z c d / X o c d| ≤ 1/r + |Y o c|/δ := by
    rw [abs_div,show Z c d = Y o d-Y o c by unfold Z Y; ring]
    calc
      _ ≤ (|Y o d|+|Y o c|) / |X o c d| :=
        div_le_div_of_nonneg_right (abs_sub _ _) hp.le
      _ ≤ _ := by rw [add_div]; exact add_le_add b1 b2
  exact ⟨abs_le.mp (b3.trans (le_add_of_nonneg_right (one_div_pos.mpr hδ).le)),
    abs_le.mp (inv.trans (le_add_of_nonneg_left
      (add_nonneg (one_div_pos.mpr hr).le (div_nonneg (abs_nonneg _) hδ.le))))⟩

theorem uniform {o : ℝ} {c : P} {A : Set P} (H : Anchors o c A) (M : ℝ) :
    ∃ U ∈ 𝓝 (0 : P), ∀ i ∈ U, ∀ j ∈ U, ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      One o c a i j (normD o c b) ∧ (∀ z ∈ box M, One o c a i j z ∨ One o c b i j z) := by
  suffices ∃ U ∈ 𝓝 (0 : P), ∃ V ∈ 𝓝 (0 : P), ∀ i ∈ U, ∀ j ∈ V, ∀ a ∈ A, ∀ b ∈ A,
      a ≠ b → One o c a i j (normD o c b) ∧
      (∀ z ∈ box M, One o c a i j z ∨ One o c b i j z) by
    obtain ⟨U,hU,V,hV,h⟩ := this
    exact ⟨U ∩ V,inter_mem hU hV,fun i hi j hj => h i hi.1 j hj.2⟩
  apply split_nb
  refine H.fin.eventually_all.mpr fun a ha => H.fin.eventually_all.mpr fun b hb => ?_
  by_cases ne : a ≠ b
  · obtain ⟨U,hU,u⟩ := far_fixed H.center (H.off a ha) (H.off b hb) (H.gp a ha b hb ne)
    obtain ⟨V,hV,v⟩ := far_two H.center (H.off a ha) (H.off b hb) (H.gp a ha b hb ne) M
    have h := inter_mem hU hV
    rw [nhds_prod_eq]
    exact Eventually.mono (show ∀ᶠ p : P × P in 𝓝 0 ×ˢ 𝓝 0, p ∈ (U ∩ V) ×ˢ (U ∩ V) from
      Filter.prod_mem_prod h h) fun p hp _ =>
        ⟨u _ hp.1.1 _ hp.2.1,v _ hp.1.2 _ hp.2.2⟩
  · exact Eventually.of_forall fun _ e => (ne e).elim

theorem regions {o r : ℝ} {c : P} {A V : Set P} (H : Anchors o c A)
    (hr : 0 < r) (hv : V ∈ 𝓝 ((0,o) : P)) :
    ∃ U ∈ 𝓝 (0 : P), ∀ B, Near o c A B V →
      ∀ i ∈ B, Inward o c U i → ∀ j ∈ B, Outward o c U j → Shield o c A B r := by
  obtain ⟨M,hm⟩ := ratio_bound o c hr hv
  obtain ⟨U,hU,h⟩ := uniform H M
  refine ⟨U,hU,?_⟩
  rintro B hn _ hi ⟨i,iu,ip,rfl⟩ _ hj ⟨j,ju,jp,rfl⟩ a ha b hb ne
  have sub : ({guard o c (-Y o c) i,guard o c (Y o c) j} : Set P) ⊆ B :=
    insert_subset hi (singleton_subset_iff.mpr hj)
  obtain ⟨f,g⟩ := h _ iu _ ju a ha b hb ne
  refine ⟨fun e => (f.hit H.center e ip jp).mono sub,?_⟩
  intro d hd sep ea eb
  by_cases m : d ∈ V
  · exact Or.inl (hn d m a ha ea)
  rcases g _ (hm d hd sep m) with w|w
  · exact Or.inl ((w.hit H.center ea ip jp).mono sub)
  · exact Or.inr ((w.hit H.center eb ip jp).mono sub)

#print axioms regions
end Polygon
