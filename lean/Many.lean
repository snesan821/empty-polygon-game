import Weight
noncomputable section
namespace Polygon
open Finset
open scoped Classical

-- A union bound for sums, including multiple witnesses and empty fibers.
theorem mass_cover {α β : Type} (E : Finset α) (T : Finset β)
    (w : α → ℕ) (R : β → α → Prop)
    (h : ∀ i ∈ E, ∃ t ∈ T, R t i) :
    ∑ i ∈ E, w i ≤ ∑ t ∈ T, ∑ i ∈ E with R t i, w i := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  obtain ⟨t,ht,r⟩ := h _ hi
  exact (show w i ≤ if R t i then w i else 0 by simp [r]).trans
    (single_le_sum (f := fun t => if R t i then w i else 0) (fun _ _ => Nat.zero_le _) ht)

def cost (s : ℕ) := (s+1)^2 + s*(2*(s+1)^2)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s k : ℕ} {D : Defense s k}
  {f : Sites ι} {e : Edge ι} {E G : Finset (Edge ι)} {a b : Board}

theorem one_attack (reg : Regular f) (r : Reach D b)
    (fixed : ∀ i ∈ insert e G, Fixed b f i) (x : P) (hx : x ∈ b.all)
    (maxi : ∀ i ∈ E, total s (insert i G) E ≤ total s (insert e G) E)
    (pos : 0 < s) :
    total s (insert e G) (E.filter fun i => line f i x = 0) ≤
      (total s (insert e G) E - total s G E)/s + 2*(s+1)^2 := by
  let S := E.filter fun i => line f i x = 0
  by_cases site_hit : ∃ u, x = site f u
  · obtain ⟨u,rfl⟩ := site_hit
    have incident (i) (hi : i ∈ S) := (reg.on_site i u).mp (mem_filter.mp hi).2
    have free : ¬ Locked (insert e G) u := by
      rintro ⟨i,hi,m⟩
      exact (fixed i hi).safe reg r.gp m hx
    have old : ¬ Locked G u := by
      rintro ⟨i,hi,m⟩
      exact free ⟨i,mem_insert_of_mem hi,m⟩
    have h := (Nat.le_div_iff_mul_le pos).mpr
      (gain_bound old maxi S (filter_subset ..) incident)
    exact (site_loss free S incident).trans (Nat.add_le_add h (by omega))
  · have no : ∀ u, x ≠ site f u := fun u h => site_hit ⟨u,h⟩
    exact (sum_at_most (fun i _ => (wt_bounds s (insert e G) i).2)).trans
      ((Nat.mul_le_mul_right _ (reg.two_lines no E)).trans (Nat.le_add_left ..))

theorem weighted_step (reg : Regular f) (r : Reach D a)
    (fixed : ∀ i ∈ G, Fixed a f i) (openE : ∀ i ∈ E, Available a f i)
    (he : e ∈ E) (maxi : ∀ i ∈ E, total s (insert i G) E ≤ total s (insert e G) E) :
    ∃ b F, Reach D b ∧ F ⊂ E ∧ (∀ i ∈ insert e G, Fixed b f i) ∧
      (∀ i ∈ F, Available b f i) ∧ total s G E ≤ total s (insert e G) F + cost s := by
  obtain ⟨b,rb,g,v,p⟩ := secure_one r reg (openE e he)
  have fix (i : Edge ι) (hi : i ∈ insert e G) : Fixed b f i := by
    rcases mem_insert.mp hi with h|h
    · exact h.symm ▸ v
    · exact (fixed i h).keep g.maker
  let T := (rb.fin.subset (show b.breaker \ a.breaker ⊆ b.all from fun _ h => Or.inr h.1)).toFinset
  have eqT : ↑T = b.breaker \ a.breaker := Set.Finite.coe_toFinset _
  have small : T.card ≤ s := by
    have := g.replies
    rw [← eqT,Set.ncard_coe_finset,one_mul] at this
    exact this
  let F := E.filter fun j => e ≠ j ∧ ∀ x ∈ T, line f j x ≠ 0
  have sub : F ⊆ E := filter_subset ..
  have diff : e ∉ F := fun m => (mem_filter.mp m).2.1 rfl
  refine ⟨b,F,rb,⟨sub,fun l => diff (l he)⟩,fix,?_,?_⟩
  · intro i hi
    obtain ⟨u,y,z⟩ := mem_filter.mp hi
    exact p i y (openE i u) (fun x hx => z _ (show x ∈ (T : Set P) by rwa [eqT]))
  let R := (E \ F).erase e
  let value := wt s (insert e G)
  have cover (i) (h : i ∈ R) : ∃ x ∈ T, line f i x = 0 := by
    obtain ⟨ne,m⟩ := mem_erase.mp h
    obtain ⟨hi,hf⟩ := mem_sdiff.mp m
    by_contra! n
    exact hf (mem_filter.mpr ⟨hi,ne.symm,n⟩)
  let inc := total s (insert e G) E - total s G E
  have loss : total s (insert e G) R ≤ inc + s*(2*(s+1)^2) := by
    have h := mass_cover R T value (fun x i => line f i x = 0) cover
    apply h.trans
    have bound (x) (hx : x ∈ T) :
        ∑ i ∈ R with line f i x = 0, value i ≤ inc/s + 2*(s+1)^2 := by
      have m : R ⊆ E := (erase_subset ..).trans sdiff_subset
      refine (sum_le_sum_of_subset (filter_subset_filter _ m)).trans ?_
      have y : x ∈ b.breaker \ a.breaker := eqT ▸ (show x ∈ (T : Set P) from hx)
      exact one_attack reg rb fix x (Or.inr y.1) maxi ((card_pos.mpr ⟨x,hx⟩).trans_le small)
    apply (sum_at_most bound).trans
    apply (Nat.mul_le_mul_right _ small).trans
    rw [mul_add,mul_comm s (inc/s)]
    exact Nat.add_le_add_right (Nat.div_mul_le_self inc s) _
  have mono : total s G E ≤ total s (insert e G) E := sum_le_sum fun _ _ => wt_mono ..
  have sum : total s (insert e G) E = total s (insert e G) F + value e + total s (insert e G) R := by
    unfold total R value
    rw [← sum_sdiff sub,← add_sum_erase _ _ (mem_sdiff.mpr ⟨he,diff⟩)]
    omega
  have w : value e ≤ (s+1)^2 := (wt_bounds ..).2
  unfold cost
  unfold inc at loss
  omega

theorem exhaust (reg : Regular f) (r : Reach D a)
    (fixed : ∀ i ∈ G, Fixed a f i) (openE : ∀ i ∈ E, Available a f i) :
    ∃ (b : Board) (H : Finset (Edge ι)), Reach D b ∧ (∀ i ∈ H, Fixed b f i) ∧
      total s G E + G.card*cost s ≤ H.card*cost s := by
  induction E using Finset.strongInductionOn generalizing a G with
  | _ E ih =>
    by_cases ne : E.Nonempty
    · obtain ⟨e,he,maxi⟩ := E.exists_max_image (fun i => total s (insert i G) E) ne
      obtain ⟨b,F,rb,ss,k,l,h⟩ := weighted_step reg r fixed openE he maxi
      obtain ⟨c,H,rc,u,w⟩ := ih F ss rb k l
      have fresh : e ∉ G := by
        intro old
        obtain ⟨_,y,hy,v⟩ := fixed e old
        exact v.2.1.ne (congrArg (along f e) ((openE e he).2 y (Or.inl hy) v.1).symm)
      rw [card_insert_of_notMem fresh,Nat.succ_mul] at w
      exact ⟨c,H,rc,u,by omega⟩
    · exact ⟨a,G,r,fixed,by simp [total,not_nonempty_iff_eq_empty.mp ne]⟩

theorem many (D : Defense s k) (K : ℕ) :
    ∃ (n : ℕ) (b : Board) (f : Sites (Fin n)) (H : Finset (Edge (Fin n))),
      Reach D b ∧ Regular f ∧ K*n < H.card ∧ ∀ i ∈ H, Fixed b f i := by
  obtain ⟨n,a,g,E,r,h,card,own⟩ := dense D (K*cost s)
  obtain ⟨f,reg,u⟩ := pivot_all r h own
  obtain ⟨b,H,rb,v,w⟩ := exhaust reg r (G := ∅) (by simp) u
  have le : E.card ≤ total s ∅ E := by
    simpa [total] using sum_le_sum (s := E) (fun j _ => (wt_bounds s ∅ j).1)
  refine ⟨n,b,f,H,rb,reg,?_,v⟩
  by_contra! bad
  have z := Nat.mul_le_mul_right (cost s) bad
  rw [mul_right_comm] at z
  omega

#print axioms many
end Polygon
