import Many
import Prescribed
noncomputable section
namespace Polygon
open Finset
abbrev Star (ι C δ : Type) := ι × (C → δ)
abbrev Catalog (ι C δ : Type) := ι → C × δ → ι

variable {ι C δ : Type} [Fintype C] [Fintype δ] [DecidableEq ι] [DecidableEq C] [DecidableEq δ]

def stars (R : Finset ι) : Finset (Star ι C δ) := R ×ˢ univ
def options (d : Catalog ι C δ) (z : Star ι C δ) :=
  univ.image fun c => d z.1 (c,z.2 c)
def through (d : Catalog ι C δ) (S : Finset (Star ι C δ)) (u : ι) :=
  S.filter fun z => u ∈ options d z

variable {R T : Finset ι} {d : Catalog ι C δ} {S : Finset (Star ι C δ)} {u v : ι}

omit [DecidableEq ι] [DecidableEq δ] in
theorem stars_card (R : Finset ι) : (stars R : Finset (Star ι C δ)).card =
    R.card * Fintype.card (C → δ) := by simp [stars]

omit [Fintype δ] [DecidableEq C] [DecidableEq δ] in
theorem options_mem (d : Catalog ι C δ) (z : Star ι C δ) (c : C) :
    d z.1 (c,z.2 c) ∈ options d z := mem_image.mpr ⟨_,mem_univ _,rfl⟩

omit [Fintype δ] [DecidableEq C] [DecidableEq δ] in
theorem options_card (d : Catalog ι C δ) (z : Star ι C δ) :
    (options d z).card ≤ Fintype.card C := card_image_le.trans_eq card_univ

omit [Fintype δ] [DecidableEq C] [DecidableEq δ] in
theorem incidence_sum (d : Catalog ι C δ) (S : Finset (Star ι C δ)) (T : Finset ι) :
    ∑ u ∈ T, (through d S u).card ≤ S.card * Fintype.card C := by
  simp only [through,card_eq_sum_ones,sum_filter]
  rw [sum_comm,← card_eq_sum_ones]
  apply sum_at_most
  intro z _
  rw [← sum_filter,← card_eq_sum_ones]
  exact (card_le_card (show T.filter (fun u => u ∈ options d z) ⊆ options d z from
    fun _ h => (mem_filter.mp h).2)).trans (options_card ..)

omit [DecidableEq δ] in
/-- To count stars hit at two distinct sites, replace the choice at the
second site by an arbitrary value. The row and the second site determine
the erased coordinate and its old value. The first site is retained. -/
theorem replace_bound (inj : ∀ i ∈ R, Function.Injective (d i))
    (sub : S ⊆ stars R) (used : ∀ z ∈ S, v ∈ options d z)
    {A : Finset (Star ι C δ)}
    (keep : ∀ z ∈ S, ∀ c, d z.1 (c,z.2 c) = v → ∀ k,
      (z.1, Function.update z.2 c k) ∈ A) :
    S.card * Fintype.card δ ≤ A.card := by
  have h (z) (hz : z ∈ S) : ∃ c, d z.1 (c,z.2 c) = v := by
    obtain ⟨c,_,e⟩ := mem_image.mp (used z hz)
    exact ⟨c,e⟩
  by_cases empty : S.Nonempty
  · obtain ⟨z,hz⟩ := empty
    obtain ⟨w,_⟩ := h z hz
    have : Nonempty C := ⟨w⟩
    choose! c hc using h
    let code (p : Star ι C δ × δ) : Star ι C δ :=
      (p.1.1,Function.update p.1.2 (c p.1) p.2)
    rw [← card_univ,← card_product]
    apply card_le_card_of_injOn code
    · exact fun p hp => keep _ (mem_product.mp hp).1 _ (hc _ (mem_product.mp hp).1) _
    rintro ⟨⟨i,x⟩,k⟩ hx ⟨⟨j,y⟩,l⟩ hy e
    obtain ⟨rfl,eq⟩ := Prod.mk.inj e
    have sx := (mem_product.mp hx).1
    have sy := (mem_product.mp hy).1
    have pair := inj i (mem_product.mp (sub sx)).1 ((hc (i,x) sx).trans (hc (i,y) sy).symm)
    obtain ⟨cc,xy⟩ := Prod.mk.inj pair
    change Function.update x (c (i,x)) k = Function.update y (c (i,y)) l at eq
    rw [cc] at eq
    have kl : k = l := by simpa using congrFun eq (c (i,y))
    have m : x = y := by
      funext a
      by_cases ca : a = c (i,y)
      · subst a; simpa [cc] using xy
      · simpa [Function.update_of_ne ca] using congrFun eq a
    rw [kl,m]
  · simp [not_nonempty_iff_eq_empty.mp empty]

omit [DecidableEq δ] in
theorem double_bound (inj : ∀ i ∈ R, Function.Injective (d i))
    (sub : S ⊆ stars R) (ne : u ≠ v) :
    (through d (through d S v) u).card * Fintype.card δ ≤ (through d (stars R) u).card := by
  refine replace_bound (v := v) inj ((filter_subset ..).trans ((filter_subset ..).trans sub))
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2) ?_
  intro z hz c e k
  obtain ⟨m,h⟩ := mem_filter.mp hz
  obtain ⟨j,_,q⟩ := mem_image.mp h
  have diff : j ≠ c := fun eq => ne (q.symm.trans (eq.symm ▸ e))
  refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp (sub (mem_filter.mp m).1)).1,
    mem_univ _⟩,mem_image.mpr ⟨j,mem_univ _,?_⟩⟩
  simpa [Function.update_of_ne diff] using q

omit [DecidableEq δ] in
theorem concentrated (inj : ∀ i ∈ R, Function.Injective (d i))
    (sub : S ⊆ stars R) (i : ι) (v : ι) :
    ((through d S v).filter fun z => z.1 = i).card * Fintype.card δ ≤
      Fintype.card (C → δ) := by
  have k : (stars {i} : Finset (Star ι C δ)).card = Fintype.card (C → δ) := by simp [stars]
  apply le_trans _ k.le
  exact replace_bound (v := v) inj ((filter_subset ..).trans ((filter_subset ..).trans sub))
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2)
    (fun _ h _ _ _ => mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp h).2,mem_univ _⟩)

#print axioms double_bound
end Polygon
