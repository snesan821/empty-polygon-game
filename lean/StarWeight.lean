import Stars
noncomputable section
namespace Polygon
open Finset
open scoped Classical
variable {ι C δ : Type} [Fintype C] [DecidableEq ι]
  {s : ℕ} {d : Catalog ι C δ} {S : Finset (Star ι C δ)} {T : Finset ι} {u v : ι}

def sw (s : ℕ) (d : Catalog ι C δ) (T : Finset ι) (z : Star ι C δ) :=
  (s+1)^((options d z) \ T).card
def mass (s : ℕ) (d : Catalog ι C δ) (T : Finset ι) (S : Finset (Star ι C δ)) :=
  ∑ z ∈ S, sw s d T z
def maxWt (s : ℕ) (C : Type) [Fintype C] := (s+1)^Fintype.card C

theorem sw_bound (s : ℕ) (d : Catalog ι C δ) (T : Finset ι) (z : Star ι C δ) :
    1 ≤ sw s d T z ∧ sw s d T z ≤ maxWt s C := by
  unfold sw maxWt
  exact ⟨Nat.one_le_pow _ _ (by omega),Nat.pow_le_pow_right (by omega)
    ((card_le_card sdiff_subset).trans (options_card ..))⟩

theorem mass_bound (s : ℕ) (d : Catalog ι C δ) (T : Finset ι) (S : Finset (Star ι C δ)) :
    S.card ≤ mass s d T S ∧ mass s d T S ≤ S.card * maxWt s C := by
  refine ⟨?_,sum_at_most (fun _ _ => (sw_bound ..).2)⟩
  rw [card_eq_sum_ones]
  exact sum_le_sum (fun _ _ => (sw_bound ..).1)

theorem sw_gain (s : ℕ) (d : Catalog ι C δ) (hu : u ∈ T) (z : Star ι C δ) :
    sw s d (T.erase u) z = sw s d T z +
      if u ∈ options d z then s*sw s d T z else 0 := by
  unfold sw
  by_cases h : u ∈ options d z
  · have a : options d z \ T.erase u = insert u (options d z \ T) := by
      ext i
      by_cases n : i = u
      · simp [n,h]
      · simp [n]
    rw [a,card_insert_of_notMem (by simp [hu]),pow_succ,ite_eq_left h]
    ring
  · have a : options d z \ T.erase u = options d z \ T := by
      ext i
      by_cases n : i = u
      · simp [n,h]
      · simp [n]
    rw [a,ite_eq_right h,add_zero]

theorem mass_gain (s : ℕ) (d : Catalog ι C δ) (S : Finset (Star ι C δ)) (hu : u ∈ T) :
    mass s d (T.erase u) S = mass s d T S + s*mass s d T (through d S u) := by
  simp only [mass,sw_gain s d hu,sum_add_distrib,through,sum_filter,mul_sum,mul_ite,mul_zero]

variable [Fintype δ] [DecidableEq C] {R : Finset ι}

theorem mass_site (inj : ∀ i ∈ R, Function.Injective (d i))
    (sub : S ⊆ stars R) (hu : u ∈ T) (ne : u ≠ v)
    (maxi : mass s d T (through d S v) ≤ mass s d T (through d S u)) :
    Fintype.card δ * mass s d (T.erase u) (through d S v) ≤
      Fintype.card δ * mass s d T (through d S u) +
      (through d (stars R) u).card * maxWt s C := by
  let Y := through d S v
  have e : mass s d (T.erase u) Y ≤ mass s d T Y + mass s d (T.erase u) (through d Y u) := by
    unfold mass through
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro z _
    by_cases h : u ∈ options d z
    · rw [ite_eq_left h]; exact Nat.le_add_left ..
    · rw [sw_gain _ _ hu,ite_eq_right h,ite_eq_right h]
  refine (Nat.mul_le_mul_left _ e).trans ?_
  rw [mul_add]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ maxi)
  have k := (mass_bound s d (T.erase u) (through d Y u)).2
  apply (Nat.mul_le_mul_left (Fintype.card δ) k).trans
  rw [← mul_assoc,mul_comm (Fintype.card δ)]
  exact Nat.mul_le_mul_right _ (double_bound inj sub ne)

variable [DecidableEq δ]
def touches (f : Sites ι) (d : Catalog ι C δ) (x : P) (z : Star ι C δ) :=
  ∃ v ∈ options d z, line f (z.1,v) x = 0

omit [DecidableEq C] in
theorem few_rows [Fintype ι] {f : Sites ι} (reg : Regular f) (x : P)
    (no : ∀ i, x ≠ site f (.inr i)) :
    (univ.filter fun i => ∃ j, line f (i,j) x = 0).card ≤ 2 := by
  let H := univ.filter fun i => ∃ j, line f (i,j) x = 0
  by_cases ex : ∃ i, x = site f (.inl i)
  · obtain ⟨i,eq⟩ := ex
    have sub : H ⊆ {i} := by
      intro l hl
      obtain ⟨j,k⟩ := (mem_filter.mp hl).2
      rw [eq] at k
      have a := (reg.on_site _ _).mp k
      simp [Incident,left,right] at a
      exact mem_singleton.mpr a.symm
    exact (card_le_card sub).trans (by simp)
  have all : ∀ u, x ≠ site f u := by
    rintro (i|j)
    · exact fun h => ex ⟨i,h⟩
    · exact no j
  have sub : H ⊆ (univ.filter fun e => line f e x = 0).image Prod.fst := by
    intro i hi
    obtain ⟨j,k⟩ := (mem_filter.mp hi).2
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,k⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (reg.two_lines all _))

omit [DecidableEq δ] in
theorem mass_off [Fintype ι] {f : Sites ι} (reg : Regular f) (x : P)
    (no : ∀ i, x ≠ site f (.inr i)) (s : ℕ) (T : Finset ι) (S : Finset (Star ι C δ))
    (d : Catalog ι C δ) :
    mass s d T (S.filter (touches f d x)) ≤ (2*Fintype.card (C → δ))*maxWt s C := by
  let L := univ.filter fun i => ∃ j, line f (i,j) x = 0
  have sub : S.filter (touches f d x) ⊆ stars L := by
    intro z hz
    obtain ⟨v,_,l⟩ := (mem_filter.mp hz).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,v,l⟩,mem_univ _⟩
  apply (mass_bound ..).2.trans
  apply Nat.mul_le_mul_right
  exact (card_le_card sub).trans ((stars_card L).le.trans (Nat.mul_le_mul_right _ (few_rows reg x no)))

#print axioms mass_site
end Polygon
