import Protect
noncomputable section
namespace Polygon
open Finset
open scoped Classical
variable {ι C δ : Type} [Fintype ι] [Fintype C] [Fintype δ]
  [DecidableEq ι] [DecidableEq C] [DecidableEq δ]
  {a : Board} {s k : ℕ} {f : Sites ι} {D : Defense s k}
  {d : Catalog ι C δ} {S : Finset (Star ι C δ)} {T R : Finset ι}

theorem protect (r : Reach D a) (reg : Regular f) (inj : ∀ i ∈ R, Function.Injective (d i))
    (sub : S ⊆ stars R) (h : Active a f d S T) :
    ∃ b U, Reach D b ∧ U ⊆ S ∧ Active b f d U ∅ ∧
      Fintype.card δ * mass s d T S ≤ Fintype.card δ * mass s d ∅ U +
        s * ∑ u ∈ T, chargeR s d R u := by
  induction T using Finset.strongInductionOn generalizing a S with
  | _ T ih =>
    by_cases ne : T.Nonempty
    · obtain ⟨u,hu,maxi⟩ := T.exists_max_image (fun u => mass s d T (through d S u)) ne
      obtain ⟨b,V,rb,v,l,j⟩ := protect_one r reg inj sub h hu maxi
      obtain ⟨c,U,rc,w,m,y⟩ := ih (T.erase u) (erase_ssubset hu) rb (v.trans sub) l
      refine ⟨c,U,rc,w.trans v,m,?_⟩
      rw [← add_sum_erase _ _ hu,mul_add]
      omega
    · rw [not_nonempty_iff_eq_empty.mp ne] at h ⊢
      exact ⟨a,S,r,Subset.refl _,h,by simp⟩

omit [DecidableEq δ] [Fintype ι] in
theorem charge_sum (s : ℕ) (d : Catalog ι C δ) (R T : Finset ι) :
    ∑ u ∈ T, chargeR s d R u ≤
      T.card*(Fintype.card δ*(2*Fintype.card (C → δ)*maxWt s C)) +
      (R.card*Fintype.card (C → δ)*Fintype.card C)*maxWt s C := by
  unfold chargeR
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul]
  have x := incidence_sum d (stars R) T
  rw [stars_card] at x
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ x) _

def inRow (S : Finset (Star ι C δ)) (i : ι) := S.filter fun z => z.1 = i

def cols (S : Finset (Star ι C δ)) (d : Catalog ι C δ) (i : ι) (c : C) :=
  (inRow S i).image fun z => d i (c,z.2 c)

def loaded (R : Finset ι) (S : Finset (Star ι C δ)) (d : Catalog ι C δ) (L : ℕ) :=
  R.filter fun i => ∀ c, L ≤ (cols S d i c).card

omit [Fintype ι] [DecidableEq δ] in
theorem few_choices (inj : ∀ i ∈ R, Function.Injective (d i)) (sub : S ⊆ stars R)
    (i : ι) (c : C) :
    (inRow S i).card * Fintype.card δ ≤ (cols S d i c).card * Fintype.card (C → δ) := by
  have h (z) (hz : z ∈ inRow S i) :
      ∃ v ∈ cols S d i c, z ∈ (through d S v).filter (fun y => y.1 = i) := by
    obtain ⟨m,e⟩ := mem_filter.mp hz
    exact ⟨d i (c,z.2 c),mem_image.mpr ⟨z,hz,rfl⟩,mem_filter.mpr
      ⟨mem_filter.mpr ⟨m,by rw [← e]; exact options_mem ..⟩,e⟩⟩
  have b := mass_cover (inRow S i) (cols S d i c) (fun _ => Fintype.card δ)
    (fun v z => z ∈ (through d S v).filter fun y => y.1 = i) h
  rw [sum_const,nsmul_eq_mul] at b
  apply b.trans
  apply sum_at_most
  intro v _
  rw [sum_const,nsmul_eq_mul]
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (concentrated inj sub i v)
  intro z h; simp only [mem_filter] at h ⊢; exact h.2

omit [Fintype ι] in
theorem count_loaded (inj : ∀ i ∈ R, Function.Injective (d i)) (sub : S ⊆ stars R)
    (L : ℕ) :
    S.card * Fintype.card δ ≤
      (loaded R S d L).card * (Fintype.card (C → δ)*Fintype.card δ) +
      R.card * (L*Fintype.card (C → δ)) := by
  have full (i : ι) : (inRow S i).card ≤ Fintype.card (C → δ) := by
    have h : inRow S i ⊆ stars {i} := fun _ h =>
      mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp h).2,mem_univ _⟩
    exact (card_le_card h).trans (by simp [stars])
  have eq : ∑ i ∈ R, (inRow S i).card = S.card :=
    fibers Prod.fst fun _ h => (mem_product.mp (sub h)).1
  rw [← eq,sum_mul]
  let W := Fintype.card (C → δ)
  have h (i) (hi : i ∈ R) :
      (inRow S i).card * Fintype.card δ ≤
      (if (∀ c, L ≤ (cols S d i c).card) then W*Fintype.card δ else 0) + L*W := by
    split
    · exact (Nat.mul_le_mul_right _ (full i)).trans (Nat.le_add_right ..)
    · rename_i u
      obtain ⟨c,k⟩ := not_forall.mp u
      rw [zero_add]
      exact (few_choices inj sub i c).trans (Nat.mul_le_mul_right _ (le_of_not_ge k))
  have m := sum_le_sum h
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at m
  exact m

theorem stock_arith (D R W K H L T s M : ℕ) (w : 0 < W)
    (enough : K*(L+s*H) + 1 ≤ D)
    (h : D*(R*W) ≤ (M*(W*D) + R*(L*W))*K +
        s*(T*(D*(2*W*K)) + (R*W*H)*K)) :
    R ≤ (M+2*s*T)*D*K := by
  apply le_of_mul_le_mul_left _ w
  nlinarith only [h,Nat.mul_le_mul_right (R*W) enough]

theorem protected_rows [Nonempty δ] (r : Reach D a) (reg : Regular f)
    (inj : ∀ i ∈ R, Function.Injective (d i)) (h : Active a f d (stars R) T)
    (L : ℕ) (enough : maxWt s C*(L+s*Fintype.card C) + 1 ≤ Fintype.card δ) :
    ∃ b S, Reach D b ∧ S ⊆ stars R ∧ Active b f d S ∅ ∧
      R.card ≤ ((loaded R S d L).card+2*s*T.card)*Fintype.card δ*maxWt s C := by
  obtain ⟨b,U,rb,sub,act,m⟩ := protect r reg inj (Subset.refl _) h
  refine ⟨b,U,rb,sub,act,stock_arith _ _ (Fintype.card (C → δ)) _ _ _ _ _ _ Fintype.card_pos enough ?_⟩
  have start := (mass_bound s d T (stars R)).1
  rw [stars_card] at start
  apply (Nat.mul_le_mul_left _ start).trans
  apply m.trans
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (charge_sum ..))
  apply (Nat.mul_le_mul_left _ (mass_bound ..).2).trans
  rw [← mul_assoc,mul_comm (Fintype.card δ)]
  exact Nat.mul_le_mul_right _ (count_loaded inj sub L)

#print axioms protected_rows
end Polygon
