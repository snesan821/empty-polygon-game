import Catalog
import Lift
noncomputable section
namespace Polygon
open Finset
open scoped Classical
variable {ι C : Type} {f g : Sites ι} {b : Edge ι → P} {E : Finset (Edge ι)}
  {I : Finset (Node ι)} {a d : Board} {s k : ℕ} {D : Defense s k}

def ruined (a d : Board) (f g : Sites ι) (b : Edge ι → P) (E : Finset (Edge ι)) :=
  E.filter fun e => ∃ x ∈ d.breaker \ a.breaker, Cage (shape f b g e) x

theorem ruined_bound (rd : Reach D d) (u : Grows s a d I.card)
    (l : Lifted a E f b g) (play : d.maker = a.maker ∪ g '' (I : Set (Node ι)))
    (inc : ∀ e ∈ E, ∀ i, Incident i e → i ∈ I) :
    (ruined a d f g b E).card ≤ 2*(I.card*s) := by
  choose! hit replies own using (show ∀ e ∈ ruined a d f g b E,
    ∃ x ∈ d.breaker \ a.breaker, Cage (shape f b g e) x from fun _ h => (mem_filter.mp h).2)
  let R := (rd.fin.subset (show d.breaker \ a.breaker ⊆ d.all from
    fun _ h => Or.inr h.1)).toFinset
  have re : (R : Set P) = d.breaker \ a.breaker := Set.Finite.coe_toFinset _
  have rc : R.card ≤ I.card*s := by
    have k := u.replies; rwa [← re,Set.ncard_coe_finset] at k
  apply le_trans _ (Nat.mul_le_mul_left 2 rc)
  apply charge (f := hit) (fun i hi => show hit i ∈ (R : Set P) by rw [re]; exact replies i hi)
  intro x hx
  have n (e) (he : e ∈ E) (i) (hi : Incident i e) : x ≠ g i := by
    have q : x ∈ d.breaker \ a.breaker := re ▸ (show x ∈ (R : Set P) from hx)
    intro z
    apply Set.disjoint_left.mp rd.valid.2.2 _ q.1
    rw [play]; exact Or.inr ⟨_,inc _ he _ hi,z.symm⟩
  apply card_two
  intro i hi j hj k hk ij ik jk
  obtain ⟨a1,a2⟩ := mem_filter.mp hi
  obtain ⟨b1,b2⟩ := mem_filter.mp hj
  obtain ⟨c1,c2⟩ := mem_filter.mp hk
  exact l.1.overlap i (mem_filter.mp a1).1 j (mem_filter.mp b1).1 k (mem_filter.mp c1).1
    ij ik jk x n (a2 ▸ own _ a1) (b2 ▸ own _ b1) (c2 ▸ own _ c1)

theorem survivor {J : Finset ι} {U : ι → C → Finset ι} {S : Finset (Edge ι)}
    (pos : 0 < J.card) (small : S.card ≤ 4*s*J.card)
    (large : ∀ i ∈ J, ∀ y, 4*s+1 ≤ (U i y).card) :
    ∃ i ∈ J, ∀ y, ∃ j ∈ U i y, (i,j) ∉ S := by
  by_contra! h
  let T := S.filter fun e => e.1 ∈ J
  have le : (4*s+1)*J.card ≤ T.card := by
    rw [← fibers Prod.fst (T := J) (S := T) (fun _ m => (mem_filter.mp m).2)]
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨y,v⟩ := h i hi
    apply (large i hi y).trans
    exact card_le_card_of_injOn (Prod.mk i) (fun j hj =>
      mem_filter.mpr ⟨mem_filter.mpr ⟨v j hj,hi⟩,rfl⟩)
      (fun _ _ _ _ e => congrArg Prod.snd e)
  have k := le.trans ((card_le_card (filter_subset ..)).trans small)
  rw [add_mul,one_mul] at k; omega

theorem clean {e : Edge ι} (l : Lifted a E f b g)
    (play : d.maker = a.maker ∪ g '' (I : Set (Node ι))) (he : e ∈ E)
    (ok : e ∉ ruined a d f g b E) :
    ∀ x ∈ d.all, Cage (shape f b g e) x → x ∈ shape f b g e := by
  intro x hx c
  rcases hx with m|r
  · rw [play] at m
    rcases m with m|⟨i,_,rfl⟩
    · exact l.1.old _ he _ (Or.inl m) c
    exact l.1.new _ he i c
  by_cases h : x ∈ a.breaker
  · exact l.1.old _ he _ (Or.inr h) c
  exact (ok (mem_filter.mpr ⟨he,_,⟨r,h⟩,c⟩)).elim

#print axioms ruined_bound
#print axioms survivor
end Polygon
