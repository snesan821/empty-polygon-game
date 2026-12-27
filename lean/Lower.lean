import Lift
import Mathlib.Data.Fintype.Sum
noncomputable section
namespace Polygon
open Set Filter Topology
variable {ι : Type} [Fintype ι] {f : Sites ι} {b : Edge ι → P} {E : Finset (Edge ι)}
  {a d : Board} {s : ℕ} {D : Defense s 5}

theorem extension_both {l p q r : P} (rd : Reach D d) (h : ConvexFour l p q r)
    (m : ({l,p,q,r} : Set P) ⊆ d.maker) :
    ∃ x ∈ d.all, x ∉ ({l,p,q,r} : Set P) ∧ Cage {l,p,q,r} x := by
  rcases h with h|h
  · exact extension rd h m
  · have e : ({l,p,q,r} : Set P) = {r,q,p,l} := by
      ext; simp only [mem_insert_iff,mem_singleton_iff]; tauto
    rw [e] at m ⊢
    exact extension rd h m

omit [Fintype ι] in
theorem attacked (rd : Reach D d) (sub : a.maker ⊆ d.maker)
    (fixed : ∀ e ∈ E, mid f e ∈ a.maker ∧ b e ∈ a.maker ∧ Between f e (b e))
    {g : Sites ι} (lifted : Lifted a E f b g)
    (played : d.maker = a.maker ∪ Set.range g) :
    ∀ e ∈ E, ∃ x ∈ d.breaker \ a.breaker, Cage (shape f b g e) x := by
  intro e he
  obtain ⟨m,y,_⟩ := fixed e he
  have new (u) : g u ∈ d.maker := by rw [played]; exact Or.inr ⟨_,rfl⟩
  have own : shape f b g e ⊆ d.maker :=
    insert_subset (new _) (insert_subset (sub m) (insert_subset (sub y)
      (singleton_subset_iff.mpr (new _))))
  obtain ⟨x,hx,out,c⟩ := extension_both rd (lifted.2 e he) own
  have old : x ∉ a.all := fun k => out (lifted.1.old _ he _ k c)
  rcases hx with m|k
  · rw [played] at m
    rcases m with m|⟨u,rfl⟩
    · exact (old (Or.inl m)).elim
    · exact (out (lifted.1.new _ he _ c)).elim
  exact ⟨x,⟨k,fun u => old (Or.inr u)⟩,c⟩

theorem secured_bound (ra : Reach D a) (reg : Regular f)
    (fixed : ∀ e ∈ E, Fixed a f e) : E.card ≤ 2*(Fintype.card (Node ι)*s) := by
  classical
  choose! b hb v using (show ∀ e ∈ E, ∃ y ∈ a.maker, Between f e y from
    fun e he => (fixed e he).2)
  have z (e) (he : e ∈ E) : mid f e ∈ a.maker ∧ b e ∈ a.maker ∧ Between f e (b e) :=
    ⟨(fixed e he).1,hb _ he,v _ he⟩
  obtain ⟨p,nb⟩ := lift reg ra z
  obtain ⟨d,g,rd,u,l,_,play⟩ := realize Finset.univ ra p _ nb
  rw [Finset.coe_univ,image_univ] at play
  rw [Finset.card_univ] at u
  choose! hit replies own using attacked rd u.maker z l play
  let R := (rd.fin.subset (show d.breaker \ a.breaker ⊆ d.all from
    fun _ h => Or.inr h.1)).toFinset
  have re : (R : Set P) = d.breaker \ a.breaker := Set.Finite.coe_toFinset _
  have rc : R.card ≤ Fintype.card (Node ι)*s := by
    have k := u.replies; rwa [← re,Set.ncard_coe_finset] at k
  apply le_trans _ (Nat.mul_le_mul_left 2 rc)
  apply charge (f := hit) (fun i hi => show hit i ∈ (R : Set P) by rw [re]; exact replies i hi)
  intro x hx
  have n (i) : x ≠ g i := by
    have q : x ∈ d.breaker \ a.breaker := re ▸ (show x ∈ (R : Set P) from hx)
    intro e
    apply Set.disjoint_left.mp rd.valid.2.2 _ q.1
    rw [play]; exact Or.inr ⟨_,e.symm⟩
  apply card_two
  intro i hi j hj k hk ij ik jk
  obtain ⟨a1,a2⟩ := Finset.mem_filter.mp hi
  obtain ⟨b1,b2⟩ := Finset.mem_filter.mp hj
  obtain ⟨c1,c2⟩ := Finset.mem_filter.mp hk
  exact l.1.overlap i a1 j b1 k c1 ij ik jk x (fun _ _ u _ => n u) (a2 ▸ own _ a1)
    (b2 ▸ own _ b1) (c2 ▸ own _ c1)

/-- No finite uniform reply allowance prevents an empty Maker pentagon. -/
theorem pentagon : Lower := by
  rintro s ⟨σ,h⟩
  let D : Defense s 5 := ⟨σ,h⟩
  obtain ⟨n,a,f,E,r,reg,large,v⟩ := many D (4*s)
  have u := secured_bound r reg v
  rw [show Fintype.card (Node (Fin n)) = n+n by simp [Node]] at u
  nlinarith

#print axioms pentagon
end Polygon
