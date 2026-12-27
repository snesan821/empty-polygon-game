import StarWeight
noncomputable section
namespace Polygon
open Finset
open scoped Classical

variable {ι C δ : Type} [Fintype ι] [Fintype C] [DecidableEq ι]
  {a b : Board} {s k : ℕ} {f : Sites ι} {D : Defense s k}
  {d : Catalog ι C δ} {S : Finset (Star ι C δ)} {T : Finset ι} {u : ι}

def Live (a : Board) (f : Sites ι) (e : Edge ι) := Fixed a f e ∨ Available a f e
def SafeR (a : Board) (f : Sites ι) (v : ι) := ∃ i, Fixed a f (i,v)
def SafeL (a : Board) (f : Sites ι) (i : ι) := ∃ v, Fixed a f (i,v)

def Active (a : Board) (f : Sites ι) (d : Catalog ι C δ) (S : Finset (Star ι C δ))
    (T : Finset ι) := ∀ z ∈ S, ∀ v ∈ options d z,
      Live a f (z.1,v) ∧ (v ∈ T ∨ SafeR a f v)

omit [Fintype ι] [DecidableEq ι] in
theorem SafeR.keep (h : SafeR a f u) (m : a.maker ⊆ b.maker) : SafeR b f u := by
  obtain ⟨i,p⟩ := h
  exact ⟨i,p.keep m⟩
omit [DecidableEq ι] in
theorem SafeR.out (h : SafeR a f u) (reg : Regular f) (gp : GP a.all) :
    site f (.inr u) ∉ a.all := by
  obtain ⟨i,m⟩ := h
  exact m.safe reg gp (Or.inr rfl)

omit [DecidableEq ι] in
theorem secure_live {e : Edge ι} (r : Reach D a) (reg : Regular f) (v : Live a f e) :
    ∃ b, Reach D b ∧ Grows s a b 1 ∧ Fixed b f e ∧
      ∀ j, Live a f j → (∀ x ∈ b.breaker \ a.breaker, line f j x ≠ 0) → Live b f j := by
  rcases v with g|v
  · exact ⟨a,r,⟨Set.Subset.rfl,Set.Subset.rfl,by simp,by simp⟩,g,fun _ h _ => h⟩
  obtain ⟨b,rb,m,w,l⟩ := secure_one r reg v
  refine ⟨b,rb,m,w,?_⟩
  intro j h q
  by_cases y : e = j
  · exact Or.inl (y ▸ w)
  exact h.imp (fun g => g.keep m.maker) (fun h => l j y h q)

theorem activate (r : Reach D a) (reg : Regular f) (h : Active a f d S T) (u : ι) :
    ∃ b, Reach D b ∧ Grows s a b 1 ∧
      (∀ z ∈ S, ∀ v ∈ options d z, v ∈ T.erase u ∨ SafeR b f v) ∧
      ∀ j, Live a f j → (∀ x ∈ b.breaker \ a.breaker, line f j x ≠ 0) → Live b f j := by
  by_cases existsU : ∃ z ∈ S, u ∈ options d z
  · obtain ⟨z,hz,hu⟩ := existsU
    obtain ⟨b,rb,m,p,q⟩ := secure_live r reg (h z hz u hu).1
    refine ⟨b,rb,m,?_,q⟩
    intro i hi v hv
    by_cases e : v = u
    · subst v; exact Or.inr ⟨_,p⟩
    exact (h i hi v hv).2.imp (fun v => mem_erase.mpr ⟨e,v⟩) (fun s => s.keep m.maker)
  refine ⟨a,r,⟨Set.Subset.rfl,Set.Subset.rfl,by simp,by simp⟩,?_,fun _ g _ => g⟩
  intro z hz v hv
  exact (h z hz v hv).2.imp (fun k => mem_erase.mpr
    ⟨fun e => existsU ⟨z,hz,e ▸ hv⟩,k⟩) id

variable [Fintype δ] [DecidableEq C] {R : Finset ι}

def chargeR (s : ℕ) (d : Catalog ι C δ) (R : Finset ι) (u : ι) :=
  Fintype.card δ*(2*Fintype.card (C → δ)*maxWt s C) +
    (through d (stars R) u).card * maxWt s C

theorem attack_cost (reg : Regular f) (inj : ∀ i ∈ R, Function.Injective (d i))
    (sub : S ⊆ stars R) (hu : u ∈ T)
    (maxi : ∀ v ∈ T, mass s d T (through d S v) ≤ mass s d T (through d S u))
    (rb : Reach D b) (protectedR : ∀ z ∈ S, ∀ v ∈ options d z, v ∈ T.erase u ∨ SafeR b f v)
    {x : P} (hx : x ∈ b.all) :
    Fintype.card δ * mass s d (T.erase u) (S.filter (touches f d x)) ≤
      Fintype.card δ * mass s d T (through d S u) + chargeR s d R u := by
  by_cases hit : ∃ j, x = site f (.inr j)
  · obtain ⟨j,rfl⟩ := hit
    have eq : S.filter (touches f d (site f (.inr j))) = through d S j := by
      ext z
      simp only [through,mem_filter,touches,reg.on_site,Incident,left,right,reduceCtorEq,
        Sum.inr.injEq,false_or,exists_eq_right']
    rw [eq]
    by_cases e : (through d S j).Nonempty
    · obtain ⟨z,hz⟩ := e
      obtain ⟨m,n⟩ := mem_filter.mp hz
      have y := mem_erase.mp ((protectedR z m j n).resolve_right (fun sf => sf.out reg rb.gp hx))
      unfold chargeR
      exact (mass_site inj sub hu y.1.symm (maxi j y.2)).trans (by omega)
    · rw [not_nonempty_iff_eq_empty.mp e]; simp [mass]
  have no := not_exists.mp hit
  have b := Nat.mul_le_mul_left (Fintype.card δ) (mass_off reg x no s (T.erase u) S d)
  unfold chargeR
  exact b.trans (by omega)

variable [DecidableEq δ]

theorem protect_one (r : Reach D a) (reg : Regular f) (inj : ∀ i ∈ R, Function.Injective (d i))
    (sub : S ⊆ stars R) (h : Active a f d S T) (hu : u ∈ T)
    (maxi : ∀ v ∈ T, mass s d T (through d S v) ≤ mass s d T (through d S u)) :
    ∃ b U, Reach D b ∧ U ⊆ S ∧ Active b f d U (T.erase u) ∧
      Fintype.card δ * mass s d T S ≤ Fintype.card δ * mass s d (T.erase u) U +
        s * chargeR s d R u := by
  obtain ⟨b,rb,m,p,q⟩ := activate r reg h u
  let X := (rb.fin.subset (show b.breaker \ a.breaker ⊆ b.all from fun _ h => Or.inr h.1)).toFinset
  have eq : ↑X = b.breaker \ a.breaker := Set.Finite.coe_toFinset _
  have small := m.replies
  rw [← eq,Set.ncard_coe_finset,one_mul] at small
  let U := S.filter fun z => ∀ x ∈ X, ¬ touches f d x z
  have su : U ⊆ S := filter_subset ..
  refine ⟨b,U,rb,su,?_,?_⟩
  · intro z hz v hv
    obtain ⟨i,j⟩ := mem_filter.mp hz
    exact ⟨q _ (h _ i _ hv).1 (fun x hx l =>
      j x (show x ∈ (X : Set P) by rwa [eq]) ⟨v,hv,l⟩),p _ i _ hv⟩
  let J := S \ U
  have cover (z) (hz : z ∈ J) : ∃ x ∈ X, touches f d x z := by
    obtain ⟨i,j⟩ := mem_sdiff.mp hz
    by_contra! no
    exact j (mem_filter.mpr ⟨i,no⟩)
  let L := Fintype.card δ * mass s d T (through d S u)
  have cost : Fintype.card δ * mass s d (T.erase u) J ≤ s * (L + chargeR s d R u) := by
    apply (Nat.mul_le_mul_left _ (mass_cover J X (sw s d (T.erase u)) (touches f d) cover)).trans
    rw [mul_sum]
    apply le_trans _ (Nat.mul_le_mul_right _ small)
    apply sum_at_most
    intro x hx
    have v : x ∈ b.breaker \ a.breaker := eq ▸ (show x ∈ (X : Set P) from hx)
    refine le_trans ?_ (attack_cost reg inj sub hu maxi rb p (Or.inr v.1))
    exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset_filter _ sdiff_subset))
  have y : mass s d (T.erase u) J + mass s d (T.erase u) U =
      mass s d T S + s * mass s d T (through d S u) :=
    (sum_sdiff su).trans (mass_gain _ _ _ hu)
  unfold L at cost
  nlinarith only [cost,congrArg (fun n => Fintype.card δ*n) y]

#print axioms protect_one
end Polygon
