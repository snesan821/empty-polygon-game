import Spoiled
noncomputable section
namespace Polygon
open Filter Topology Set

def Branch (d : Board) (p a b c : P) :=
  Four p a b c ∧ ({p,a,b,c} : Set P) ⊆ d.maker ∧
  ∀ x ∈ d.all, Cage {p,a,b,c} x → x ∈ ({p,a,b,c} : Set P)

theorem Four.rot {p a b c : P} (h : Four p a b c) : Four a b c p :=
  ⟨h.2.2.2,by rw [rotate]; exact h.1,by rw [rotate]; exact h.2.1,by rw [rotate]; exact h.2.2.1⟩

structure OpenRay (Q : P → P → Prop) : Prop where
  nearby : ∀ l r, Q l r → ∀ᶠ z : P × P in 𝓝 (l,r), Q z.1 z.2
  along : ∀ l r u, Q l r → turn l r u = 0 →
    (r.1-l.1)*l.1 < (r.1-l.1)*u.1 → Q l u

variable {ι C : Type} {a d : Board} {f g : Sites ι} {b : Edge ι → P}
  {e : Edge ι} {E : Finset (Edge ι)} {I : Finset (Node ι)}

def Facing (Q : P → P → Prop) (f : Sites ι) (b : Edge ι → P) (g : Sites ι) (e : Edge ι) :=
  Q (g (left e)) (mid f e) ∧ Q (g (left e)) (b e) ∧ Q (g (left e)) (g (right e))

theorem face [Fintype ι] {Q : P → P → Prop} (ray : OpenRay Q) (reg : Regular f)
    (bt : Between f e (b e)) (h : Q (Lp f e) (Rp f e)) :
    ∀ᶠ g in 𝓝 (site f), Facing Q f b g e := by
  have u := reg.mid_lt e
  have m := ray.along _ _ _ h (line_mid ..) u.1
  have v := ray.along _ _ _ h bt.1 (u.1.trans bt.2.1)
  have l := continuous_apply (A := fun _ : Node ι => P) (left e)
  exact (((l.prodMk continuous_const).tendsto _).eventually (ray.nearby _ _ m)).and
    ((((l.prodMk continuous_const).tendsto _).eventually (ray.nearby _ _ v)).and
      (((l.prodMk (continuous_apply (right e))).tendsto _).eventually (ray.nearby _ _ h)))

theorem branch {Q : P → P → Prop} (l : Lifted a E f b g)
    (play : d.maker = a.maker ∪ g '' (I : Set (Node ι))) (he : e ∈ E)
    (ok : e ∉ ruined a d f g b E) (m : mid f e ∈ a.maker) (y : b e ∈ a.maker)
    (i : left e ∈ I) (j : right e ∈ I) (w : Facing Q f b g e) :
    ∃ u v z, Branch d (g (left e)) u v z ∧ Q (g (left e)) u ∧ Q (g (left e)) v ∧ Q (g (left e)) z := by
  have own : shape f b g e ⊆ d.maker := by
    rw [play]
    exact insert_subset (Or.inr ⟨_,i,rfl⟩) (insert_subset (Or.inl m)
      (insert_subset (Or.inl y) (singleton_subset_iff.mpr (Or.inr ⟨_,j,rfl⟩))))
  have clear := clean l play he ok
  rcases l.2 _ he with h|h
  · exact ⟨_,_,_,⟨h,own,clear⟩,w⟩
  have z : shape f b g e = {g (left e),g (right e),b e,mid f e} := by
    ext; simp only [shape,mem_insert_iff,mem_singleton_iff]; tauto
  rw [z] at own clear
  exact ⟨_,_,_,⟨h.rot.rot.rot,own,clear⟩,w.2.2,w.2.1,w.1⟩

#print axioms branch
end Polygon
