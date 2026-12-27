import ExtendSix
import Directions
noncomputable section
namespace Polygon
open Set Filter Topology
variable {s : ℕ} {D : Defense s 6} {a d : Board} {p u v l b r x : P} {S : Set P}

structure Blocker (a : Board) (p : P) (S : Set P) (u v : P) (d : Board) (x : P) : Prop where
  on : x ∈ d.all
  old : x ∈ a.all → x = p
  apart : x ≠ u ∧ x ≠ v
  off : turn u v x ≠ 0
  inside : Cage (insert u (insert v S)) x

def CanSplit (D : Defense s 6) (a : Board) (p : P) (S : Set P) (u v : P) :=
  ∀ d, Reach D d → a.maker ⊆ d.maker → u ∈ d.maker → v ∈ d.maker → u ≠ v →
    ((∀ x ∈ S, 0 < turn u v x) ∨ (∀ x ∈ S, turn u v x < 0)) →
    ∃ x, Blocker a p S u v d x

theorem exclude_split (h : ¬ Cage {p,l,b,r} x) :
    ∀ᶠ w : P × P in 𝓝 (p,p), ¬ Cage {w.1,w.2,l,b,r} x := by
  unfold Cage at h
  push Not at h
  obtain ⟨i,j,t,k,m⟩ := h
  have e : ∀ᶠ u in 𝓝 p, turn i j x < turn i j u :=
    (isOpen_lt continuous_const (show Continuous (turn i j) by unfold turn; fun_prop)).eventually_mem
      (m.trans_le (k p (by simp)))
  filter_upwards [(continuous_fst.tendsto _).eventually e,(continuous_snd.tendsto _).eventually e]
    with w hw hv g
  apply (lt_min (lt_min hw hv) m).not_ge
  apply g i j
  rintro z (a|a|a)
  · rw [a]; exact (min_le_left ..).trans (min_le_left ..)
  · rw [a]; exact (min_le_left ..).trans (min_le_right ..)
  exact (min_le_right ..).trans (k _ (Or.inr a))

theorem Four.stable (h : Four p l b r) : ∀ᶠ z in 𝓝 p, Four z l b r := by
  obtain ⟨i,j,k,m⟩ := h
  unfold Four
  refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (Eventually.of_forall fun _ => m)))
  all_goals apply strict (by unfold turn; fun_prop); assumption

theorem combine_five (h : Four u l b r) (k : Four v l b r)
    (pos : ∀ x ∈ ({l,b,r} : Set P), 0 < turn u v x) : Five u v l b r :=
  ⟨⟨pos _ (by simp),pos _ (by simp),h.2.2.1,k.2.2.1⟩,pos _ (by simp),h.1,h.2.1,k.1,k.2.1,h.2.2.2⟩

theorem split_near (ra : Reach D a) (h : Branch a p l b r) :
    ∀ᶠ w : P × P in 𝓝 (p,p), CanSplit D a p {l,b,r} w.1 w.2 := by
  have far : ∀ᶠ w : P × P in 𝓝 (p,p), ∀ x ∈ a.all,
      x ∉ ({p,l,b,r} : Set P) → ¬ Cage {w.1,w.2,l,b,r} x := by
    refine ra.fin.eventually_all.mpr fun x hx => ?_
    by_cases z : x ∈ ({p,l,b,r} : Set P)
    · exact Eventually.of_forall fun _ n => (n z).elim
    exact (exclude_split (mt (h.2.2 _ hx) z)).mono fun _ u _ => u
  filter_upwards [far,(continuous_fst.tendsto _).eventually h.1.stable,
    (continuous_snd.tendsto _).eventually h.1.stable] with w f i j
  rintro d rd sub u v ne side
  have own : ({w.1,w.2,l,b,r} : Set P) ⊆ d.maker :=
    insert_subset u (insert_subset v (fun x hx => sub (h.2.1 (Or.inr hx))))
  have found : ∃ x ∈ d.all, x ∉ ({w.1,w.2,l,b,r} : Set P) ∧ Cage {w.1,w.2,l,b,r} x := by
    rcases side with pos|neg
    · exact extend_six rd (combine_five i j pos) own
    rw [insert_comm] at own ⊢
    exact extend_six rd (combine_five j i (fun x hx => by rw [swap]; exact neg_pos.mpr (neg x hx))) own
  obtain ⟨x,hx,out,c⟩ := found
  have xu : x ≠ w.1 := fun e => out (Or.inl e)
  have xv : x ≠ w.2 := fun e => out (Or.inr (Or.inl e))
  refine ⟨x,hx,?_,⟨xu,xv⟩,rd.gp _ (Or.inl u) _ (Or.inl v) _ hx ne xv.symm xu.symm,c⟩
  intro old
  by_contra n
  exact f _ old (fun k => k.elim n fun z => out (Or.inr (Or.inr z))) c

#print axioms split_near
end Polygon
