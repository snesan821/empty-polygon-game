import Play
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Baire.CompleteMetrizable

noncomputable section
namespace Polygon
open Filter Topology Set
variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]


def Poly (f : E → ℝ) : Prop :=
  Continuous f ∧ ∀ x y : E, ∃ p : Polynomial ℝ, ∀ t : ℝ,
    Polynomial.eval t p = f (x+t • (y-x))

namespace Poly
open Polynomial
theorem const (c : ℝ) : Poly (fun _ : E => c) :=
  ⟨continuous_const,fun _ _ => ⟨C c,fun _ => eval_C⟩⟩
theorem add {f g : E → ℝ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1,fun x y => ?_⟩
  obtain ⟨p,hp⟩ := hf.2 x y
  obtain ⟨q,hq⟩ := hg.2 x y
  exact ⟨p+q,fun t => by rw [eval_add,hp,hq]⟩
theorem sub {f g : E → ℝ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x - g x) := by
  refine ⟨hf.1.sub hg.1,fun x y => ?_⟩
  obtain ⟨p,hp⟩ := hf.2 x y
  obtain ⟨q,hq⟩ := hg.2 x y
  exact ⟨p-q,fun t => by rw [eval_sub,hp,hq]⟩
theorem mul {f g : E → ℝ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1,fun x y => ?_⟩
  obtain ⟨p,hp⟩ := hf.2 x y
  obtain ⟨q,hq⟩ := hg.2 x y
  exact ⟨p*q,fun t => by rw [eval_mul,hp,hq]⟩

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

theorem generic {f : E → ℝ} (h : Poly f) :
    ∀ᶠ x in residual E, f x = 0 → ∀ y, f y = 0 := by
  by_cases g : ∀ y, f y = 0
  · exact Eventually.of_forall fun _ _ => g
  obtain ⟨y,hy⟩ := not_forall.mp g
  suffices {x | f x = 0}ᶜ ∈ residual E from
    Eventually.mono this fun _ e hz => (e hz).elim
  apply residual_of_dense_open (isClosed_eq h.1 continuous_const).isOpen_compl
  rw [dense_iff_inter_open]
  rintro U hu ⟨x,hx⟩
  obtain ⟨p,hp⟩ := h.2 x y
  have np : p ≠ 0 := by
    intro e
    have h1 := hp 1
    simp [e] at h1
    exact hy h1.symm
  have close : ∀ᶠ t : ℝ in 𝓝 0, x+t • (y-x) ∈ U :=
    (show Continuous (fun t : ℝ => x+t • (y-x)) by fun_prop).continuousAt
      (x := 0) (hu.mem_nhds (by simpa))
  obtain ⟨t,_,u,out⟩ := choose_offset _ (finite_setOfPred_isRoot np) (m := 0) one_ne_zero
    (D := fun t => x+t • (y-x) ∈ U) (close.mono fun _ e _ => e)
  rw [zero_add,mul_one] at out
  exact ⟨_,u,fun e => out ((hp t).trans e)⟩

theorem avoid {f : E → ℝ} (h : Poly f) (y : E) (hy : f y ≠ 0) :
    ∀ᶠ x in residual E, f x ≠ 0 := h.generic.mono fun _ eq hz => hy (eq hz y)
end Poly

def Planar (f : E → P) : Prop :=
  Poly (fun x => (f x).1) ∧ Poly (fun x => (f x).2)

namespace Planar
theorem const (p : P) : Planar (fun _ : E => p) := ⟨Poly.const _,Poly.const _⟩
theorem id : Planar (fun x : P => x) := by
  constructor
  · refine ⟨continuous_fst,fun x y =>
      ⟨Polynomial.C x.1 + Polynomial.X * Polynomial.C (y.1-x.1),fun t => ?_⟩⟩
    simp
  · refine ⟨continuous_snd,fun x y =>
      ⟨Polynomial.C x.2 + Polynomial.X * Polynomial.C (y.2-x.2),fun t => ?_⟩⟩
    simp
theorem eval {ι : Type} (i : ι) : Planar (fun f : ι → P => f i) := by
  constructor
  · exact ⟨by fun_prop,fun x y => ⟨Polynomial.C (x i).1 +
      Polynomial.X * Polynomial.C ((y i).1-(x i).1),fun t => by simp⟩⟩
  · exact ⟨by fun_prop,fun x y => ⟨Polynomial.C (x i).2 +
      Polynomial.X * Polynomial.C ((y i).2-(x i).2),fun t => by simp⟩⟩
variable {f g j : E → P}
theorem add (hf : Planar f) (hg : Planar g) : Planar (fun t => f t + g t) :=
  ⟨hf.1.add hg.1,hf.2.add hg.2⟩
theorem sub (hf : Planar f) (hg : Planar g) : Planar (fun t => f t - g t) :=
  ⟨hf.1.sub hg.1,hf.2.sub hg.2⟩
theorem scale (hf : Planar f) (r : ℝ) : Planar (fun t => r • f t) :=
  ⟨(Poly.const r).mul hf.1,(Poly.const r).mul hf.2⟩
theorem orient (hf : Planar f) (hg : Planar g) (hj : Planar j) :
    Poly (fun t => turn (f t) (g t) (j t)) :=
  (((hg.1.sub hf.1).mul (hj.2.sub hf.2))).sub ((hg.2.sub hf.2).mul (hj.1.sub hf.1))
theorem cont (hf : Planar f) : Continuous f := hf.1.1.prodMk hf.2.1
end Planar

theorem pick_generic {X : Type} [TopologicalSpace X] [BaireSpace X] {x : X}
    {F G : X → Prop} (hf : ∀ᶠ t in residual X, F t) (hg : ∀ᶠ t in 𝓝 x, G t) :
    ∃ t, F t ∧ G t := (dense_of_mem_residual hf).inter_nhds_nonempty hg

theorem generic_off (a b : P) (ne : a ≠ b) : ∀ᶠ x in residual P, turn a b x ≠ 0 := by
  filter_upwards [((Planar.const a).orient (Planar.const b) Planar.id).generic] with x h e
  have u := h e (a.1+1,a.2)
  have v := h e (a.1,a.2+1)
  unfold turn at u v; dsimp at u v
  exact ne (Prod.ext (by linarith) (by linarith))

theorem generic_ne (a : P) : ∀ᶠ x in residual P, x ≠ a := by
  filter_upwards [((Planar.id.1).sub (Poly.const a.1)).avoid (a.1+1,0)
    (by dsimp; linarith)] with x h eq
  exact h (sub_eq_zero.mpr (congrArg Prod.fst eq))

theorem generic_legal {S : Set P} (fin : S.Finite) (gp : GP S) :
    ∀ᶠ x in residual P, Legal S x := by
  have u := fin.eventually_all.mpr (fun a _ => generic_ne a)
  have v : ∀ᶠ x in residual P, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → turn a b x ≠ 0 := by
    refine fin.eventually_all.mpr fun a _ => fin.eventually_all.mpr fun b _ => ?_
    by_cases ne : a ≠ b
    · exact (generic_off a b ne).mono fun _ e _ => e
    · exact Eventually.of_forall fun _ e => (ne e).elim
  exact (u.and v).mono fun x h => legal_of gp (fun m => h.1 x m rfl) h.2

#print axioms generic_legal
end Polygon
