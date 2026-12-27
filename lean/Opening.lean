import Panorama
noncomputable section
namespace Polygon
open Set Filter Topology

variable {s : ℕ} {D : Defense s 6} {a d : Board} {p q : P} {V : Set P} {m : ℝ}

structure Opening (D : Defense s 6) (a d : Board) (p q : P) (V : Set P) (m : ℝ) : Prop where
  fan : Panorama D a p V m
  ov : IsOpen V
  pv : p ∈ V
  qv : q ∈ V
  pos : 0 < q.1-p.1
  base : q.2-p.2 = m*(q.1-p.1)
  near : ∀ A : Chart, A.m = m → (A.o = p ∨ A.o = q) →
    ∀ t, 0 < t → t ≤ (q.1-p.1)/4 → A.point t t ∈ V
  red : p ∈ a.maker
  rd : Reach D d
  growth : Grows s a d 1
  red' : d.maker = insert q a.maker

theorem opening (D : Defense s 6) : ∃ a d p q V m, Opening D a d p q V m := by
  obtain ⟨a,p,r,hp,V,hv,ov,fan⟩ := panorama D
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp hv
  let u : P := (p.1+ε/8,p.2)
  let f (q : P) := (q.2-p.2)/(q.1-p.1)
  have du : 0 < u.1-p.1 := by unfold u; dsimp; linarith
  have small : u.1-p.1 < ε/4 := by unfold u; dsimp; linarith
  have ct : ContinuousAt f u :=
    (continuous_snd.sub continuous_const).continuousAt.div
      (continuous_fst.sub continuous_const).continuousAt du.ne'
  have c := ct.tendsto
  rw [show f u = 0 by simp [f,u]] at c
  have close : ∀ᶠ m in 𝓝 (0:ℝ), m ∈ Ioo (-1:ℝ) 1 :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have near : ∀ᶠ q : P in 𝓝 u, 0 < q.1-p.1 ∧ q.1-p.1 < ε/4 ∧ -1 < f q ∧ f q < 1 ∧ Panorama D a p V (f q) := by
    refine Eventually.and (strict (by fun_prop) du)
      (Eventually.and (lt_near (by fun_prop) continuous_const small) ?_)
    filter_upwards [c.eventually close,c.eventually fan] with q ⟨i,j⟩ h
    exact ⟨i,j,h⟩
  obtain ⟨q,leg,l,h,lo,hi,ok⟩ := pick_generic (generic_legal r.fin r.gp) near
  obtain ⟨d,rd,g,e⟩ := r.play leg
  have eq : q.2-p.2 = f q*(q.1-p.1) := (div_mul_cancel₀ _ l.ne').symm
  have v : dist q p < ε/4 := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,eq,max_lt_iff,abs_lt,abs_lt]
    have a := mul_lt_mul_of_pos_right lo l
    have b := mul_lt_mul_of_pos_right hi l
    constructor <;> constructor <;> linarith
  refine ⟨a,d,p,q,V,f q,ok,ov,mem_of_mem_nhds hv,sub (Metric.mem_ball.mpr (by linarith)),
    l,eq,?_,hp,rd,g,e⟩
  intro A am o t ht b
  have off : dist A.o p < ε/4 := by rcases o with z|z <;> rw [z] <;> (try simp) <;> linarith
  have w : dist (A.point t t) A.o < ε/2 := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,Chart.point,am,max_lt_iff,abs_lt,abs_lt]
    dsimp
    have a := mul_lt_mul_of_pos_right lo ht
    have c := mul_lt_mul_of_pos_right hi ht
    rcases A.hor with z|z <;> rcases A.ver with i|i <;> rw [z,i] <;>
      constructor <;> constructor <;> linarith
  apply sub
  apply Metric.mem_ball.mpr
  exact (dist_triangle _ A.o _).trans_lt (by linarith)

#print axioms opening
end Polygon
