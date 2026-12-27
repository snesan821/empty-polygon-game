import Array
noncomputable section
namespace Polygon
open Filter Topology Finset
variable {ι : Type}

abbrev Node (ι : Type) := ι ⊕ ι
def site (f : Sites ι) (u : Node ι) := (2 : ℝ) • f u
def Lp (f : Sites ι) (e : Edge ι) := site f (left e)
def Rp (f : Sites ι) (e : Edge ι) := site f (right e)
def line (f : Sites ι) (e : Edge ι) (x : P) := turn (Lp f e) (Rp f e) x
def tri (f : Sites ι) (a b c : Edge ι) :=
  meet (Lp f a) (Rp f a) (Lp f b) (Rp f b) (Lp f c) (Rp f c)

def Incident (u : Node ι) (e : Edge ι) := u = left e ∨ u = right e

structure Regular [Fintype ι] (f : Sites ι) : Prop where
  grid : Grid univ (mid f)
  sep : ∀ a, (Lp f a).1 ≠ (Rp f a).1
  inj : Function.Injective (site f)
  gp : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → turn (site f a) (site f b) (site f c) ≠ 0
  tri_ne : ∀ a b c, Mixed a b → Mixed a c → Mixed b c → tri f a b c ≠ 0

def Good [Fintype ι] (f : Sites ι) := ∀ᶠ g in 𝓝 f, Regular g

theorem planar_site (i : Node ι) : Planar (fun f : Sites ι => site f i) :=
  (Planar.eval i).scale 2

theorem generic_sites [Fintype ι] : ∀ᶠ f : Sites ι in residual _,
    (∀ᶠ g in 𝓝 f, ∀ a, (Lp g a).1 ≠ (Rp g a).1) → Good f := by
  classical
  have pair : ∀ᶠ f : Sites ι in residual _, ∀ᶠ g in 𝓝 f, ∀ a b,
      site g a = site g b → a = b := by
    refine all_finite₂ fun a => all_finite₂ fun b => ?_
    filter_upwards [((planar_site a).1.sub (planar_site b).1).stable] with f h
    filter_upwards [h] with g u e
    by_contra ne
    have k := u (sub_eq_zero.mpr (congrArg Prod.fst e)) (fun x => if x = a then (1,0) else 0)
    norm_num [site,Ne.symm ne] at k
  have triple : ∀ᶠ f : Sites ι in residual _, ∀ᶠ g in 𝓝 f, ∀ a b c,
      a ≠ b → a ≠ c → b ≠ c → turn (site g a) (site g b) (site g c) ≠ 0 := by
    refine all_finite₂ fun a => all_finite₂ fun b => all_finite₂ fun c => ?_
    filter_upwards [((planar_site a).orient (planar_site b) (planar_site c)).stable] with f h
    filter_upwards [h] with g u ab ac bc e
    have k := u e (fun x => if x = b then (1,0) else if x = c then (0,1) else 0)
    norm_num [turn,site,ab,ac,Ne.symm bc] at k
  have lines : ∀ᶠ f : Sites ι in residual _, ∀ᶠ g in 𝓝 f, ∀ a b c,
      Mixed a b → Mixed a c → Mixed b c → tri g a b c ≠ 0 := by
    refine all_finite₂ fun a => all_finite₂ fun b => all_finite₂ fun c => ?_
    have poly : Poly (fun f : Sites ι => tri f a b c) :=
      (planar_site _).meet_poly (planar_site _) (planar_site _) (planar_site _)
        (planar_site _) (planar_site _)
    filter_upwards [poly.stable] with f h
    filter_upwards [h] with g u ab ac bc e
    let v : Sites ι := Sum.elim (fun i => if i = c.1 then (1,0) else 0)
      (fun j => if j = a.2 then (1,0) else if j = b.2 then (0,1) else (1,1))
    have k := u e v
    norm_num [tri,meet,wedge,turn,Lp,Rp,site,v,left,right,ac.1,bc.1,
      Ne.symm ab.2,Ne.symm ac.2,Ne.symm bc.2] at k
  filter_upwards [pair,triple,lines,generic_grid] with f p t l g
  intro e
  unfold Good
  filter_upwards [p,t,l,g,e] with u inj gp z w y
  exact ⟨w,y,fun _ _ => inj _ _,gp,z⟩

theorem good_exists (ι : Type) [Fintype ι] : ∃ f : Sites ι, Good f := by
  let u : Sites ι := Sum.elim (fun _ => (0,0)) (fun _ => (1,0))
  have h : ∀ᶠ f in 𝓝 u, ∀ a, (Lp f a).1 ≠ (Rp f a).1 := by
    refine eventually_all.mpr fun a => ?_
    exact (isClosed_eq (planar_site (left a)).1.1 (planar_site (right a)).1.1).isOpen_compl.eventually_mem
      (by norm_num [site,left,right,u])
  obtain ⟨f,e,v⟩ := pick_generic generic_sites h.eventually_nhds
  exact ⟨f,e v⟩

variable [Fintype ι] {f : Sites ι}
theorem Good.reg (h : Good f) : Regular f := h.self_of_nhds

theorem Good.keep (h : Good f) {u : P → Sites ι} (hu : Continuous u) (e : u 0 = f) :
    ∀ᶠ t in 𝓝 (0 : P), Good (u t) := by
  have k := hu.tendsto 0
  rw [e] at k
  exact k.eventually h.eventually_nhds

omit [Fintype ι] in
theorem Grid.subset {A B : Finset (Edge ι)} {g : Edge ι → P} (h : Grid A g) (s : B ⊆ A) :
    Grid B g :=
  ⟨fun _ a _ b => h.inj (s a) (s b),
   fun _ a _ b _ c => h.gp _ (s a) _ (s b) _ (s c),
   fun _ a _ b _ c _ d => h.unique _ (s a) _ (s b) _ (s c) _ (s d)⟩

#print axioms good_exists
end Polygon
