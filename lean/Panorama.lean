import Cones
noncomputable section
namespace Polygon
open Set Filter Topology
variable {s : ℕ}

theorem panorama (D : Defense s 6) :
    ∃ a p, Reach D a ∧ p ∈ a.maker ∧ ∃ V ∈ 𝓝 p, IsOpen V ∧ ∀ᶠ m in 𝓝 0, Panorama D a p V m := by
  obtain ⟨a,p,r,fan⟩ := directions D aim (fun _ => ray_open ..) idea
    (fun c => (pol_sign c.1).nz) aim_idea
  choose l b t hb i j k using fan
  let S (c) : Set P := {l c,b c,t c}
  have fin (c) : (S c).Finite := by simp [S]
  have slope (c) (x) (hx : x ∈ S c) : aim c p x := by
    rcases hx with h|h|h
    · exact h ▸ i c
    · exact h ▸ j c
    · change x = t c at h; exact h ▸ k c
  have rays : ∀ᶠ w : P × ℝ in 𝓝 (p,0), ∀ c, ∀ x ∈ S c, Slope (pitch c.2.2)
      (pol c.1*(x.1-w.1.1)) (pol c.2.1*(x.2-w.1.2-w.2*(x.1-w.1.1))) := by
    refine eventually_all.mpr fun c => (fin c).eventually_all.mpr fun x hx => ?_
    apply slope_near (by fun_prop) (by fun_prop)
    simpa [aim,rayQ] using slope c x hx
  have splits : ∀ᶠ w : P × P in 𝓝 (p,p), ∀ c, CanSplit D a p (S c) w.1 w.2 :=
    eventually_all.mpr fun c => split_near r (hb c)
  rw [Filter.Eventually,nhds_prod_eq] at rays splits
  obtain ⟨U,hu,M,hm,e⟩ := mem_prod_iff.mp rays
  obtain ⟨B,hb',C,hc,z⟩ := mem_prod_iff.mp splits
  obtain ⟨V,sub,ov,pv⟩ := mem_nhds_iff.mp (inter_mem hu (inter_mem hb' hc))
  refine ⟨a,p,r,(hb (true,true,true)).2.1 (Or.inl rfl),V,ov.mem_nhds pv,ov,?_⟩
  filter_upwards [hm] with m mh A am w hw u hU y hy h v f sh sv sf
  obtain ⟨c,eh,ev,ef⟩ := octant (sh.mul A.hor) (sv.mul A.ver) sf
  refine ⟨S c,fin _,z (a := (u,y)) ⟨(sub hU).2.1,(sub hy).2.2⟩ c,?_⟩
  intro x hx
  have a' : h*(A.x x-A.x w) = pol c.1*(x.1-w.1) := by
    rw [eh]; unfold Chart.x; ring
  have b' : v*(A.y x-A.y w) = pol c.2.1*(x.2-w.2-m*(x.1-w.1)) := by
    rw [ev]; unfold Chart.y; rw [am]; ring
  rw [a',b',← ef]
  exact e (a := (w,m)) ⟨(sub hw).1,mh⟩ c x hx

#print axioms panorama
end Polygon
