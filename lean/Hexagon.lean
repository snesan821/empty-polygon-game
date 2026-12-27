import SecondSplit
noncomputable section
namespace Polygon
open Set

theorem Second.impossible {D : Defense 2 6} {a d e : Board} {p q b z : P}
    {V : Set P} {A : Chart} (g : Second D a d e p q b z V A) : False := by
  obtain ⟨i,hi,ib,ix,iy⟩ := g.left_reply (Or.inl rfl)
  obtain ⟨j,hj,jb,jx,jy⟩ := g.left_reply (Or.inr rfl)
  obtain ⟨k,hk,kb,kx,ky⟩ := g.right_reply (Or.inl rfl)
  obtain ⟨l,hl,lb,lx,ly⟩ := g.right_reply (Or.inr rfl)
  have ij : i ≠ j := by intro h; rw [h] at iy; linarith
  have kl : k ≠ l := by intro h; rw [h] at ky; linarith
  have ik : i ≠ k := fun h => (ix.trans kx).ne (congrArg A.x h)
  have il : i ≠ l := fun h => (ix.trans lx).ne (congrArg A.x h)
  have jk : j ≠ k := fun h => (jx.trans kx).ne (congrArg A.x h)
  have jl : j ≠ l := fun h => (jx.trans lx).ne (congrArg A.x h)
  have hb : b ∈ e.breaker \ a.breaker := ⟨g.move.breaker g.blue.1,g.blue.2⟩
  have sub : ({i,j,k,l,b} : Set P) ⊆ e.breaker \ a.breaker := insert_subset hi (insert_subset hj
    (insert_subset hk (insert_subset hl (singleton_subset_iff.mpr hb))))
  have fin := g.re.fin.subset (show e.breaker \ a.breaker ⊆ e.all from fun _ h => Or.inr h.1)
  have le := (ncard_le_ncard sub fin).trans (g.growth.trans g.move g.re.fin).replies
  rw [ncard_insert_of_notMem (by simp [ij,ik,il,ib]),
    ncard_insert_of_notMem (by simp [jk,jl,jb]),
    ncard_insert_of_notMem (by simp [kl,kb]),ncard_pair lb] at le
  contradiction

/-- Two replies per Maker turn cannot prevent an empty hexagon. -/
theorem two_fail : ¬ Wins 2 6 := by
  rintro ⟨σ,h⟩
  let D : Defense 2 6 := ⟨σ,h⟩
  obtain ⟨a,d,p,q,V,m,o⟩ := opening D
  obtain ⟨u,b,A,g⟩ := stage o
  obtain ⟨z,hz,leg,t⟩ := choose_tilt g
  obtain ⟨e,re,u',eq⟩ := g.rd.play leg
  exact Second.impossible (D := D) (a := a) (d := d) (e := e) (p := p) (q := u)
    (b := b) (z := z) (V := V) (A := A) ⟨g,t,hz,re,u',eq⟩

#print axioms two_fail
end Polygon
