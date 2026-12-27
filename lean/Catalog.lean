import Complete
noncomputable section
namespace Polygon
open Finset Filter Topology
variable {C : Type} [Fintype C] [Nonempty C] {s k : ℕ}

theorem catalog (D : Defense s k) (Q : C → P → P → Prop) (pos : C → P)
    (nz : ∀ y, (pos y).1 ≠ 0)
    (cones : ∀ y, ∀ᶠ p : P × P in 𝓝 ((0 : P),pos y), Q y p.1 p.2) :
    ∃ (ι : Type) (_ : Fintype ι) (a : Board) (f : Sites ι)
      (J T : Finset ι) (V : ι → C → Finset ι), Reach D a ∧ Regular f ∧ T.card < J.card ∧
      (∀ i ∈ J, Complete a f V i (4*s+1)) ∧
      ∀ i ∈ J, ∀ y, ∀ j ∈ V i y, j ∈ T ∧ Q y (Lp f (i,j)) (Rp f (i,j)) := by
  classical
  let H := Fintype.card C
  let F := 4*s+1
  let L := maxWt s C*(width s F H+s*H)+1
  let K := (H*expenses s F H+2*s*H)*L*maxWt s C+1
  let M := L+K+1
  let γ := C × Fin M
  let δ := Fin L
  have : Nonempty δ := ⟨⟨0,Nat.succ_pos _⟩⟩
  let j : Fin M := ⟨0,Nat.succ_pos _⟩
  have cap : Fintype.card (C × δ) + K ≤ Fintype.card γ := by
    simp only [γ,δ,Fintype.card_prod,Fintype.card_fin,M]
    have h : 1 ≤ Fintype.card C := Fintype.card_pos
    nlinarith
  obtain ⟨n,a,f,R,d,hn,large,r,reg,dir,inj,lab,op⟩ :=
    prescribed D (fun y : C × δ => (y.1,j)) K cap (fun y => Q y.1)
      (fun y => pos y.1) (fun y => nz y.1) (fun y => cones y.1)
  let T : Finset (Row (Fin n) γ) := univ ×ˢ (univ ×ˢ {j})
  have inT (i) (hi : i ∈ R) (y) : d i y ∈ T := by
    exact mem_product.mpr ⟨mem_univ _,by rw [lab i hi y]; simp⟩
  have act : Active a f d (stars R) T := by
    intro z hz v hv
    obtain ⟨y,_,rfl⟩ := mem_image.mp hv
    have u := (mem_product.mp hz).1
    exact ⟨Or.inr (op _ u _), Or.inl (inT _ u _)⟩
  have lot : (T.card * expenses s F H + 2*s*T.card)*Fintype.card δ*maxWt s C < R.card := by
    apply lt_of_lt_of_le _ large
    rw [show T.card = n*H by simp [T,H],show Fintype.card δ = L from Fintype.card_fin _]
    unfold K
    rw [add_mul _ 1 n,one_mul]
    apply lt_of_eq_of_lt _ (Nat.lt_add_of_pos_right hn)
    ring
  obtain ⟨b,J,V,rb,sub,e,h,m⟩ := many_complete r reg inj act
    (show 0 < F from Nat.succ_pos _) (le_of_eq (Fintype.card_fin L).symm) lot
  refine ⟨_,_,b,f,J,T,V,rb,reg,e,h,?_⟩
  intro i hi y v hv
  obtain ⟨x,rfl⟩ := m i y v hv
  have u := dir (i,d i (y,x))
  change Q (d i (y,x)).2.1 _ _ at u
  rw [lab i (sub hi)] at u
  exact ⟨inT _ (sub hi) _,u⟩

#print axioms catalog
end Polygon
