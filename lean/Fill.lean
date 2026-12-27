import Upper
noncomputable section
namespace Polygon
open Set Filter Topology
variable {o : ℝ} {M B : Set P}

/-- Even if the full allowance must be played, there is always a direction
outside every closed interval for an extra point. -/
theorem Frame.filler (F : Frame o M B) :
    ∃ a, Legal (M ∪ B) a ∧ Nonempty (Frame o M (insert a B)) := by
  have fm : M.Finite := F.table.fin.subset subset_union_left
  obtain ⟨x,hx⟩ := (fm.image (fun c => dir o c+F.radius c)).bddAbove
  have out : Outside o M F.radius (x+1) := by
    intro c cm h
    have k := hx (mem_image_of_mem _ cm)
    change dir o c + F.radius c ≤ x at k
    change |x+1-dir o c| ≤ F.radius c at h
    linarith [(abs_le.mp h).2]
  obtain ⟨t,free,_,_,off⟩ := fresh_side F.table one_ne_zero (out.around fm)
  obtain ⟨y,py,_,ok⟩ := choose_offset _ (finite_illegal F.table.fin F.table.gp free.room)
    (m := 0) one_ne_zero (D := fun _ => True) (Eventually.of_forall fun _ _ => trivial)
  let a := ray o t y
  have leg : Legal (M ∪ B) a := by simpa [a] using ok
  have ya : Y o a ≠ 0 := by simpa [a] using py.ne'
  have da : dir o a = t := dir_ray py.ne'
  have mc := F.table.add leg (fun h => ya (by simp [h,Y]))
  refine ⟨a,leg,⟨⟨mc.toTable,F.bar.trans mc.sub,F.live,?_,F.born,F.age,F.past,F.unique,
    F.radius,⟨?_,F.layout.apart⟩⟩⟩⟩
  · exact fun c h k => F.filled c h (k.sub (union_subset_union Subset.rfl mc.sub))
  intro c cm
  refine (F.layout.atC c cm).move mc.sub (fun u hu s => single_old ya s ?_)
  rw [da]
  exact fun e => off _ cm (e ▸ hu)

theorem pad {r : Finset P} (br : Batch 4 (M ∪ B) r) (F : Frame o M (B ∪ ↑r)) (n : ℕ)
    (eq : r.card+n = 4) : ∃ R, Batch 4 (M ∪ B) R ∧ R.card = 4 ∧
      Nonempty (Frame o M (B ∪ ↑R)) := by
  classical
  induction n generalizing r with
  | zero => exact ⟨r,br,eq,⟨F⟩⟩
  | succ n ih =>
    obtain ⟨a,l,⟨f⟩⟩ := F.filler
    rw [← union_assoc] at l
    have nr : a ∉ r := fun k => l.1 (Or.inr k)
    have e : (insert a r).card + n = 4 := by rw [Finset.card_insert_of_notMem nr]; omega
    have co : (↑(insert a r) : Set P) = insert a ↑r := Finset.coe_insert ..
    have f' : Frame o M (B ∪ ↑(insert a r)) := by rw [co,union_insert]; exact f
    refine ih ⟨by omega,?_,?_⟩ f' e
    · rw [co]
      apply Set.disjoint_left.mpr
      rintro x hx (rfl|h)
      · exact l.1 (Or.inl hx)
      exact Set.disjoint_left.mp br.2.1 hx h
    rw [co,union_insert]; exact l.2

#print axioms pad
end Polygon
