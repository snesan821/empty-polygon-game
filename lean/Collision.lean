import Station
noncomputable section
namespace Polygon
open Set Filter Topology

def Backed (o : ℝ) (d : P) (M B : Set P) :=
  ¬ Room o (insert d M ∪ B) (dir o d) ∧
    ∃ t, t ≠ dir o d ∧ ∃ w ∈ B, Covers o d M t w

def Ticket (o : ℝ) (d : P) (M B : Set P) :=
  Room o (insert d M ∪ B) (dir o d) ∨ Backed o d M B

variable {o r : ℝ} {A M B : Set P} {c d : P}

theorem clear_around (H : Anchors o d M) :
    ∀ᶠ t in 𝓝 (dir o d), t ≠ dir o d → ClearRay o d M t := by
  have h : ∀ᶠ t in 𝓝 (dir o d), ∀ a ∈ M, 0 < X o d a*(a.1-t*Y o a) := by
    refine H.fin.eventually_all.mpr fun a ha => ?_
    apply strict (by fun_prop)
    exact mul_self_pos.mpr (H.off a ha)
  exact h.mono fun _ e n => ⟨n,e⟩

-- In the collision case select the shared line on the short interval from
-- c toward d. No previous Maker direction occurs between those endpoints.
theorem clear_between (H : Anchors o d M)
    (gap : ∀ a ∈ M, a ≠ c → dir o a ∉ Band (dir o c) r)
    (hit : dir o d ∈ Band (dir o c) r)
    {t : ℝ} (side : 0 < (t-dir o c)*(dir o d-dir o c))
    (close : |t-dir o c| < |dir o d-dir o c|) : ClearRay o d M t := by
  refine ⟨fun e => (show |t-dir o c| ≠ |dir o d-dir o c| from close.ne) (by rw [e]),?_⟩
  intro a ha
  have y := H.live a ha
  rw [X_dir y,show a.1-t*Y o a = (dir o a-t)*Y o a by rw [sub_mul,coord y],
    mul_mul_mul_comm]
  apply mul_pos _ (mul_self_pos.mpr y)
  by_cases e : a = c
  · subst a; convert side using 1; ring
  have far := lt_of_not_ge (show ¬ |dir o a-dir o c| ≤ r from gap a ha e)
  have diff : |dir o d-dir o c| ≤ r := hit
  obtain ⟨d1,d2⟩ := abs_le.mp diff
  obtain ⟨t1,t2⟩ := abs_lt.mp (close.trans_le diff)
  rcases lt_abs.mp far with h|h
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

theorem collision (T : Table o (insert d M) B) (H : Anchors o d M)
    (hc : Y o c ≠ 0)
    (gap : ∀ a ∈ M, a ≠ c → dir o a ∉ Band (dir o c) r)
    (hit : dir o d ∈ Band (dir o c) r)
    (ne : dir o d ≠ dir o c) (st : Station o c A M B r)
    (s : Single o (M ∪ B) (dir o d)) (leg : Legal (M ∪ B) d) :
    ∃ C, More o (insert d M) B C 2 ∧ Quiet o (insert d M) B C ∧ Backed o d M C ∧
      ∃ u, u < r ∧ dir o d ∉ Band (dir o c) u ∧ Station o c A (insert d M) C u := by
  obtain ⟨u,p,ur,sm,⟨U,hu,z⟩,no⟩ := st.spare _ hit s
  have diff := sub_ne_zero.mpr ne
  have close : ∀ᶠ t in 𝓝 (dir o c), |t-dir o c| < |dir o d-dir o c| := by
    apply IsOpen.eventually_mem (isOpen_lt (show Continuous (fun t : ℝ => |t-dir o c|) by fun_prop)
      (continuous_const (y := |dir o d-dir o c|)))
    simpa using abs_pos.mpr diff
  obtain ⟨t,free,_,side,lt,go⟩ := fresh_side T diff (close.and (T.guard_ready hc hc hu))
  have ct := clear_between H gap hit side lt
  obtain ⟨j,mj,_,yj,dj,rj⟩ := go free.room
  have room := free.insert j
  rw [← union_insert] at room
  obtain ⟨w,mw,nw,yw,dw,cov⟩ := mj.toTable.near_guard H ct room
  let C := insert w (insert j B)
  have cost : More o (insert d M) B C 2 := mj.trans mw
  have quiet : Quiet o (insert d M) B C :=
    pair_quiet (left_ne_zero_of_mul yj.ne') yw dj dw
      (by rintro rfl; exact nw (Or.inr (Or.inl rfl)))
  have full : ¬ Room o (insert d M ∪ C) (dir o d) := by
    intro h
    have old := h.sub (union_subset_union (Subset.rfl) cost.sub)
    rw [insert_union] at old
    exact s.2 (room_free old ((on_iff H.center).mpr rfl) leg.1)
  refine ⟨C,cost,quiet,⟨full,t,ct.1,w,Or.inl rfl,cov⟩,u,ur,sm.not_ge,
    Station.clean p (z _ cost.sub j (Or.inr (Or.inl rfl)) rj) ?_⟩
  intro a ha k
  have sa := quiet _ k
  rw [insert_union,← union_insert] at sa
  have e : a ≠ dir o d := by rintro rfl; exact sm.not_ge ha
  exact no _ ha (single_old H.center sa e)

#print axioms collision
end Polygon
