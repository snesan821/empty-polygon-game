import Kits
noncomputable section
namespace Polygon
open Set Filter Topology

def Band (x r : ℝ) := {t : ℝ | |t-x| ≤ r}

def Prepared (o : ℝ) (c : P) (A B : Set P) (r : ℝ) :=
  ∃ U ∈ 𝓝 (0 : P), ∀ C, B ⊆ C → ∀ j ∈ C, Outward o c U j → Post o c A C r

/-- A single line in this interval may force us to replace only the
outward guard. The smaller radius and inward guard are fixed already. -/
structure Station (o : ℝ) (c : P) (A M B : Set P) (r : ℝ) : Prop where
  pos : 0 < r
  post : Post o c A B r
  spare : ∀ t ∈ Band (dir o c) r, Single o (M ∪ B) t →
    ∃ u, 0 < u ∧ u < r ∧ u < |t-dir o c| ∧ Prepared o c A B u ∧
      ∀ s ∈ Band (dir o c) u, ¬ Single o (M ∪ B) s

variable {o t r : ℝ} {A M B C D U : Set P} {c : P}

theorem Station.move (h : Station o c A M B r) {N : Set P} (sub : B ⊆ C)
    (quiet : ∀ t ∈ Band (dir o c) r, Single o (N ∪ C) t → Single o (M ∪ B) t) :
    Station o c A N C r := by
  refine ⟨h.pos,h.post.mono sub,?_⟩
  intro t ht s
  obtain ⟨u,p,e,f,⟨U,hu,k⟩,free⟩ := h.spare _ ht (quiet _ ht s)
  exact ⟨u,p,e,f,⟨U,hu,fun W w => k W (sub.trans w)⟩,
    fun a ha m => free a ha (quiet a (le_trans ha e.le) m)⟩

theorem Station.clean (hr : 0 < r) (h : Post o c A B r)
    (no : ∀ s ∈ Band (dir o c) r, ¬ Single o (M ∪ B) s) : Station o c A M B r :=
  ⟨hr,h,fun t ht s => (no t ht s).elim⟩

theorem exact_in {i : P} (hc : Y o c ≠ 0) (hi : Y o i ≠ 0)
    (ri : Inward o c U i) (e : dir o i = dir o c) :
    ∃ p ∈ U, 0 < p.2 ∧ p.1 = 0 ∧ guard o c (-Y o c) p = i := by
  obtain ⟨p,hp,pos,eq⟩ := ri
  refine ⟨_,hp,pos,?_,eq⟩
  apply (mul_eq_zero.mp ?_).resolve_left pos.ne'
  rw [← guard_X hc,eq,X_dir hi,e,sub_self,zero_mul]

theorem exact_pair (T : Table o M B) (H : Anchors o c A) (cm : c ∈ M)
    (room : Room o (M ∪ B) (dir o c)) (hr : 0 < r) :
    ∃ C, More o M B C 2 ∧ ¬ Room o (M ∪ C) (dir o c) ∧ Post o c A C r ∧
      ∃ t ∈ Band (dir o c) r, ∃ u, 0 < u ∧ u < r ∧ u < |t-dir o c| ∧ Prepared o c A C u ∧
        ∀ s, Single o (M ∪ C) s → s = t ∨ Single o (M ∪ B) s := by
  obtain ⟨U,hu,V,hv,h⟩ := inward_all H
  obtain ⟨W,hw,k⟩ := regions H hr hv
  have near : ∀ᶠ t in 𝓝 (dir o c), |t-dir o c| < r :=
    by apply IsOpen.eventually_mem (isOpen_lt (show Continuous (fun t : ℝ => |t-dir o c|) by fun_prop) (continuous_const (y := r))); simpa using hr
  obtain ⟨t,free,ne,_,lt,go⟩ := fresh_side T one_ne_zero
    (near.and (T.guard_ready H.center H.center hw))
  obtain ⟨j,mj,_,sj,dj,rj⟩ := go free.room
  have rt : Room o (M ∪ insert j B) (dir o c) := by
    rw [union_insert]
    have off : j ∉ L o (dir o c) :=
      fun l => ne (dj.symm.trans ((on_iff (left_ne_zero_of_mul sj.ne')).mp l))
    rintro a ⟨rfl|ha,la⟩ b ⟨rfl|hb,lb⟩ <;> first | exact (off la).elim | exact (off lb).elim | exact room ⟨ha,la⟩ ⟨hb,lb⟩
  let u := |t-dir o c| / 2
  have p : 0 < u := half_pos (abs_pos.mpr (sub_ne_zero.mpr ne))
  have sm : u < |t-dir o c| := half_lt_self (abs_pos.mpr (sub_ne_zero.mpr ne))
  obtain ⟨G,hg,g⟩ := regions H p hv
  have hi := (mj.toTable.guard_ready H.center (neg_ne_zero.mpr H.center)
    (inter_mem hu (inter_mem hw hg))).self_of_nhds
  obtain ⟨i,mi,ni,si,di,ri⟩ := hi rt
  have yi := left_ne_zero_of_mul si.ne'
  obtain ⟨z,hz,hp,zero,eq⟩ := exact_in H.center yi ri di
  let C := insert i (insert j B)
  have ni' : Near o c A C V := by
    intro d hd a ha opp
    exact ⟨_,show guard o c (-Y o c) z ∈ C by rw [eq]; exact Or.inl rfl,
      h z hz.1 d hd a ha hp (by simp [zero]) opp⟩
  have post := k C ni' i (Or.inl rfl) ⟨z,hz.2.1,hp,eq⟩ j (Or.inr (Or.inl rfl)) rj
  have plan : Prepared o c A C u := by
    refine ⟨G,hg,fun D sub a ha ra => ?_⟩
    exact ⟨g D (ni'.mono sub) i (sub (Or.inl rfl)) ⟨z,hz.2.2,hp,eq⟩ a ha ra,
      V,hv,ni'.mono sub⟩
  -- The centre must itself have been played.
  have full : ¬ Room o (M ∪ C) (dir o c) := by
    intro only
    have used := room_free (S := M ∪ insert j B) (a := i) (o := o) (t := dir o c)
      (by rwa [← union_insert]) ((on_iff yi).mpr di) ni
    exact used c (Or.inl cm) ((on_iff H.center).mpr rfl)
  refine ⟨C,mj.trans mi,full,⟨post,V,hv,ni'⟩,t,lt.le,u,p,sm.trans lt,sm,plan,?_⟩
  intro s hs
  have a := quiet_full (M := M) (B := insert j B) yi (by rw [di]; exact full) s hs
  exact or_iff_not_imp_left.mpr fun diff =>
    single_old (left_ne_zero_of_mul sj.ne') a (by rwa [dj])

theorem install_empty (T : Table o M B) (H : Anchors o c A) (cm : c ∈ M)
    (room : Room o (M ∪ B) (dir o c)) (hr : 0 < r)
    (avoid : ∀ s ∈ Band (dir o c) r, s ≠ dir o c → Free o (M ∪ B) s) :
    ∃ C, More o M B C 2 ∧ ¬ Room o (M ∪ C) (dir o c) ∧ Station o c A M C r ∧
      ∀ s, Single o (M ∪ C) s → s ∈ Band (dir o c) r ∨ Single o (M ∪ B) s := by
  obtain ⟨C,m,f,p,t,ht,u,pu,ur,ut,prep,rest⟩ := exact_pair T H cm room hr
  have uniq (s : ℝ) (hs : s ∈ Band (dir o c) r) (k : Single o (M ∪ C) s) : s = t :=
    (rest _ k).resolve_right fun old => old.2 (avoid _ hs (fun e => f (e ▸ k.1)))
  refine ⟨C,m,f,⟨hr,p,?_⟩,fun s k => (rest _ k).imp (fun e : s = t => e.symm ▸ ht) (fun h => h)⟩
  intro s hs k
  rw [uniq s hs k]
  refine ⟨u,pu,ur,ut,prep,?_⟩
  intro a ha h
  have e := uniq a (le_trans ha ur.le) h
  exact ut.not_ge (e ▸ ha)

#print axioms install_empty
end Polygon
