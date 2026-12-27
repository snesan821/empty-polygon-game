import Placement
noncomputable section
namespace Polygon
open Set Filter Topology

variable {o t : ℝ} {M B : Set P} {c : P} {A U : Set P}

theorem pick_side {x k : ℝ} (ne : k ≠ 0) {F : ℝ → Prop}
    (h : ∀ᶠ t in 𝓝 x, t ≠ x → F t) : ∃ t, 0 < (t-x)*k ∧ F t := by
  obtain ⟨e,he,hf,_⟩ := choose_offset ∅ finite_empty (m := x) ne (D := fun e => F (x+e*k))
    (by
      have u := (show Continuous (fun e : ℝ => x+e*k) by fun_prop).tendsto 0
      rw [zero_mul,add_zero] at u
      exact (u.eventually h).mono fun e g he => g (by simp [he.ne',ne]))
  exact ⟨_,by rw [add_sub_cancel_left,mul_assoc]; exact mul_pos he (mul_self_pos.mpr ne),hf⟩

theorem fresh_side (T : Table o M B) {x k : ℝ} (ne : k ≠ 0) {F : ℝ → Prop}
    (h : ∀ᶠ t in 𝓝 x, F t) :
    ∃ t, Free o (M ∪ B) t ∧ t ≠ x ∧ 0 < (t-x)*k ∧ F t := by
  obtain ⟨t,p,q⟩ := pick_side ne (F := fun t => Free o (M ∪ B) t ∧ t ≠ x ∧ F t)
    ((h.and (free_around T.fin T.pole x)).mono fun _ u e => ⟨u.2 e,e,u.1⟩)
  exact ⟨t,q.1,q.2.1,p,q.2.2⟩

theorem Table.guard_ready (T : Table o M B) {q : ℝ} (hc : Y o c ≠ 0) (hq : q ≠ 0)
    (hu : U ∈ 𝓝 (0 : P)) :
    ∀ᶠ t in 𝓝 (dir o c), Room o (M ∪ B) t →
      ∃ g, More o M B (insert g B) 1 ∧ g ∉ M ∪ B ∧ 0 < Y o g*Y o c ∧
        dir o g = t ∧ Region o c q U g := by
  filter_upwards [region_lines hc hq hu] with t h room
  obtain ⟨g,leg,s,e,reg⟩ := h _ T.fin T.gp room
  exact ⟨g,T.add leg (by rintro rfl; simp [Y] at s),leg.1,s,e,reg⟩

theorem Table.near_guard (T : Table o M B) (H : Anchors o c A)
    (ct : ClearRay o c A t) (room : Room o (M ∪ B) t) :
    ∃ w, More o M B (insert w B) 1 ∧ w ∉ M ∪ B ∧ Y o w ≠ 0 ∧
      dir o w = t ∧ Covers o c A t w := by
  obtain ⟨e,he,cov,out⟩ := choose_offset _ (finite_illegal T.fin T.gp room)
    (m := 0) H.center (w_all H ct)
  rw [zero_add] at out
  have l : Legal (M ∪ B) (ray o t (e*Y o c)) := not_not.mp out
  have nz := mul_ne_zero he.ne' H.center
  refine ⟨_,T.add l ?_,l.1,by rwa [Y_ray],dir_ray nz,cov⟩
  exact fun eq => nz (by rw [← Y_ray o t (e*Y o c),eq]; simp [Y])

def Keep (o : ℝ) (M B C : Set P) :=
  ∀ t, Single o (M ∪ B) t → Room o (M ∪ C) t

theorem room_insert {t : ℝ} {S : Set P} {a : P} (h : Room o S t) (e : a ∉ L o t) :
    Room o (insert a S) t := by
  rintro _ ⟨rfl|ha,la⟩ _ ⟨rfl|hb,lb⟩ <;> first | exact (e la).elim | exact (e lb).elim | exact h ⟨ha,la⟩ ⟨hb,lb⟩

-- The two new guards share a line, making it unavailable immediately.
theorem Table.pair (T : Table o M B) (hc : Y o c ≠ 0) (hu : U ∈ 𝓝 (0 : P))
    {k : ℝ} (hk : k ≠ 0) :
    ∃ C, More o M B C 2 ∧ Quiet o M B C ∧ Keep o M B C ∧
      (∃ i ∈ C, Inward o c U i ∧ 0 < (dir o i-dir o c)*k ∧ 0 < Y o i*Y o c) ∧
      ∃ j ∈ C, Outward o c U j := by
  obtain ⟨t,free,_,side,inn,out⟩ := fresh_side T hk
    ((T.guard_ready hc (neg_ne_zero.mpr hc) hu).and (region_lines hc hc hu))
  obtain ⟨i,mi,_,si,di,ri⟩ := inn free.room
  have room := free.insert i
  rw [← union_insert] at room
  obtain ⟨j,leg,sj,dj,rj⟩ := out _ mi.fin mi.gp room
  have mj := mi.toTable.add leg (by rintro rfl; simp [Y] at sj)
  have ne : i ≠ j := by rintro rfl; exact leg.1 (Or.inr (Or.inl rfl))
  refine ⟨_,mi.trans mj,pair_quiet (left_ne_zero_of_mul si.ne') (left_ne_zero_of_mul sj.ne')
    di dj ne,?_,⟨i,Or.inr (Or.inl rfl),ri,by rwa [di],si⟩,j,Or.inl rfl,rj⟩

  intro s st
  have h : t ≠ s := fun e => st.2 (e ▸ free)
  rw [union_insert,union_insert]
  exact room_insert (room_insert st.1 (fun l => h (di.symm.trans
    ((on_iff (left_ne_zero_of_mul si.ne')).mp l)))) (fun l => h (dj.symm.trans
    ((on_iff (left_ne_zero_of_mul sj.ne')).mp l)))

def Post (o : ℝ) (c : P) (A B : Set P) (r : ℝ) :=
  Shield o c A B r ∧ ∃ V ∈ 𝓝 ((0,o) : P), Near o c A B V

theorem Post.mono {r : ℝ} {C : Set P} (h : Post o c A B r) (s : B ⊆ C) :
    Post o c A C r := by
  obtain ⟨f,V,hv,v⟩ := h
  exact ⟨f.mono s,V,hv,v.mono s⟩

theorem renew (T : Table o M B) (H : Anchors o c A)
    (old : ∃ V ∈ 𝓝 ((0,o) : P), Near o c A B V) {r : ℝ} (hr : 0 < r) :
    ∃ C, More o M B C 2 ∧ Quiet o M B C ∧ Keep o M B C ∧ Post o c A C r := by
  obtain ⟨V,hv,v⟩ := old
  obtain ⟨U,hu,h⟩ := regions H hr hv
  obtain ⟨C,mc,q,keep,⟨i,hi,ri,_⟩,j,hj,rj⟩ := T.pair H.center hu one_ne_zero
  exact ⟨C,mc,q,keep,h C (v.mono mc.sub) i hi ri j hj rj,V,hv,v.mono mc.sub⟩

theorem tilt {a i : P} {p : P} (hc : Y o c ≠ 0)
    (eq : guard o c (-Y o c) p = i) (hp : 0 < p.2)
    (side : 0 < (dir o i-dir o c)*(dir o c-t)) (s : 0 < Y o i*Y o c)
    (ha : ¬ 0 < X o c a * ((t-dir o c)*Y o c)) :
    0 ≤ X o c a*p.1 := by
  have h : 0 < (t-dir o c)*-(dir o i-dir o c) := by
    convert side using 1; ring
  have g : 0 < -((t-dir o c)*Y o c)*(p.2*p.1) := by
    rw [← guard_X hc,eq,X_dir (left_ne_zero_of_mul s.ne')]
    convert mul_pos h s using 1; ring
  have w := mul_nonneg (neg_nonneg.mpr (not_lt.mp ha)) g.le
  have nn := mul_pos (mul_self_pos.mpr (left_ne_zero_of_mul g.ne')) hp
  apply nonneg_of_mul_nonneg_left _ nn
  convert w using 1; ring

theorem finish_tilted (T : Table o M B) (H : Anchors o c A) {r : ℝ} (hr : 0 < r)
    (nt : t ≠ dir o c) {w : P} (hw : w ∈ B) (cov : Covers o c A t w) :
    ∃ C, More o M B C 2 ∧ Quiet o M B C ∧ Post o c A C r := by
  obtain ⟨U,hu,V,hv,h⟩ := inward_all H
  let W := {d | ∀ a ∈ A, 0 < X o c a * ((t-dir o c)*Y o c) → Inside c a d w}
  have hw' : V ∩ W ∈ 𝓝 ((0,o) : P) := inter_mem hv (cov.near H.fin)
  obtain ⟨D,hd,z⟩ := regions H hr hw'
  obtain ⟨C,mc,q,_,⟨i,hi,⟨p,hp,pos,eq⟩,side,s⟩,j,hj,⟨u,hu',pu,ej⟩⟩ :=
    T.pair H.center (inter_mem hu hd) (sub_ne_zero.mpr (Ne.symm nt))
  have near : Near o c A C (V ∩ W) := by
    intro d hd a ha opp
    by_cases e : 0 < X o c a * ((t-dir o c)*Y o c)
    · exact ⟨w,mc.sub hw,hd.2 a ha e⟩
    exact ⟨_,eq.symm ▸ hi,h _ hp.1 _ hd.1 a ha pos (tilt H.center eq pos side s e) opp⟩
  exact ⟨C,mc,q,z _ near _ hi ⟨p,hp.2,pos,eq⟩ _ hj ⟨u,hu'.2,pu,ej⟩,_,hw',near⟩

#print axioms finish_tilted
end Polygon
