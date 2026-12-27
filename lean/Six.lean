import Extension
noncomputable section
namespace Polygon
open Set

def Six (l a z b r t : P) :=
  Five l a b r t ∧ 0 < turn l a z ∧ 0 < turn l z b ∧ 0 < turn l z r ∧
  0 < turn l z t ∧ 0 < turn a z b ∧ 0 < turn a z r ∧ 0 < turn a z t ∧
  0 < turn z b r ∧ 0 < turn z b t ∧ 0 < turn z r t

variable {l a z b r t : P}

theorem Six.rot (h : Six l a z b r t) : Six a z b r t l := by
  obtain ⟨⟨⟨lar,lat,lrt,art⟩,lab,lbr,lbt,abr,abt,brt⟩,
    laz,lzb,lzr,lzt,azb,azr,azt,zbr,zbt,zrt⟩ := h
  exact ⟨⟨⟨azt,by rwa [rotate],by rwa [rotate],by rwa [rotate]⟩,
    azr,art,by rwa [rotate],zrt,by rwa [rotate],by rwa [rotate]⟩,
    azb,abr,abt,by rwa [rotate],zbr,zbt,by rwa [rotate],brt,
    by rwa [rotate],by rwa [rotate]⟩

theorem Six.first (h : Six l a z b r t) :
    l ∉ convexHull ℝ ({l,a,z,b,r,t} \ {l} : Set P) := by
  obtain ⟨⟨⟨_,lat,_,art⟩,_,_,_,_,abt,_⟩,_,_,_,_,_,_,azt,_⟩ := h
  intro k
  have w := hull_cage k t a 0 (by
    rintro x ⟨hx,ne⟩
    rcases hx with e|e|e|e|e|e
    · exact (ne e).elim
    · rw [e]; unfold turn; linarith
    · rw [e,← rotate]; exact azt.le
    · rw [e,← rotate]; exact abt.le
    · rw [e,← rotate]; exact art.le
    · change x = t at e; rw [e]; simp [turn])
  rw [swap,rotate] at w
  linarith

theorem Six.vertices (h : Six l a z b r t) : Vertices {l,a,z,b,r,t} := by
  have rot (a b c d e f : P) : ({a,b,c,d,e,f} : Set P) = {b,c,d,e,f,a} := by
    ext; simp only [mem_insert_iff,mem_singleton_iff]; tauto
  intro x hx
  rcases hx with e|e|e|e|e|e
  · rw [e]; exact h.first
  · rw [e,rot]; exact h.rot.first
  · rw [e,rot,rot a]; exact h.rot.rot.first
  · rw [e,rot,rot a,rot z]; exact h.rot.rot.rot.first
  · rw [e,rot,rot a,rot z,rot b]; exact h.rot.rot.rot.rot.first
  · change x = t at e
    rw [e,rot,rot a,rot z,rot b,rot r]; exact h.rot.rot.rot.rot.rot.first

theorem Six.win {d : Board} (h : Six l a z b r t)
    (m : ({l,a,z,b,r,t} : Set P) ⊆ d.maker)
    (empty : ∀ x ∈ d.all, Cage {l,a,z,b,r,t} x → x ∈ ({l,a,z,b,r,t} : Set P)) :
    Hole 6 d := by
  classical
  refine ⟨by decide,{l,a,z,b,r,t},?_,?_,?_,?_⟩
  · obtain ⟨⟨⟨lar,lat,_,_⟩,lab,_,_,_,_,brt⟩,laz,_,_,_,_,_,_,zbr,zbt,_⟩ := h
    obtain ⟨la,az,lz⟩ := distinct laz
    obtain ⟨_,ab,lb⟩ := distinct lab
    obtain ⟨_,ar,lr⟩ := distinct lar
    obtain ⟨_,at',lt⟩ := distinct lat
    obtain ⟨zb,_,zr⟩ := distinct zbr
    obtain ⟨_,_,zt⟩ := distinct zbt
    obtain ⟨br,rt,bt⟩ := distinct brt
    rw [Finset.card_insert_of_notMem (by simp [la,lz,lb,lr,lt]),
      Finset.card_insert_of_notMem (by simp [az,ab,ar,at']),
      Finset.card_insert_of_notMem (by simp [zb,zr,zt]),
      Finset.card_insert_of_notMem (by simp [br,bt]),
      Finset.card_insert_of_notMem (by simpa using rt),Finset.card_singleton]
  · simpa using m
  · simpa using h.vertices
  · simp only [Finset.coe_insert,Finset.coe_singleton]
    exact Subset.antisymm (fun x hx => empty x hx.2 (hull_cage hx.1))
      (fun x hx => ⟨subset_convexHull ℝ _ hx,Or.inl (m hx)⟩)

#print axioms Six.win
end Polygon
