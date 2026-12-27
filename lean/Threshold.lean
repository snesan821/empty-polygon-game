import Upper
import Lower
namespace Polygon

/-- In the online bichromatic game a finite reply allowance exists exactly
for polygons with at least six vertices. -/
theorem threshold : Threshold := by
  intro k lo
  constructor
  · rintro ⟨s,h⟩
    by_contra! small
    exact pentagon s (h.larger lo (by omega))
  · exact fun hk => ⟨4,upper k hk⟩

theorem speed_iff (k : ℕ) (hk : 3 ≤ k) : (∃ s, Wins s k) ↔ 6 ≤ k :=
  threshold k hk

#print axioms speed_iff
end Polygon
