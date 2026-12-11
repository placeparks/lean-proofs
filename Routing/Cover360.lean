/- Adapted from Rahil Banthia, Level/Route/Cover.lean (2026, Apache-2.0).
   Modified for a near-cover using ordered 66-step arrays. -/
import Rows360
import Repair360

namespace Route360
set_option maxRecDepth 2048

/-- The complete difference set bound used in the growth step. -/
theorem covers {n : ℕ} (hs : Size n) : Covers n := by
  intro z y hz
  refine cover_from_rows hs z y (lead_word hz y) ?_
  have hp := correct hs hz y leading
  generalize extra = k at hp ⊢
  intro c hc
  exact carry_mod (n := n) (T := shifts n z y) k hp hc

#print axioms covers
end Route360
