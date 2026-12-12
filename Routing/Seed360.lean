/- A routing theorem for the conductor in Banthia's Row B.
   Hannan Shoukat, with OpenAI Codex assistance. Apache-2.0. -/
import Cover360
import Iterate360
import Bridge360

namespace Route360

set_option exponentiation.threshold 512

theorem routes {q : ℕ} (lo : 2^121 ≤ q) (hi : q ≤ 2^122) : AllRoutes q (2^175) :=
  all_at lo hi (fun _ hs => covers hs) (fun a _ => route_step lo a (@block))

/-- Every prescribed class has a bounded, odd representative reaching 1.
    Uses the accelerated map from CollatzPosDens.Definitions. -/
theorem all_seeds : Seed conductor (268*2^350) (2^182) :=
  seed_of_all (routes (by decide) (by decide))

#print axioms all_seeds

end Route360
