import ProjectiveAngle.Vectors.ThreePoint

/-!
# Lemma 1

The two three-point estimates on every space of Theorem 1: `𝔽P^d` for `𝔽 = ℝ, ℂ, ℍ` and `d ≥ 2`
(the vector argument of §2), and the Cayley plane (two-point homogeneity).
-/

open Quaternion

namespace ProjectiveAngle

/-- **Lemma 1.** -/
theorem lemma1_thm : Statements.lemma1 :=
  ⟨fun d _ => ⟨threePoint_vec (d + 1), threePoint_vec (d + 1), threePoint_vec (d + 1)⟩,
    threePoint_cayley⟩

end ProjectiveAngle

