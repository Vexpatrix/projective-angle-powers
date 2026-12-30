import ProjectiveAngle.Defs

namespace ProjectiveAngle

/-- §3. The complement of the normalized power at the threshold. -/
noncomputable def W (t : ℝ) : ℝ := 1 - (2*t/Real.pi) ^ (13/10 : ℝ)

/-- §3. The common coefficient extracted from the two estimates of Lemma 1. -/
noncomputable def gain (t : ℝ) : ℝ :=
  Real.sin (t/2) * (1 - Real.sin t) / max 0.95 (Real.cos (t/2))

end ProjectiveAngle
