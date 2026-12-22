import IGBlueprint.S19Data

set_option autoImplicit false
noncomputable section

/-! # Node 19.5: reduction to the truncated-weight form of 19.4

The printed proof of 19.4 (IG.tex 8385-8459) shows, for `K ≥ 8` ("allowing `K = 8`") and
`a, b > -2`, that reversal symmetry of the ordinary adjacent chord holds exactly when the
truncated weights are half the critical weight `d = crit K = K/2 - 4`:

  `min(a, d) = min(b, d) = d/2`.

For `K > 8` this is `a = b = K/4 - 2` (the frozen 19.4); at `K = 8`, `d = 0` and it is
`a, b ≥ 0` (19.5, IG.tex 8469-8476). `TruncatedForm` is that statement, and
`n19_5_of_truncatedForm`, `n19_4_of_truncatedForm` derive both frozen nodes from it. The
frozen `n19_4` assumes `8 < K` and so carries no information at `K = 8`. -/

namespace IGBlueprint.Lib.N19_5

open IGBlueprint

/-- 19.4 in the form of its printed proof, valid for `K ≥ 8`. -/
def TruncatedForm : Prop :=
  ∀ K a b : ℝ, 8 ≤ K → -2 < a → -2 < b →
    (antiSymmetric (adjLaw K a b) ↔ min a (crit K) = crit K / 2 ∧ min b (crit K) = crit K / 2)

theorem crit_eight : crit 8 = 0 := by norm_num [crit]

theorem min_crit_eight_iff (a : ℝ) : min a (crit 8) = crit 8 / 2 ↔ 0 ≤ a := by
  rw [crit_eight, zero_div]
  constructor
  · intro h; by_contra ha; push Not at ha
    rw [min_eq_left ha.le] at h; linarith
  · intro ha; exact min_eq_right ha

theorem min_crit_above_iff {K : ℝ} (hK : 8 < K) (a : ℝ) :
    min a (crit K) = crit K / 2 ↔ a = K / 4 - 2 := by
  have hc : 0 < crit K := by simp only [crit]; linarith
  constructor
  · intro h
    rcases le_total a (crit K) with h' | h'
    · rw [min_eq_left h'] at h; rw [h]; simp only [crit]; ring
    · rw [min_eq_right h'] at h; linarith
  · intro h
    have : a = crit K / 2 := by rw [h]; simp only [crit]; ring
    rw [this, min_eq_left (by linarith)]

/-- 19.5 from the truncated form. -/
theorem n19_5_of_truncatedForm (hT : TruncatedForm) (a b : ℝ) (ha : -2 < a) (hb : -2 < b) :
    antiSymmetric (adjLaw 8 a b) ↔ 0 ≤ a ∧ 0 ≤ b := by
  rw [hT 8 a b le_rfl ha hb, min_crit_eight_iff, min_crit_eight_iff]

/-- The frozen 19.4 is the case `K > 8` of the truncated form. -/
theorem n19_4_of_truncatedForm (hT : TruncatedForm) (K a b : ℝ) (hK : 8 < K) (ha : -2 < a)
    (hb : -2 < b) : antiSymmetric (adjLaw K a b) ↔ a = K / 4 - 2 ∧ b = K / 4 - 2 := by
  rw [hT K a b hK.le ha hb, min_crit_above_iff hK, min_crit_above_iff hK]

end IGBlueprint.Lib.N19_5
