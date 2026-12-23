import IGBlueprint.Lib.N32_3FinMe
import IGBlueprint.Lib.N6_5FinRef
import IGBlueprint.Lib.RawPrefixMatch
import IGBlueprint.Lib.N24_5I

/-!
# Node 32.3, step `PastStep`: the left side of a contour in area time determines its past

`same_past`: two contours in area time with the same left side at `z` have the same values at equal times before the visit to `z`.
A side is a curve up to a change of time; the area of the parts from `z` gives the time back.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint IGBlueprint.Lib.N32_2Fin

attribute [local instance] CurveBorel.sphMetric PathMeasurable.sph_borel

variable {c c₁ : Contour} {z : ℂ} {r : ℝ}

/-- The clock of an arm. -/
def ti (r : ℝ) (hr : 0 ≤ r) : unitInterval :=
  ⟨r / (1 + r), div_nonneg hr (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem ti_lt (hr : 0 ≤ r) : (ti r hr : ℝ) < 1 := (div_lt_one (by linarith)).2 (by linarith)

theorem ti_ratio (hr : 0 ≤ r) : (ti r hr : ℝ) / (1 - ti r hr) = r := by
  have : 1 + r ≠ 0 := by linarith
  show r / (1 + r) / (1 - r / (1 + r)) = r
  field_simp; ring

/-- Every time before the last one is on the clock. -/
theorem ti_surj (u : unitInterval) (hu : (u : ℝ) < 1) : ∃ r, ∃ hr : 0 ≤ r, ti r hr = u := by
  have h1 : 0 < 1 - (u : ℝ) := sub_pos.2 hu
  refine ⟨u / (1 - u), div_nonneg u.2.1 h1.le, Subtype.ext ?_⟩
  show (u : ℝ) / (1 - u) / (1 + u / (1 - u)) = u
  field_simp; ring

theorem ti_le {r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') : ti r hr ≤ ti r' hr' ↔ r ≤ r' := by
  show r / (1 + r) ≤ r' / (1 + r') ↔ r ≤ r'
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

theorem raw_ti (hc : c ∈ Gd) (hr : 0 ≤ r) : rawArm z .left c (ti r hr) = pt (c.η (c.through z - r)) := by
  rw [rawArm_apply, ite_eq_left hc, arm, ite_eq_left (ti_lt hr), mul_div_assoc, ti_ratio]
  congr 2
  simp only [Side.sign]; ring

theorem raw_one (hc : c ∈ Gd) (s : Side) : rawArm z s c 1 = pole := by
  rw [rawArm_apply, ite_eq_left hc]; exact ite_eq_right (lt_irrefl _)

/-- The first part of the arm. -/
theorem raw_prefix (hc : c ∈ Gd) (hr : 0 ≤ r) :
    rawArm z .left c '' Iic (ti r hr) = pt '' c.interval (c.through z - r) (c.through z) := by
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨q, hq, rfl⟩ := ti_surj u (lt_of_le_of_lt (show (u : ℝ) ≤ ti r hr from hu) (ti_lt hr))
    have h1 := (ti_le hq hr).1 hu
    exact ⟨_, ⟨c.through z - q, ⟨by linarith, by linarith⟩, rfl⟩, (raw_ti hc hq).symm⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have h1 : 0 ≤ c.through z - t := by linarith [ht.2]
    refine ⟨ti _ h1, (ti_le h1 hr).2 (by linarith [ht.1]), ?_⟩
    rw [raw_ti hc h1, sub_sub_cancel]

/-- **The left side determines the past in area time.** -/
theorem same_past (A : c.atArea) (A₁ : c₁.atArea) (h : c.side z .left = c₁.side z .left) (hr : 0 ≤ r) :
    c.η (c.through z - r) = c₁.η (c₁.through z - r) := by
  have hc : c ∈ Gd := ⟨A.1, A.2.1⟩
  have hc₁ : c₁ ∈ Gd := ⟨A₁.1, A₁.2.1⟩
  rw [side_eq hc, side_eq hc₁] at h
  have h1 : Curve.ofRaw (rawArm z .left c) = Curve.ofRaw (rawArm z .left c₁) := by
    have h2 : (Curve.ofRaw (rawArm z .left c)).rev = (Curve.ofRaw (rawArm z .left c₁)).rev := h
    rw [← N6_5Fin.rev_rev (Curve.ofRaw (rawArm z .left c)), h2, N6_5Fin.rev_rev]
  obtain ⟨w, hw, himg⟩ := N24_5.exists_match (N24_5.matchCost_zero_of_eq h1) (ti r hr)
  have hw1 : (w : ℝ) < 1 := lt_of_le_of_ne w.2.2 fun h3 => by
    have : w = 1 := Subtype.ext h3
    rw [this, raw_one hc₁, raw_ti hc hr] at hw
    exact OnePoint.coe_ne_infty _ hw.symm
  obtain ⟨q, hq, rfl⟩ := ti_surj w hw1
  rw [raw_prefix hc hr, raw_prefix hc₁ hq] at himg
  have h4 := congrArg volume (OnePoint.coe_injective.image_injective himg)
  rw [A.2.2 _ _ (by linarith), A₁.2.2 _ _ (by linarith), sub_sub_cancel, sub_sub_cancel,
    ENNReal.ofReal_eq_ofReal_iff hr hq] at h4
  subst h4
  rw [raw_ti hc hr, raw_ti hc₁ hr] at hw
  exact (OnePoint.coe_injective hw).symm

end IGBlueprint.Lib.N32_3Fin
