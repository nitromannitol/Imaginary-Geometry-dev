import IGBlueprint.Lib.N27_1_OrientEval

/-! Node 27.1, card 240: the real Moebius change preserves the half plane. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.SphereRiemann (HoloAt shiftH shiftH_pt)
open IGBlueprint.Lib.HydroBdry (mulH mulH_pt extended_comp isRegion_half' toPole_pt)
open IGBlueprint.Lib.SphereTopology (toPole)

theorem OrientImage (c d : ℝ) :
    orientH c d '' half = half := by
  have hne : ∀ (e : ℝ) (z : ℂ), 0 < z.im → z ≠ (e : ℂ) := by
    intro e z hz h
    rw [h, Complex.ofReal_im] at hz
    exact lt_irrefl _ hz
  have him : ∀ (e f : ℝ) (z : ℂ), 0 < z.im → 0 < (-(z - e)⁻¹ + f).im := by
    intro e f z hz
    have h0 : z - (e : ℂ) ≠ 0 := sub_ne_zero.2 (hne e z hz)
    have h1 : (-(z - e)⁻¹ + f).im = z.im / Complex.normSq (z - e) := by
      rw [Complex.add_im, Complex.neg_im, Complex.inv_im, Complex.sub_im, Complex.ofReal_im,
        Complex.ofReal_im]
      ring
    rw [h1]
    exact div_pos hz (Complex.normSq_pos.2 h0)
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hz' : 0 < z.im := hz
    rw [(OrientEval c d (hne d z hz')).1]
    exact ⟨_, him d c z hz', rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hw' : 0 < w.im := hw
    set z : ℂ := -(w - c)⁻¹ + d with hzdef
    have hz : 0 < z.im := him c d w hw'
    refine ⟨pt z, ⟨z, hz, rfl⟩, ?_⟩
    rw [(OrientEval c d (hne d z hz)).1]
    congr 1
    rw [hzdef, add_sub_cancel_right, inv_neg, inv_inv, neg_neg, sub_add_cancel]

end IGBlueprint.Lib.N27_1
