import IGBlueprint.Fields
import Mathlib.Analysis.Calculus.BumpFunction.Normed

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
namespace IGBlueprint.Lib.N59_2

/-- A compact test of unit mass above a prescribed nonempty open real interval. -/
theorem literal_mass_one {J : Set ℝ} (hJ : IsOpen J) (hN : J.Nonempty) :
    ∃ K : Set ℂ, IsCompact K ∧ K⊆H ∧ Complex.re '' K⊆J ∧
      ∃ φ : PlaneTest, tsupport φ⊆K ∧ (∫ z, φ z)=1 := by
  obtain ⟨x,hx⟩ := hN
  let V := H∩Complex.re ⁻¹' J
  have hVo : IsOpen V := QuantumZipper.isOpen_H.inter (hJ.preimage continuous_re)
  have hx' : (x:ℂ)+I∈V := by
    constructor
    · change 0<((x:ℂ)+I).im
      simp
    · simpa [V] using hx
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 hVo ((x:ℂ)+I) hx'
  let b : ContDiffBump ((x:ℂ)+I) := ⟨ε/4,ε/2,by positivity,by linarith⟩
  let φ : PlaneTest := ⟨b.normed volume,b.contDiff_normed,b.hasCompactSupport_normed,by simp⟩
  have hK : tsupport φ⊆V := by
    change tsupport (b.normed volume)⊆V
    rw [b.tsupport_normed_eq]
    exact (Metric.closedBall_subset_ball (by simp [b]; linarith)).trans hball
  exact ⟨tsupport φ,φ.hasCompactSupport,hK.trans inter_subset_left,
    (by rintro y ⟨z,hz,he⟩; rw [←he]; exact (hK hz).2),φ,subset_rfl,b.integral_normed⟩

/-- A single normalized test sequence determines at most one literal constant. -/
theorem literal_constant_unique {a b : ℝ} {v : ℕ → ℝ}
    (ha : Tendsto (fun n => v n-a) atTop (𝓝 0))
    (hb : Tendsto (fun n => v n-b) atTop (𝓝 0)) : a=b := by
  have h := ha.sub hb
  have he : (fun n => (v n-a)-(v n-b))=(fun _ : ℕ => b-a) := by funext n;ring
  rw [he] at h
  have hzero := tendsto_nhds_unique h tendsto_const_nhds
  linarith

end IGBlueprint.Lib.N59_2
