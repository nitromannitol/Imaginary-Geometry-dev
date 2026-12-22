import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N5_3LiftEdge

/-! 27.1: points near a nonzero real point stay on the slit plane after a quarter turn. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open N4_2

theorem ReceiverSlit {s u : ℝ} (hsu : s < u) {c : ℝ → ℂ} (hc : ContinuousOn c (Icc s u))
    (hc0 : c s = 0) (hH : ∀ b ∈ Ioc s u, c b ∈ IGBlueprint.H)
    {x' : ℝ} (hx : x' ≠ 0) :
    ∀ᶠ y in 𝓝 (x' : ℂ), ∀ b ∈ Icc s u, Complex.I * (y - c b) ∈ Complex.slitPlane := by
  have hK : IsCompact (c '' Icc s u) := isCompact_Icc.image_of_continuousOn hc
  have h : ∀ᶠ y in 𝓝 (x' : ℂ), ∀ z ∈ c '' Icc s u,
      Complex.I * (y - z) ∈ Complex.slitPlane := by
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    have hmem : Complex.I * ((x' : ℂ) - z) ∈ Complex.slitPlane := by
      obtain ⟨b, hb, rfl⟩ := hz
      rw [Complex.mem_slitPlane_iff]
      rcases eq_or_lt_of_le hb.1 with h | h
      · exact Or.inr (by simpa [← h, hc0] using hx)
      · have h' : 0 < (c b).im := hH b ⟨h, hb.2⟩
        exact Or.inl (by simpa using h')
    have hcont : Continuous (fun p : ℂ × ℂ => Complex.I * (p.1 - p.2)) := by fun_prop
    exact (Complex.isOpen_slitPlane.preimage hcont).mem_nhds hmem
  exact h.mono fun y hy b hb => hy _ (mem_image_of_mem c hb)

end IGBlueprint.Lib.N27_1
