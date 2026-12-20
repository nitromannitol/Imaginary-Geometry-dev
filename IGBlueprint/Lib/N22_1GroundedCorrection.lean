import IGBlueprint.Lib.N22_1GroundedMean

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- The deterministic correction between the full-plane and proper
bank means is smooth throughout the proper domain, including the
trace itself. -/
theorem grounded_correction_smooth {e : PlaneRay} {U : Window} (p : Seed) (s : ℝ)
    {m ψ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hψ : plateau (e.trace s) U ψ 1) :
    ∀ z∈points U,ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w=>(1-ψ w)*(m w-e.mean p s w)) z := by
  intro z hz
  by_cases he:z∈e.outside s
  · exact (contDiffAt_const.sub hψ.1.contDiffAt).mul
      ((_root_.HarmonicAt.analyticAt (hm z hz)).contDiffAt.sub
        (_root_.HarmonicAt.analyticAt (hb.1 z he)).contDiffAt)
  · obtain ⟨N,hN,hKN,hOne⟩ := hψ.2.2.2
    have hzN := hKN (not_not.mp he)
    have hEq : (fun w=>(1-ψ w)*(m w-e.mean p s w))=ᶠ[𝓝 z] 0 := by
      filter_upwards [hN.mem_nhds hzN] with w hw
      simp [hOne hw]
    exact contDiffAt_const.congr_of_eventuallyEq hEq

/-- On a region where the grounded multiplier is one, its deterministic
correction has zero derivative and zero Laplacian. -/
theorem grounded_correction_harmonic_one {e : PlaneRay} (p : Seed) (s : ℝ)
    {m ψ : ℂ→ℝ} {N : Set ℂ} (hN : IsOpen N) (hOne : EqOn ψ 1 N) :
    Harmonic N (fun z=>(1-ψ z)*(m z-e.mean p s z)) := by
  intro z hz
  have hEq : (fun w=>(1-ψ w)*(m w-e.mean p s w))=ᶠ[𝓝 z] 0 := by
    filter_upwards [hN.mem_nhds hz] with w hw
    simp [hOne hw]
  exact (InnerProductSpace.harmonicAt_congr_nhds hEq).2 (InnerProductSpace.harmonicAt_const 0)

/-- On untouched outer regions where the multiplier is zero, the
correction is the difference of two actual harmonic means. -/
theorem grounded_correction_harmonic_zero {e : PlaneRay} {U : Window} (p : Seed) (s : ℝ)
    {m ψ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    {N : Set ℂ} (hN : IsOpen N) (hNU : N⊆points U∩e.outside s) (hZero : EqOn ψ 0 N) :
    Harmonic N (fun z=>(1-ψ z)*(m z-e.mean p s z)) := by
  intro z hz
  have hEq : (fun w=>(1-ψ w)*(m w-e.mean p s w))=ᶠ[𝓝 z]
      fun w=>m w-e.mean p s w := by
    filter_upwards [hN.mem_nhds hz] with w hw
    simp [hZero hw]
  exact (InnerProductSpace.harmonicAt_congr_nhds hEq).2 ((hm z (hNU hz).1).sub (hb.1 z (hNU hz).2))

end IGBlueprint.Lib.N22_1
