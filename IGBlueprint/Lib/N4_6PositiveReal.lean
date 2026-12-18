import IGBlueprint.Lib.N4_6RoundCollar
import InteractingSLE.Spec.Sec7.R5LiftOrder

/-! The real derivative of a reflected conformal access is positive. A short
real interval about the opening therefore has the usual increasing order. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N4_6PositiveReal

open QuantumZipper (Hbar)
open InteractingSLE.Sec7.R5Lift

/-- Holomorphic extension across a real diameter, with a conformal upper
half-ball mapping into the upper half-plane, has a positive derivative at
the center. -/
theorem reflected_deriv_positive {F : ℂ → ℂ} {x r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ F (ball (x : ℂ) r))
    (hreal : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (F z).im = 0)
    (hm : MapsTo F (ball (x : ℂ) r ∩ QuantumZipper.H) QuantumZipper.H)
    (hi : InjOn F (ball (x : ℂ) r ∩ QuantumZipper.H)) :
    ∃ d : ℝ, 0 < d ∧ deriv F x = (d : ℂ) := by
  obtain ⟨d,hd0,hlim⟩ := exists_pos_tendsto_deriv_of_reflect' hr
    (hd.mono inter_subset_right) (hd.continuousOn.mono inter_subset_right) hreal
    (fun z hz => hm ⟨hz.2,hz.1⟩) (hi.mono (show QuantumZipper.H ∩ ball (x : ℂ) r ⊆ ball (x : ℂ) r ∩ QuantumZipper.H from fun z hz => ⟨hz.2,hz.1⟩))
  have hdc : ContinuousOn (deriv F) (ball (x : ℂ) r) := (hd.analyticOnNhd isOpen_ball).deriv.continuousOn
  have hlim' := ((hdc _ (mem_ball_self hr)).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))).tendsto.mono_left
    (show 𝓝[QuantumZipper.H] (x : ℂ) ≤ 𝓝 (x : ℂ) from nhdsWithin_le_nhds)
  have hcl : (x : ℂ) ∈ closure QuantumZipper.H := by rw [InteractingSLE.closure_H]; simp [Hbar]
  haveI : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  exact ⟨d,hd0,tendsto_nhds_unique hlim' hlim⟩

/-- Near a reflected opening the real coordinate is strictly increasing. -/
theorem reflected_real_mono_near {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ F (ball (0 : ℂ) r))
    (hreal : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (F z).im = 0)
    (hm : MapsTo F (ball (0 : ℂ) r ∩ QuantumZipper.H) QuantumZipper.H)
    (hi : InjOn F (ball (0 : ℂ) r ∩ QuantumZipper.H)) :
    ∃ δ > 0, δ < r ∧ StrictMonoOn (fun x : ℝ => (F x).re) (Icc (-δ) δ) := by
  obtain ⟨d,hd0,hder⟩ := reflected_deriv_positive (x := 0) (by simpa using hr)
    (by simpa using hd) (by simpa using hreal) (by simpa using hm) (by simpa using hi)
  have hdc : ContinuousOn (deriv F) (ball (0 : ℂ) r) := (hd.analyticOnNhd isOpen_ball).deriv.continuousOn
  have hdlim := ((continuous_re.continuousAt.comp ((hdc _ (mem_ball_self hr)).continuousAt
    (ball_mem_nhds _ hr)))).tendsto
  have hder0 : deriv F (0 : ℂ) = (d : ℂ) := by simpa using hder
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < (deriv F z).re := hdlim.eventually (Ioi_mem_nhds (by change 0 < (deriv F 0).re; rw [hder0,ofReal_re]; exact hd0))
  obtain ⟨ε,hε,hεd⟩ := Metric.eventually_nhds_iff.1 hev
  let δ := min r ε / 2
  have hδ : 0 < δ := div_pos (lt_min hr hε) (by norm_num)
  have hδr : δ < r := by dsimp [δ]; linarith [min_le_left r ε]
  have hδε : δ < ε := by dsimp [δ]; linarith [min_le_right r ε]
  have hball (x : ℝ) (hx : x ∈ Icc (-δ) δ) : (x : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs]
    exact (abs_le.2 hx).trans_lt hδr
  have hmder (x : ℝ) (hx : x ∈ Icc (-δ) δ) : 0 < (deriv F x).re := by
    apply hεd
    rw [dist_zero_right,norm_real,Real.norm_eq_abs]
    exact (abs_le.2 hx).trans_lt hδε
  have hDer (x : ℝ) (hx : x ∈ Icc (-δ) δ) : HasDerivAt (fun x : ℝ => (F x).re) (deriv F x).re x := by
    have h1 := (hd.differentiableAt (isOpen_ball.mem_nhds (hball x hx))).hasDerivAt
    exact h1.real_of_complex
  refine ⟨δ,hδ,hδr,strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x hx => (hDer x hx).continuousAt.continuousWithinAt) ?_⟩
  intro x hx
  have hx' : x ∈ Icc (-δ) δ := interior_subset hx
  rw [(hDer x hx').deriv]
  exact hmder x hx'

end IGBlueprint.Lib.N4_6PositiveReal
