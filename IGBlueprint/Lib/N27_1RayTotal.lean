import IGBlueprint.Lib.N27_1RayRead
import IGBlueprint.Lib.N27_1TotalField

/-! Node 27.1 (board draft, igc-c2): the ray read is the pure read of the total field.

`ray_read_eq` gives the ray read as a pull-back through `F = chart ∘ o.f` with the term
`−A·θ − b·log‖F‖ − σ·φ + c`. For any continuous argument branch `ψ` on the field window
(for instance the slit-window branch of the total-field insertion), `θ = ψ ∘ F + const` on the
middle cap (`lift_shift_const`). Then `pullAdd_total` moves `−A·ψ − b·log|·|` into the field:
the read is the pull-back of `h + regular U (−A·ψ − b·log|·|)` with the coordinate term
`−σ·φ + c'` alone (`ray_read_total`). `F` is conformal on the middle cap (`differentiableOn_F`,
`injOn_F`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- Two continuous lifts of the same argument on a preconnected set differ by a constant. -/
theorem lift_shift_const {S : Set ℂ} (hS : IsPreconnected S) {F : ℂ → ℂ} {θ ψ : ℂ → ℝ}
    (hθ : ContinuousOn θ S) (hψ : ContinuousOn (fun z => ψ (F z)) S)
    (hθa : ∀ z ∈ S, ArgOf (θ z) (F z)) (hψa : ∀ z ∈ S, ArgOf (ψ (F z)) (F z))
    {z₀ : ℂ} (hz₀ : z₀ ∈ S) : ∀ z ∈ S, θ z = ψ (F z) + (θ z₀ - ψ (F z₀)) := by
  intro z hz
  have h := turn_const hS (hθ.sub hψ)
    (fun y hy => ArcTurn.argOf_sub (hθa y hy) (hψa y hy)) hz hz₀
  have h' : θ z - ψ (F z) = θ z₀ - ψ (F z₀) := h
  linarith

namespace OpeningLift

theorem injOn_f (o : Opening) (hz : 0 < o.z.im) : InjOn o.f {w : ℂ | 0 < w.im} := by
  intro w₁ hw₁ w₂ hw₂ h
  have hne : ∀ w : ℂ, 0 < w.im → w - star o.z ≠ 0 := fun w hw h0 => by
    have := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at this
    linarith
  have hP : o.poleImage ≠ 0 := by
    have h1 := z_ne_zero o hz
    have h2 := star_z_ne_zero o hz
    show IGBlueprint.cis o.a.w * star o.z / o.z ≠ 0
    exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) h2) h1
  have hzz : o.z - star o.z ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at this
    linarith
  have h1 := hne w₁ hw₁
  have h2 := hne w₂ hw₂
  change o.poleImage * (w₁ - o.z) / (w₁ - star o.z) =
    o.poleImage * (w₂ - o.z) / (w₂ - star o.z) at h
  rw [div_eq_div_iff h1 h2] at h
  have h3 : o.poleImage * ((w₁ - w₂) * (o.z - star o.z)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 hP
  · exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right hzz)

end OpeningLift

variable {e : PlaneRay} {s : ℝ}

theorem differentiableOn_F (hf : reciprocalDisk (e.trace s) s (e.inv s)) (o : Opening)
    (hz : 0 < o.z.im) {S : Set ℂ} (hS : ∀ w ∈ S, 0 < w.im) (hSz : o.z ∉ S) :
    DifferentiableOn ℂ (fun z => N21_3.chart (e.inv s) (o.f z)) S := by
  have hc := (N21_3.isConformalBijection_chart hf).1
  have hfd : DifferentiableOn ℂ o.f S := fun w hw => by
    have hne : w ≠ star o.z := fun h => by
      have := congrArg Complex.im h
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith [hS w hw]
    exact (OpeningLift.hasDerivAt_f o hne).differentiableAt.differentiableWithinAt
  exact hc.comp hfd fun w hw =>
    OpeningLift.f_mem_puncDisc o hz (hS w hw) (fun h => hSz (h ▸ hw))

theorem injOn_F (hf : reciprocalDisk (e.trace s) s (e.inv s)) (o : Opening)
    (hz : 0 < o.z.im) {S : Set ℂ} (hS : ∀ w ∈ S, 0 < w.im) (hSz : o.z ∉ S) :
    InjOn (fun z => N21_3.chart (e.inv s) (o.f z)) S := by
  have hc := (N21_3.isConformalBijection_chart hf).2.injOn
  have hmaps : MapsTo o.f S (N21_3.puncDisc : Set ℂ) := fun w hw =>
    OpeningLift.f_mem_puncDisc o hz (hS w hw) (fun h => hSz (h ▸ hw))
  exact hc.comp ((OpeningLift.injOn_f o hz).mono fun w hw => hS w hw) hmaps

/-- **The ray read is the pure read of the total field.** For a continuous argument branch `ψ`
on the field window, the ray read is the pull-back through `F` of `h + regular U g`, with
`g = −A·ψ − b·log|·|`, carrying only the coordinate term `−σ·φ + c'`. -/
theorem ray_read_total {U : Window} (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed)
    (hq : 0 < p.q) (o : Opening) (N : Nest) (hu : o.usable N)
    (ho : o.a = e.lifted p.ρ s)
    (hsmall : closure (points N.outer.inside) ⊆ closedBall 0 (3 * o.R))
    (x : ExitPair U) (hx : x.1 = e) {ψ : ℂ → ℝ} (hψc : ContinuousOn ψ (points U))
    (hψa : ∀ w ∈ points U, ArgOf (ψ w) w)
    (hmaps : MapsTo (fun z => N21_3.chart (e.inv s) (o.f z)) (points N.middle.inside) (points U))
    (hgU : LocallyIntegrableOn (fun w => -p.A * ψ w - p.b * Real.log ‖w‖) (points U)) :
    ∃ (φ : ℂ → ℝ) (c : ℝ), ContinuousOn φ (points N.outer.inside) ∧
      (∀ z ∈ points N.outer.inside,
        ArgOf (φ z) (deriv (N21_3.chart (e.inv s)) (o.f z) * deriv o.f z)) ∧
      (o.fromExit N p s x).2 = pullAdd N.middle.inside (fun z => N21_3.chart (e.inv s) (o.f z))
        (fun z => -p.σ * φ z + c)
        (x.2 + regular U (fun w => -p.A * ψ w - p.b * Real.log ‖w‖)) := by
  obtain ⟨θ, φ, c, hθc, hθa, hφc, hφa, hread⟩ := ray_read_eq hf p hq o N hu ho hsmall x hx
  obtain ⟨hv, hN, hzo⟩ := hu
  have hz : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  have hmo : points N.middle.inside ⊆ points N.outer.inside := points_subset_of_within hN.2.2.2.2
  have hS : ∀ w ∈ points N.middle.inside, 0 < w.im := fun w hw => im_pos_of_mem hN.2.1 hw
  have hSz : o.z ∉ points N.middle.inside := fun h => hzo (subset_closure (hmo h))
  have hdF : DifferentiableOn ℂ (fun z => N21_3.chart (e.inv s) (o.f z)) (points N.middle.inside) := differentiableOn_F hf o hz hS hSz
  have hiF : InjOn (fun z => N21_3.chart (e.inv s) (o.f z)) (points N.middle.inside) := injOn_F hf o hz hS hSz
  have hψF : ContinuousOn (fun z => ψ (N21_3.chart (e.inv s) (o.f z))) (points N.middle.inside) :=
    hψc.comp hdF.continuousOn hmaps
  have hconn := isConnected_points' hN.2.1
  obtain ⟨z₀, hz₀⟩ := hconn.1
  have hshift := lift_shift_const hconn.2 (hθc.mono hmo) hψF (fun z hz => hθa z (hmo hz))
    (fun z hz => hψa (N21_3.chart (e.inv s) (o.f z)) (hmaps hz)) hz₀
  have hlog : ContinuousOn (fun z => Real.log ‖N21_3.chart (e.inv s) (o.f z)‖) (points N.middle.inside) :=
    ContinuousOn.log (continuous_norm.comp_continuousOn hdF.continuousOn)
      fun z hz => norm_ne_zero_iff.2 (hψa (N21_3.chart (e.inv s) (o.f z)) (hmaps hz)).1
  have hgc : ContinuousOn (fun z => -p.A * ψ (N21_3.chart (e.inv s) (o.f z)) - p.b * Real.log ‖N21_3.chart (e.inv s) (o.f z)‖)
      (points N.middle.inside) :=
    (continuousOn_const.mul hψF).sub (continuousOn_const.mul hlog)
  refine ⟨φ, c - p.A * (θ z₀ - ψ (N21_3.chart (e.inv s) (o.f z₀))), hφc, hφa, ?_⟩
  rw [hread]
  refine TotalField.pullAdd_total hdF hiF hmaps
    (continuousOn_const.mul (hφc.mono hmo) |>.add continuousOn_const) hgc hgU
    (fun z hz => ?_) x.2
  try beta_reduce
  rw [hshift z hz]
  try simp only [Pi.add_apply, Pi.mul_apply]
  ring

end IGBlueprint.Lib.N27_1
