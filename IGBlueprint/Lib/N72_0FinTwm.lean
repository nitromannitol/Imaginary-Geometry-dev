import IGBlueprint.Lib.N72_0FinTwn

/-!
# Node 72.0: the mean of the image of a ray, any seed

As `N24_3FinMean` and `N24_3FinBank`, which treat seeds without singularity. `cor p a ℓ g` is the correction of the regular field under the chart
`f` with inverse `g`: the turn of the derivative and the change of the singular part (`ℓ` a logarithm of `f z / z`). `DM` is the difference of the means;
it tends to zero at the trace (`DM_tendsto`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N72_0Fin.Cov

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin hiding chartTerm_eq extMean_eq extMean_harmonic DM DM_harmonic DM_eq DM_tendsto
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)

/-- The part of the chart term which comes from the singularity. -/
def xt (p : Seed) (s : ℝ) (K : Set ℂ) (z : ℂ) : ℝ :=
  -p.A*(logD (denQ K) (J K z)).im - p.b*(logD (denQ K) (J K z)).re + p.b*s

/-- The correction of the regular field. -/
def cor (p : Seed) (a : ℂ → ℝ) (ℓ g : ℂ → ℂ) (w : ℂ) : ℝ := p.σ*a w - p.A*(ℓ (g w)).im - p.b*(ℓ (g w)).re

theorem xt_harmonic {K : Set ℂ} (h : Hull K) (p : Seed) (s : ℝ) : Harmonic (ext K) (xt p s K) := fun z hz => by
  have h1 : AnalyticAt ℂ (fun z => logD (denQ K) (J K z)) z :=
    (((logD_spec h.denQ_props).1.comp h.J_diff fun z hz => (h.J_mem hz).1).analyticAt (h.isOpen_ext.mem_nhds hz))
  have h2 := ((N21_3.harmonicAt_const_mul h1.harmonicAt_im (-p.A)).add (N21_3.harmonicAt_const_mul h1.harmonicAt_re (-p.b))).add
    (N21_3.harmonicAt_const (p.b*s) z)
  refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun x => ?_)).2 h2
  show -p.A*_ - p.b*_ + p.b*s = -p.A*_ + -p.b*_ + p.b*s
  ring

section Ray
variable {e : PlaneRay} {T s : ℝ} (hg : e.geometricTo T) (hs : s ≤ T)
include hg hs

theorem chartTerm_eq (p : Seed) {z : ℂ} (hz : z ∈ ext (e.trace s)) :
    e.chartTerm p s z = p.σ*turn (e.trace s) z - π*p.σ + xt p s (e.trace s) z := by
  have h := hull_trace hg hs
  set K := e.trace s with hK
  obtain ⟨-,h2,h3⟩ := ray_trace hg hs
  obtain ⟨hQ1,hQ2,hQ3⟩ := N21_3.extLog_Q_spec (ray_spec hg hs)
  obtain ⟨hL1,hL2,hL3⟩ := N21_3.extLog_L_spec (ray_spec hg hs)
  rw [h2] at hQ1 hQ3 hL1 hL3
  have hc : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hcap : capOf K = s := capOf_trace hg hs
  have key : ∀ x ∈ ext K, x ≠ 0 ∧ J K x ≠ 0 ∧ deriv (F K) (J K x) ≠ 0 ∧ denQ K (J K x) = Real.exp s * (x⁻¹/J K x) ∧
      denL K (J K x) = Real.exp s * (-deriv (F K) (J K x)/x^2) := fun x hx => by
    have hw := h.J_mem hx
    have hF := h.F_ne hw
    have hFd : HasDerivAt (F K) (deriv (F K) (J K x)) (J K x) :=
      (h.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds hw)).hasDerivAt
    have hRd : deriv (R K) (J K x) = -deriv (F K) (J K x)/(F K (J K x))^2 := by
      have h1 : R K =ᶠ[𝓝 (J K x)] fun v => (F K v)⁻¹ :=
        eventuallyEq_of_mem (N21_3.isOpen_puncDisc.mem_nhds hw) fun v hv => h.R_eq hv
      exact ((hFd.inv hF).congr_of_eventuallyEq h1).deriv
    rw [h.F_J hx] at hF hRd
    refine ⟨hF,hw.2,h.deriv_F_ne hw,?_,?_⟩
    · rw [denQ,dslope_of_ne _ hw.2,slope_def_field,h.R_zero,sub_zero,sub_zero,h.R_eq hw,h.F_J hx,hcap]
    · rw [denL,hRd,hcap]
  obtain ⟨q1,q2,q3⟩ := logD_spec h.denQ_props
  obtain ⟨l1,l2,l3⟩ := logD_spec h.denL_props
  have eQ := h.log_unique hQ1.continuousOn hQ2 q1 q2 (fun x hx => by
    obtain ⟨k1,k2,k3,k4,k5⟩ := key x hx
    rw [hQ3 x hx,q3 _ (h.J_mem hx).1,k4,h3,← hK]; field_simp) z hz
  have eL := h.log_unique hL1.continuousOn hL2 l1 l2 (fun x hx => by
    obtain ⟨k1,k2,k3,k4,k5⟩ := key x hx
    rw [hL3 x hx,l3 _ (h.J_mem hx).1,k5,h3,← hK,(h.J_deriv hx).deriv]; field_simp) z hz
  unfold PlaneRay.chartTerm
  simp only
  rw [eQ,eL]
  simp only [turn,turnD,xt,Complex.neg_im,Complex.neg_re,Seed.a]
  ring

theorem extMean_eq (p : Seed) {z : ℂ} (hz : z ∈ ext (e.trace s)) :
    e.extMean p s z = p.C + (e.U s + p.ρ*e.V s/2)/Real.sqrt p.q -
      2/Real.sqrt p.q*(1 - J (e.trace s) z * cis (e.U s)).arg -
      p.ρ/Real.sqrt p.q*(1 - J (e.trace s) z * cis (e.V s)).arg + p.σ*turn (e.trace s) z - π*p.σ + xt p s (e.trace s) z := by
  unfold PlaneRay.extMean PlaneRay.lifted
  rw [N26_1Fin.harmonic_reciprocal,chartTerm_eq hg hs p hz,(ray_trace hg hs).2.2,neg_neg,neg_neg]
  ring

theorem extMean_harmonic (p : Seed) : Harmonic (ext (e.trace s)) (e.extMean p s) := fun z hz => by
  have h := hull_trace hg hs
  have h1 : InnerProductSpace.HarmonicAt (fun z => (e.lifted p.ρ s).harmonic p.q p.C (J (e.trace s) z)) z := by
    have h2 := N21_3.harmonicOnNhd_harmonic (e.lifted p.ρ s) p.q p.C (J (e.trace s) z) (h.J_mem hz).1
    exact N4_1.harmonicAt_comp h2 (h.J_diff.analyticAt (h.isOpen_ext.mem_nhds hz))
  have h3 := ((h1.add (N21_3.harmonicAt_const_mul (h.turn_harmonic z hz) p.σ)).add
    (N21_3.harmonicAt_const (-(π*p.σ)) z)).add (xt_harmonic h p s z hz)
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 h3
  filter_upwards [h.isOpen_ext.mem_nhds hz] with x hx
  show (e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s x) + e.chartTerm p s x = _ + _ + _ + _
  rw [chartTerm_eq hg hs p hx,(ray_trace hg hs).2.2]
  ring

end Ray

end IGBlueprint.Lib.N72_0Fin.Cov
