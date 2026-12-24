import IGBlueprint.Lib.N24_3Fin

/-! # Node 24.3 for a general seed: the exterior mean in terms of the hull

For every seed the chart correction is the multiple `σ turn` of the turn of the hull plus
a harmonic part coming from the insertion at the origin. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.P10bChart
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_3 (chart puncDisc recipChart HConv)

/-- The logarithm of the normalized quotient `R(w)/w`, read at the point `J z`. -/
def qq (K : Set ℂ) (w : ℂ) : ℂ := logD (denQ K) w

theorem denQ_J {K : Set ℂ} (h : Hull K) {x : ℂ} (hx : x ∈ ext K) :
    denQ K (J K x) = Real.exp (capOf K) * (x⁻¹/J K x) := by
  have hw := h.J_mem hx
  rw [denQ,dslope_of_ne _ hw.2,slope_def_field,h.R_zero,sub_zero,sub_zero,h.R_eq hw,h.F_J hx]

theorem exp_qq_J {K : Set ℂ} (h : Hull K) {x : ℂ} (hx : x ∈ ext K) :
    Complex.exp (qq K (J K x)) = Real.exp (capOf K) * (x⁻¹/J K x) := by
  rw [qq,(logD_spec h.denQ_props).2.2 _ (h.J_mem hx).1,denQ_J h hx]

section Ray
variable {e : PlaneRay} {T s : ℝ} (hg : e.geometricTo T) (hs : s ≤ T)
include hg hs

theorem chartTerm_gen (p : Seed) {z : ℂ} (hz : z ∈ ext (e.trace s)) :
    e.chartTerm p s z = p.σ*turn (e.trace s) z - π*p.σ - p.A*(qq (e.trace s) (J (e.trace s) z)).im +
      p.b*(s - (qq (e.trace s) (J (e.trace s) z)).re) := by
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
    · rw [denQ_J h hx,hcap]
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
  rw [eQ,eL,show p.a = 2*p.σ + p.A from rfl]
  simp only [turn,turnD,qq,Complex.neg_im,Complex.neg_re]
  ring

theorem extMean_gen (p : Seed) {z : ℂ} (hz : z ∈ ext (e.trace s)) :
    e.extMean p s z = p.C + (e.U s + p.ρ*e.V s/2)/Real.sqrt p.q -
      2/Real.sqrt p.q*(1 - J (e.trace s) z * cis (e.U s)).arg -
      p.ρ/Real.sqrt p.q*(1 - J (e.trace s) z * cis (e.V s)).arg + p.σ*turn (e.trace s) z - π*p.σ -
      p.A*(qq (e.trace s) (J (e.trace s) z)).im + p.b*(s - (qq (e.trace s) (J (e.trace s) z)).re) := by
  unfold PlaneRay.extMean PlaneRay.lifted
  rw [N26_1Fin.harmonic_reciprocal,chartTerm_gen hg hs p hz,(ray_trace hg hs).2.2,neg_neg,neg_neg]
  ring

theorem qq_harmonic {z : ℂ} (hz : z ∈ ext (e.trace s)) :
    InnerProductSpace.HarmonicAt (fun x => (qq (e.trace s) (J (e.trace s) x)).im) z ∧
    InnerProductSpace.HarmonicAt (fun x => (qq (e.trace s) (J (e.trace s) x)).re) z := by
  have h := hull_trace hg hs
  have h1 := (logD_spec h.denQ_props).1.analyticAt (isOpen_ball.mem_nhds (h.J_mem hz).1)
  have h2 : AnalyticAt ℂ (fun x => qq (e.trace s) (J (e.trace s) x)) z :=
    h1.comp (h.J_diff.analyticAt (h.isOpen_ext.mem_nhds hz))
  exact ⟨h2.harmonicAt_im,h2.harmonicAt_re⟩

theorem extMean_harmonic_gen (p : Seed) : Harmonic (ext (e.trace s)) (e.extMean p s) := fun z hz => by
  have h := hull_trace hg hs
  have h1 : InnerProductSpace.HarmonicAt (fun z => (e.lifted p.ρ s).harmonic p.q p.C (J (e.trace s) z)) z := by
    have h2 := N21_3.harmonicOnNhd_harmonic (e.lifted p.ρ s) p.q p.C (J (e.trace s) z) (h.J_mem hz).1
    exact N4_1.harmonicAt_comp h2 (h.J_diff.analyticAt (h.isOpen_ext.mem_nhds hz))
  obtain ⟨hi,hr⟩ := qq_harmonic hg hs hz
  have h3 := (((h1.add (N21_3.harmonicAt_const_mul (h.turn_harmonic z hz) p.σ)).add
    (N21_3.harmonicAt_const (-(π*p.σ)) z)).add (N21_3.harmonicAt_const_mul hi (-p.A))).add
    ((N21_3.harmonicAt_const_mul hr (-p.b)).add (N21_3.harmonicAt_const (p.b*s) z))
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 h3
  filter_upwards [h.isOpen_ext.mem_nhds hz] with x hx
  show (e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s x) + e.chartTerm p s x = _
  rw [chartTerm_gen hg hs p hx,(ray_trace hg hs).2.2]
  simp only [Pi.add_apply]
  ring

end Ray

end IGBlueprint.PrintedIV.P10bChart
