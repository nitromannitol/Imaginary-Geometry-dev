import IGBlueprint.Lib.N29_1OpeningBank

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- The real corrected mean is constant on any open connected unmarked bank interval
in the opening's log ball. In particular any one calibrated anchor reading fixes
the mean throughout such an interval. -/
theorem opening_mean_constant (w v ρ : ℝ) (z : ℂ) (R x q b C : ℝ)
    (hR : 0 < R) (hz : 8*R < z.im) {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    (hsub : I ⊆ Ioo (-(3*R)) (3*R))
    (hmark : ∀ u ∈ I, (PlaneTurn.before w v ρ z R x).f (u : ℂ) ≠ cis w ∧
      (PlaneTurn.before w v ρ z R x).f (u : ℂ) ≠ cis v) :
    let o := PlaneTurn.before w v ρ z R x
    ∀ u ∈ I, ∀ u' ∈ I,
      o.a.harmonic q C (o.f (u : ℂ)) + o.correction q b (u : ℂ) =
      o.a.harmonic q C (o.f (u' : ℂ)) + o.correction q b (u' : ℂ) := by
  intro o
  let θ := fun u : ℝ => (o.lift (u : ℂ)).im
  let m := fun u : ℝ => (o.a.harmonic q C ∘ cis) (θ u) +
    (o.a.strength q-chi q)*θ u-chi q*(π/2)
  obtain ⟨hl,hd⟩ := opening_log_specs w v ρ z R x hR hz
  have hθ (u : ℝ) (hu : u ∈ I) : DifferentiableAt ℝ θ u := by
    have hu' := hsub hu
    have hball : (u : ℂ) ∈ Metric.ball (0 : ℂ) (3*R) := by
      rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_lt]
      exact hu'
    have h := hl.1.differentiableAt (Metric.isOpen_ball.mem_nhds hball)
    exact Complex.imCLM.differentiableAt.comp u ((h.restrictScalars ℝ).comp u Complex.ofRealCLM.differentiableAt)
  have hargs := opening_real_arguments w v ρ z R x hR hz
  have hm (u : ℝ) (hu : u ∈ I) : HasDerivAt m 0 u := by
    have h := hargs u (hsub hu)
    have hmarked := hmark u hu
    have hw : cis (θ u) ≠ cis o.a.w := by rw [← h.2.1]; exact hmarked.1
    have hv (i : o.a.Idx) : cis (θ u) ≠ cis (o.a.v i) := by
      rw [← h.2.1]
      obtain ⟨n,hn⟩ := i
      change n < 1 at hn
      have he : n = 0 := by omega
      subst n
      exact hmarked.2
    have hv' := ((N21_1.boundary o.a q C).2 (θ u)).1 hw hv
    have hder := (hv'.comp u (hθ u hu).hasDerivAt).add ((hθ u hu).hasDerivAt.const_mul (o.a.strength q-chi q))
    exact (hder.sub_const (chi q*(π/2))).congr_deriv (by ring)
  have hmconst (u u' : ℝ) (hu : u ∈ I) (hu' : u' ∈ I) : m u = m u' :=
    hI.is_const_of_deriv_eq_zero hIc (fun u hu => (hm u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hm u hu).deriv) hu hu'
  have he (u : ℝ) (hu : u ∈ I) : m u = o.a.harmonic q C (o.f (u : ℂ)) + o.correction q b (u : ℂ) := by
    have h := hargs u (hsub hu)
    dsimp [m,θ,Opening.correction,Function.comp_apply]
    rw [← h.2.1,h.1,h.2.2]
    ring
  intro u hu u' hu'
  rw [← he u hu,← he u' hu']
  exact hmconst u u' hu hu'

end IGBlueprint.Lib.N29_1
