import IGBlueprint.Lib.N29_2ChartInverse
import IGBlueprint.Lib.N29_2TestEvaluation
import IGBlueprint.Lib.PlaneFieldChartCore

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set Topology

namespace IGBlueprint.Lib.N29_2

open IGBlueprint

/-- Conformal field pullback is jointly measurable in the field and a chart with measurable
pointwise coordinates. The continuously added function only needs measurable values on the
fixed source window. -/
theorem measurable_pullAdd_chartFamily {Ω : Type} [MeasurableSpace Ω] {U V : Window}
    (f : Ω → ℂ → ℂ) (g : Ω → ℂ → ℝ)
    (hf : ∀ ω, DifferentiableOn ℂ (f ω) (points V)) (hi : ∀ ω, InjOn (f ω) (points V))
    (hU : ∀ ω, MapsTo (f ω) (points V) (points U)) (hfm : ∀ z ∈ points V, Measurable fun ω => f ω z)
    (hg : ∀ ω, ContinuousOn (g ω) (points V)) (hgm : ∀ z ∈ points V, Measurable fun ω => g ω z) :
    Measurable fun p : Fld U × Ω => pullAdd V (f p.2) (g p.2) p.1 := by
  choose P hP _hmass hread using fun ω => PlaneTurn.pullAdd_formula_with_testValues (hf ω) (hi ω) (hU ω)
  have hInv (y : ℂ) : Measurable fun ω => Function.invFunOn (f ω) (points V) y :=
    measurable_invFunOn_chart (fun ω => (hf ω).continuousOn) hi hfm y
  have hPmeas (φ : Test V) (y : ℂ) : Measurable fun ω => P ω φ y := by
    let S := {ω | y ∈ f ω '' points V}
    have hS : MeasurableSet S := by
      simpa only [inter_univ] using
        measurableSet_mem_chartImage_inter_closed (fun ω => (hf ω).continuousOn) hfm isClosed_univ y
    have hd : Measurable fun ω : S => deriv (Function.invFunOn (f ω.1) (points V)) y := by
      let b (z : ℂ) (ω : S) := Function.invFunOn (f ω.1) (points V) z
      refine measurable_of_tendsto_metrizable (f := fun n : ℕ => fun ω : S =>
        (n : ℂ) * (b (y + (n : ℂ)⁻¹) ω - b y ω))
        (fun n => measurable_const.mul (((hInv _).comp measurable_subtype_coe).sub
          ((hInv y).comp measurable_subtype_coe))) (tendsto_pi_nhds.2 fun ω => ?_)
      have hinv := SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen (hf ω.1) (hi ω.1)
        (fun z hz => (hi ω.1).leftInvOn_invFunOn hz) ω.2
      have hn : Tendsto (fun n : ℕ => ‖(n : ℂ)‖) atTop atTop := by
        simpa only [Complex.norm_natCast] using (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [b, smul_eq_mul, hinv.deriv] using hinv.hasFDerivAt.lim (1 : ℂ) hn
    refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
    · have he (ω : S) : P ω.1 φ y = ‖deriv (Function.invFunOn (f ω.1) (points V)) y‖ ^ 2 *
          φ (Function.invFunOn (f ω.1) (points V) y) := by
        rw [hP, indicator_of_mem (show y ∈ f ω.1 '' points V from ω.2)]
      change Measurable (fun ω : S => P ω.1 φ y)
      simp_rw [he]
      exact (hd.norm.pow_const 2).mul (φ.continuous.measurable.comp
        ((hInv y).comp measurable_subtype_coe))
    · have he (ω : (Sᶜ : Set Ω)) : P ω.1 φ y = 0 := by
        rw [hP, indicator_of_notMem (show y ∉ f ω.1 '' points V from ω.2)]
      change Measurable (fun ω : (Sᶜ : Set Ω) => P ω.1 φ y)
      simp_rw [he]
      exact measurable_const
  have hgmeas : Measurable fun p : (points V) × Ω => g p.2 p.1 :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => continuousOn_iff_continuous_domRestrict.1 (hg ω)) (fun z => hgm z z.2)
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have hJ : Measurable fun p : Ω × ℂ => g p.1 p.2 * φ p.2 := by
    let A : Set (Ω × ℂ) := Prod.snd ⁻¹' points V
    have hA := V.isOpen.measurableSet.preimage (measurable_snd : Measurable (Prod.snd : Ω × ℂ → ℂ))
    refine measurable_of_restrict_of_restrict_compl hA ?_ ?_
    · have hm : Measurable fun p : A => (⟨p.1.2, p.2⟩ : points V) :=
        (measurable_snd.comp measurable_subtype_coe).subtype_mk
      exact (hgmeas.comp (hm.prodMk (measurable_fst.comp measurable_subtype_coe))).mul
        (φ.continuous.measurable.comp (measurable_snd.comp measurable_subtype_coe))
    · have hz : (fun p : (Aᶜ : Set (Ω × ℂ)) => g p.1.1 p.1.2 * φ p.1.2) = fun _ => 0 := by
        funext p
        rw [φ.zero_on_compl (show p.1.2 ∉ points V from p.2)]
        simp
      change Measurable (fun p : (Aᶜ : Set (Ω × ℂ)) => g p.1.1 p.1.2 * φ p.1.2)
      rw [hz]
      exact measurable_const
  have hiφ : Measurable fun ω => ∫ z, g ω z * φ z :=
    (hJ.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have he : (fun p : Fld U × Ω => pullAdd V (f p.2) (g p.2) p.1 φ) =
      fun p => p.1 (P p.2 φ) + ∫ z, g p.2 z * φ z := funext fun p => hread p.2 (g p.2) (hg p.2) p.1 φ
  rw [he]
  exact (measurable_pairing_of_testEval (fun ω => P ω φ) (hPmeas φ)).add (hiφ.comp measurable_snd)

end IGBlueprint.Lib.N29_2
