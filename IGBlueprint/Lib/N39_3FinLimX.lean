import IGBlueprint.Lib.N39_3FinSel
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Node 39.3: the limits of the pairings

`exists_X`: along tests whose vectors tend fast to an orthonormal family `e` the pairings converge almost surely, to the variables
`Iso (e i)`. `X_law`: the limit is a standard Gaussian vector.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib LQGMetric

variable {D : Window} (hD : ZBAdmissible D) (hne : (points D).Nonempty)

theorem iso_sum {ι : Type} (e : ι → EH D) (t : ι → ℝ) (s : Finset ι) :
    Iso hD hne (∑ i ∈ s, t i • e i) =ᵐ[gffLaw D 0] fun h => ∑ i ∈ s, t i * Iso hD hne (e i) h := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (gffLaw D 0)] with h hh
    rw [hh, Finset.sum_empty]; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, map_add, map_smul]
    filter_upwards [Lp.coeFn_add (t a • Iso hD hne (e a)) (Iso hD hne (∑ i ∈ s, t i • e i)), Lp.coeFn_smul (t a) (Iso hD hne (e a)), ih]
      with h h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]
    rfl

/-- The square mean of the error. -/
theorem err_sq (φ : Test D) (e : EH D) : ∫⁻ h : Fld D, ENNReal.ofReal ((h φ - Iso hD hne e h) ^ 2) ∂gffLaw D 0 = ENNReal.ofReal (‖rz φ - e‖ ^ 2) := by
  have h0 : MemLp (fun h : Fld D => h φ - Iso hD hne e h) 2 (gffLaw D 0) := (memLp_ev hD φ).sub (Lp.memLp _)
  rw [← ofReal_integral_eq_lintegral_ofReal h0.integrable_sq (.of_forall fun _ => sq_nonneg _), ← (Iso hD hne).norm_map,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (Iso hD hne (rz φ)) (Iso hD hne e), iso_rz hD hne φ] with h h1 h2
  rw [h1, Pi.sub_apply, h2, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem exists_X {m : ℕ} {e : Fin m → EH D} {ψ : ℕ → Fin m → Test D} (hψ : ∀ j i, ‖rz (ψ j i) - e i‖ ≤ (1 / 2 : ℝ) ^ j) :
    ∃ X : Fld D → EuclideanSpace ℝ (Fin m), Measurable X ∧ (∀ h y, Tendsto (fun j => ev (ψ j) h) atTop (𝓝 y) → X h = y) ∧
      ∀ᵐ h ∂gffLaw D 0, Tendsto (fun j => ev (ψ j) h) atTop (𝓝 (X h)) ∧ ∀ i, X h i = Iso hD hne (e i) h := by
  let X : Fld D → EuclideanSpace ℝ (Fin m) := fun h => WithLp.toLp 2 fun i => limUnder atTop fun j => h (ψ j i)
  have h1 : ∀ i, ∀ᵐ h ∂gffLaw D 0, Tendsto (fun j => h (ψ j i)) atTop (𝓝 (Iso hD hne (e i) h)) := by
    intro i
    have hm : ∀ j, AEMeasurable (fun h : Fld D => ENNReal.ofReal ((h (ψ j i) - Iso hD hne (e i) h) ^ 2)) (gffLaw D 0) := fun j =>
      ((((N25_2.measurable_eval _).aemeasurable.sub (Lp.aestronglyMeasurable _).aemeasurable)).pow_const 2).ennreal_ofReal
    have h2 : ∫⁻ h : Fld D, ∑' j, ENNReal.ofReal ((h (ψ j i) - Iso hD hne (e i) h) ^ 2) ∂gffLaw D 0 ≠ ∞ := by
      rw [lintegral_tsum hm]
      simp only [err_sq]
      have h3 : ∀ j, ENNReal.ofReal (‖rz (ψ j i) - e i‖ ^ 2) ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ j) := fun j => by
        refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) (hψ j i) 2).trans (le_of_eq ?_))
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h3)
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_ofReal_ne_top
    filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) h2] with h hh
    have h4 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hh.ne
    have h5 : Tendsto (fun j => (h (ψ j i) - Iso hD hne (e i) h) ^ 2) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h4
      refine this.congr fun j => ?_
      exact ENNReal.toReal_ofReal (sq_nonneg _)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h6 := h5.sqrt
    rw [Real.sqrt_zero] at h6
    exact h6.congr fun j => Real.sqrt_sq_eq_abs _
  refine ⟨X, ?_, fun h y hy => ?_, ?_⟩
  · refine (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp (measurable_pi_iff.2 fun i => ?_)
    exact (StronglyMeasurable.limUnder fun j => (N25_2.measurable_eval (ψ j i)).stronglyMeasurable).measurable
  · refine PiLp.ext fun i => ?_
    exact (((PiLp.continuous_apply 2 _ i).tendsto _).comp hy).limUnder_eq
  · filter_upwards [ae_all_iff.2 h1] with h hh
    have h2 : ∀ i, X h i = Iso hD hne (e i) h := fun i => (hh i).limUnder_eq
    refine ⟨?_, h2⟩
    refine ((PiLp.continuous_toLp 2 _).tendsto (WithLp.ofLp (X h))).comp (tendsto_pi_nhds.2 fun i => ?_)
    have h3 := hh i
    rw [← h2 i] at h3
    exact h3

theorem X_law {m : ℕ} {e : Fin m → EH D} (he : Orthonormal ℝ e) {X : Fld D → EuclideanSpace ℝ (Fin m)} (hX : Measurable X)
    (h : ∀ᵐ h ∂gffLaw D 0, ∀ i, X h i = Iso hD hne (e i) h) : (gffLaw D 0).map X = stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  have hp := prob_zero hD
  have hp' : IsProbabilityMeasure ((gffLaw D 0).map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_stdGaussian, charFun_apply, integral_map hX.aemeasurable (by fun_prop)]
  have h1 : ∫ h, cis (Iso hD hne (∑ i, t i • e i) h) ∂gffLaw D 0 = charGaussian 0 (‖t‖ ^ 2) := by
    rw [iso_char, orth_norm he, EuclideanSpace.real_norm_sq_eq]
  refine Eq.trans ?_ (h1.trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [h, iso_sum hD hne e t Finset.univ] with x hx h2
    rw [h2]
    unfold cis
    congr 3
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hx]; exact rfl
  · unfold charGaussian
    push_cast
    congr 1
    ring

end IGBlueprint.Lib.N39_3Fin
