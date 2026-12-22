import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1FinDirLaw
import IGBlueprint.Lib.N76_1FinFreeWin

/-!
# Node 76.1: the increments of the free-field circle averages

`free_law`: they form a centered Gaussian process with the covariance `jj` and its reflected companion.
`jj_translate`, `conj_int_zero`, `conj_int_real`: the reflected part vanishes for circles inside the
half-plane and doubles for circles centered on the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric QuantumZipper
open scoped ENNReal NNReal Classical ComplexConjugate

namespace IGBlueprint.Lib.N76_1Fin

open N76_1FreeTransferArea

/-- The potential together with its reflection. -/
def cc (w : ℂ) (s S : ℝ) (v : ℂ) : ℝ := concPot w s S v + concPot w s S (conj v)

theorem continuous_cc (w : ℂ) {s S : ℝ} (hs : 0 < s) (hS : 0 < S) : Continuous (cc w s S) :=
  (continuous_concPot w hs hS).add ((continuous_concPot w hs hS).comp Complex.continuous_conj)

theorem cc_foldH (w : ℂ) (s S : ℝ) (v : ℂ) : cc w s S (foldH v) = cc w s S v := by
  unfold foldH cc
  split_ifs
  · rfl
  · rw [Complex.conj_conj, add_comm]

theorem inner_neumann (w x : ℂ) {s S : ℝ} (hs : 0 < s) (hS : 0 < S) :
    ∫ y, neumannH x y ∂foldedCircle w s - ∫ y, neumannH x y ∂foldedCircle w S = cc w s S x := by
  have h : ∀ ρ : ℝ, 0 < ρ → ∫ y, neumannH x y ∂foldedCircle w ρ =
      -Real.log (max ρ ‖w - x‖) - Real.log (max ρ ‖w - conj x‖) := fun ρ hρ => by
    simp_rw [neumannH_symm x]
    exact integral_neumannH_foldedCircle w x hρ
  rw [h s hs, h S hS]
  unfold cc concPot
  ring

theorem integral_cc_fold (z : ℂ) (r : ℝ) (w : ℂ) {s S : ℝ} (hs : 0 < s) (hS : 0 < S) :
    ∫ x, cc w s S x ∂foldedCircle z r = ∫ v, cc w s S v ∂circleUnif z r := by
  unfold foldedCircle
  rw [integral_map measurable_foldH.aemeasurable (continuous_cc w hs hS).aestronglyMeasurable]
  simp_rw [cc_foldH]

theorem integrable_inner (z w : ℂ) (r : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => ∫ y, neumannH x y ∂foldedCircle w s) (foldedCircle z r) := by
  have h : (fun x => ∫ y, neumannH x y ∂foldedCircle w s) =
      fun x => -Real.log (max s ‖w - x‖) - Real.log (max s ‖w - conj x‖) := by
    funext x
    simp_rw [neumannH_symm x]
    exact integral_neumannH_foldedCircle w x hs
  have hc : Continuous fun x : ℂ => -Real.log (max s ‖w - x‖) - Real.log (max s ‖w - conj x‖) := by
    refine Continuous.sub (Continuous.neg ?_) ?_
    · exact (continuous_const.max (by fun_prop)).log fun x => (hs.trans_le (le_max_left _ _)).ne'
    · refine (continuous_const.max ?_).log fun x => (hs.trans_le (le_max_left _ _)).ne'
      exact (continuous_const.sub Complex.continuous_conj).norm
  rw [h]
  unfold foldedCircle
  rw [integrable_map_measure hc.aestronglyMeasurable measurable_foldH.aemeasurable]
  exact integrable_circleUnif (hc.comp CircleFubini.continuous_foldH') z r

theorem kernelCov2_fold (z w : ℂ) (r R : ℝ) {s S : ℝ} (hs : 0 < s) (hS : 0 < S) :
    kernelCov2 neumannH (foldedCircle z r, foldedCircle z R) (foldedCircle w s, foldedCircle w S) =
      ∫ v, cc w s S v ∂circleUnif z r - ∫ v, cc w s S v ∂circleUnif z R := by
  have h : ∀ ρ : ℝ, kernelCov neumannH (foldedCircle z ρ) (foldedCircle w s) -
      kernelCov neumannH (foldedCircle z ρ) (foldedCircle w S) = ∫ v, cc w s S v ∂circleUnif z ρ := by
    intro ρ
    unfold kernelCov
    rw [← integral_sub (integrable_inner z w ρ hs) (integrable_inner z w ρ hS),
      ← integral_cc_fold z ρ w hs hS]
    exact integral_congr_ae (ae_of_all _ fun x => inner_neumann w x hs hS)
  unfold kernelCov2
  rw [← h r, ← h R]
  ring

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → FieldSample}

/-- The increments of the free-field circle averages. -/
theorem free_law (hX : IsFreeGFFModConstH X P) {T : Type} {x : T → ℂ} {s S : T → ℝ}
    (hx : ∀ t, x t ∈ Hbar) (hs : ∀ t, 0 < s t) (hS : ∀ t, 0 < S t) :
    let A := fun (t : T) (ω : Ω) => evalReg (X ω) (foldedCircle (x t) (s t)) -
      evalReg (X ω) (foldedCircle (x t) (S t))
    (∀ t, Measurable (A t)) ∧ IsGaussianProcess A P ∧ (∀ t, ∫ ω, A t ω ∂P = 0) ∧
      ∀ t t', cov[A t, A t'; P] = ∫ v, cc (x t') (s t') (S t') v ∂circleUnif (x t) (s t) -
        ∫ v, cc (x t') (s t') (S t') v ∂circleUnif (x t) (S t) := by
  intro A
  have hXm : Measurable X := measurable_pi_iff.2 hX.measurable_coord
  have hA : ∀ t, Measurable (A t) := fun t =>
    ((measurable_evalReg _).comp hXm).sub ((measurable_evalReg _).comp hXm)
  have h1 : ∀ t, IsAdmissibleH (foldedCircle (x t) (s t)) := fun t =>
    isAdmissibleH_foldedCircle (hx t) (hs t)
  have h2 : ∀ t, IsAdmissibleH (foldedCircle (x t) (S t)) := fun t =>
    isAdmissibleH_foldedCircle (hx t) (hS t)
  have h3 : ∀ t, foldedCircle (x t) (s t) univ = foldedCircle (x t) (S t) univ := fun t => by
    rw [measure_univ, measure_univ]
  let A' (t : T) (ω : Ω) : ℝ := X ω (foldedCircle (x t) (s t)) - X ω (foldedCircle (x t) (S t))
  have he : ∀ t, A' t =ᵐ[P] A t := fun t => by
    filter_upwards [AllOffsets.ae_evalReg_fc_eq hX (hx t) (hs t),
      AllOffsets.ae_evalReg_fc_eq hX (hx t) (hS t)] with ω a b
    simp only [A, A', a, b]
  have hG : IsGaussianProcess A' P := hX.gaussian.comp_right fun t =>
    ⟨(foldedCircle (x t) (s t), foldedCircle (x t) (S t)), h1 t, h2 t, h3 t⟩
  refine ⟨hA, hG.congr he, fun t => ?_, fun t t' => ?_⟩
  · rw [← integral_congr_ae (he t)]
    exact hX.centered _ _ (h1 t) (h2 t) (h3 t)
  · have hc : cov[A t, A t'; P] = cov[A' t, A' t'; P] := by
      unfold covariance
      rw [← integral_congr_ae (he t), ← integral_congr_ae (he t')]
      refine integral_congr_ae ?_
      filter_upwards [he t, he t'] with ω a b
      simp only [a, b]
    rw [hc, ← kernelCov2_fold (x t) (x t') (s t) (S t) (hs t') (hS t')]
    exact hX.covariance_eq (foldedCircle (x t) (s t), foldedCircle (x t) (S t))
      (foldedCircle (x t') (s t'), foldedCircle (x t') (S t')) (h1 t) (h2 t) (h3 t) (h1 t') (h2 t')
      (h3 t')

/-! ### The reflected part -/

theorem integral_cc_real (x : ℝ) (r : ℝ) (z : ℂ) {s S : ℝ} :
    ∫ v, cc (x : ℂ) s S v ∂circleUnif z r = 2 * ∫ v, concPot (x : ℂ) s S v ∂circleUnif z r := by
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have h : ‖(x : ℂ) - conj v‖ = ‖(x : ℂ) - v‖ := by
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj, Complex.conj_ofReal]
  simp only [cc, concPot, h]
  ring

theorem integral_cc_high {z w : ℂ} {r s S : ℝ} (hr : 0 < r) (hsS : s ≤ S) (hz : r ≤ z.im)
    (hw : S ≤ w.im) : ∫ v, cc w s S v ∂circleUnif z r = ∫ v, concPot w s S v ∂circleUnif z r := by
  refine integral_congr_ae ?_
  filter_upwards [ae_circleUnif_norm_sub z hr] with v hv
  have h1 : 0 ≤ v.im := by
    have := Complex.abs_im_le_norm (v - z)
    rw [hv, Complex.sub_im] at this
    linarith [(abs_le.1 this).1]
  have h2 : S ≤ ‖w - conj v‖ := by
    have := Complex.abs_im_le_norm (w - conj v)
    rw [Complex.sub_im, Complex.conj_im] at this
    linarith [le_abs_self (w.im - -v.im)]
  simp only [cc, concPot_eq_zero_of_le hsS w (conj v) h2, add_zero]

theorem jj_translate (z w c : ℂ) (r R s S : ℝ) (hs : 0 < s) (hS : 0 < S) :
    jj (z + c) r R (w + c) s S = jj z r R w s S := by
  have h : ∀ ρ : ℝ, ∫ v, concPot (w + c) s S v ∂circleUnif (z + c) ρ =
      ∫ v, concPot w s S v ∂circleUnif z ρ := by
    intro ρ
    rw [circleUnif_add_right, integral_map (by fun_prop)
      (continuous_concPot (w + c) hs hS).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [concPot, add_sub_add_right_eq_sub]
  unfold jj
  rw [h, h]

end IGBlueprint.Lib.N76_1Fin
