import MoT.S10Ca
import MoT.S10Bridge

/-!
# S10, comparison, part c: translation and scale

`eta s t` = law with density the edge test; it is an affine image of `eta 0 0`. Hence its energy is
`2 s + K₀`, and the balayage at `t` is the translate of the balayage at `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open QuantumZipper (IsAdmissibleH Hbar neumannH kernelCov foldedCircle neumannH_symm)
open QuantumZipper.K3 (bal pBound halfDiscPoisson)
open scoped NNReal ENNReal Real

namespace MoT.S10

/-- The law with density the edge test at `t`, scale `e^{-s}`. -/
def eta (s t : ℝ) : Measure ℂ := dens (edT s t)

theorem eta_adm (s t : ℝ) : IsAdmissibleH (eta s t) := adm_dens _

theorem eta_eq (s t : ℝ) : eta s t = (dens edgeBump).map fun z : ℂ => Real.exp (-s) • z + (t : ℂ) := by
  have hm : Measurable fun z : ℂ => Real.exp (-s) • z + (t : ℂ) := by fun_prop
  have he : Real.exp (-s) ≠ 0 := (Real.exp_pos _).ne'
  set g : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal (edgeBump ((Real.exp s : ℂ) * (w - t))) with hg
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp
    (edgeBump_smooth.continuous.measurable.comp (by fun_prop))
  have h1 : (volume : Measure ℂ).map (fun z : ℂ => Real.exp (-s) • z + (t : ℂ)) =
      ENNReal.ofReal (Real.exp s ^ 2) • volume := by
    have e : (fun z : ℂ => Real.exp (-s) • z + (t : ℂ)) = (fun z => z + (t : ℂ)) ∘ fun z => Real.exp (-s) • z := rfl
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul _ he, Measure.map_smul,
      map_add_right_eq_self]
    · congr 2
      rw [Complex.finrank_real_complex, abs_of_pos (by positivity), Real.exp_neg, inv_pow, inv_inv]
    · fun_prop
  have h2 : ∀ z : ℂ, g (Real.exp (-s) • z + (t : ℂ)) = ENNReal.ofReal (edgeBump z) := by
    intro z
    simp only [hg]
    congr 2
    have hec : (Real.exp s : ℂ) * (Real.exp (-s) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    rw [Complex.real_smul, add_sub_cancel_right, ← mul_assoc, hec, one_mul]
  ext A hA
  rw [Measure.map_apply hm hA, dens, withDensity_apply _ (hm hA)]
  simp_rw [← h2]
  rw [← setLIntegral_map hA hgm hm, h1, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ hgm, eta, dens, withDensity_apply _ hA]
  refine lintegral_congr fun w => ?_
  rw [edT_coe, atScale, ENNReal.ofReal_mul (sq_nonneg _)]

theorem eta_prob (s t : ℝ) : IsProbabilityMeasure (eta s t) := by
  refine ⟨?_⟩
  rw [eta_eq, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, dens,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ edgeBump_nonneg), edgeBump_integral, ENNReal.ofReal_one]
  by_contra h
  have := edgeBump_integral
  rw [integral_undef h] at this
  exact zero_ne_one this

theorem eta_supp (s t : ℝ) : eta s t (closedBall (t : ℂ) (3 / 4 * Real.exp (-s)))ᶜ = 0 := by
  rw [eta, dens, withDensity_apply _ isClosed_closedBall.measurableSet.compl]
  refine (setLIntegral_congr_fun isClosed_closedBall.measurableSet.compl (g := fun _ => 0) fun y hy => ?_).trans
    (by simp)
  have : y ∉ edK s t := fun h => hy (mem_closedBall_iff_norm.2 (edK_norm h))
  show ENNReal.ofReal (edT s t y) = 0
  rw [edT_coe, atScale_off this, ENNReal.ofReal_zero]

/-- The energy at scale one. -/
def K0 : ℝ := kernelCov neumannH (eta 0 0) (eta 0 0)

theorem cov_map {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {T : ℂ → ℂ} (hT : Measurable T) :
    kernelCov neumannH (μ.map T) (ν.map T) = ∫ x, ∫ y, neumannH (T x) (T y) ∂ν ∂μ := by
  have hN := QuantumZipper.measurable_neumannH
  unfold kernelCov
  have h1 : ∀ x, ∫ y, neumannH x y ∂(ν.map T) = ∫ y, neumannH x (T y) ∂ν := fun x =>
    integral_map hT.aemeasurable (hN.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  simp_rw [h1]
  refine integral_map hT.aemeasurable ?_
  have h2 : StronglyMeasurable (Function.uncurry fun (x y : ℂ) => neumannH x (T y)) :=
    (hN.comp (measurable_fst.prodMk (hT.comp measurable_snd))).stronglyMeasurable
  exact h2.integral_prod_right.aestronglyMeasurable

theorem neu_affine {ε t : ℝ} (hε : 0 < ε) {x y : ℂ} (h1 : x ≠ y) (h2 : x ≠ (starRingEnd ℂ) y) :
    neumannH (ε • x + (t : ℂ)) (ε • y + (t : ℂ)) = neumannH x y - 2 * Real.log ε := by
  unfold neumannH
  have e1 : ε • x + (t : ℂ) - (ε • y + (t : ℂ)) = ε • (x - y) := by rw [smul_sub]; ring
  have e2 : ε • x + (t : ℂ) - (starRingEnd ℂ) (ε • y + (t : ℂ)) = ε • (x - (starRingEnd ℂ) y) := by
    simp only [Complex.real_smul, map_add, map_mul, Complex.conj_ofReal]; ring
  rw [e1, e2, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hε,
    Real.log_mul hε.ne' (norm_ne_zero_iff.2 (sub_ne_zero.2 h1)),
    Real.log_mul hε.ne' (norm_ne_zero_iff.2 (sub_ne_zero.2 h2))]
  ring

/-- **The energy of the edge average.** -/
theorem eta_energy (s t : ℝ) : kernelCov neumannH (eta s t) (eta s t) = 2 * s + K0 := by
  have e0 : dens edgeBump = eta 0 0 := by
    rw [eta_eq]
    have : (fun z : ℂ => Real.exp (-0) • z + ((0 : ℝ) : ℂ)) = id := by funext z; simp
    rw [this, Measure.map_id]
  have hp := eta_prob 0 0
  have ha := eta_adm 0 0
  rw [eta_eq s t, e0, cov_map (by fun_prop)]
  have hi := QuantumZipper.integrable_neumannH_prod ha ha
  have : ∀ᵐ x ∂eta 0 0, ∫ y, neumannH (Real.exp (-s) • x + (t : ℂ)) (Real.exp (-s) • y + (t : ℂ)) ∂eta 0 0 =
      ∫ y, neumannH x y ∂eta 0 0 + 2 * s := by
    filter_upwards [hi.prod_right_ae] with x hx
    have h : ∀ᵐ y ∂eta 0 0, neumannH (Real.exp (-s) • x + (t : ℂ)) (Real.exp (-s) • y + (t : ℂ)) =
        neumannH x y + 2 * s := by
      filter_upwards [compl_mem_ae_iff.2 (QuantumZipper.noAtoms_of_isAdmissibleH ha x),
        compl_mem_ae_iff.2 (QuantumZipper.noAtoms_of_isAdmissibleH ha ((starRingEnd ℂ) x))] with y n1 n2
      rw [neu_affine (Real.exp_pos _) (fun h => n1 h.symm) fun h => n2 ?_, Real.log_exp]
      · ring
      · rw [mem_singleton_iff, h, Complex.conj_conj]
    rw [integral_congr_ae h, integral_add hx (integrable_const _)]; simp
  rw [integral_congr_ae this, integral_add hi.integral_prod_left (integrable_const _)]
  simp [K0, kernelCov]; ring

/-! ## Translations -/

theorem eta_shift (s t : ℝ) : eta s t = (eta s 0).map fun z => z + (t : ℂ) := by
  rw [eta_eq s t, eta_eq s 0, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext z; simp

theorem circ_shift (t r : ℝ) : QuantumZipper.circleUnif (t : ℂ) r =
    (QuantumZipper.circleUnif ((0 : ℝ) : ℂ) r).map fun z => z + (t : ℂ) := by
  unfold QuantumZipper.circleUnif
  rw [Measure.map_smul, Measure.map_map (by fun_prop) (measurable_circleMap _ _)]
  · congr 2; funext θ; simp [circleMap, add_comm]
  · fun_prop

theorem foldH_shift (t : ℝ) (w : ℂ) : QuantumZipper.foldH (w + (t : ℂ)) = QuantumZipper.foldH w + (t : ℂ) := by
  unfold QuantumZipper.foldH
  simp only [Complex.add_im, Complex.ofReal_im, add_zero]
  split_ifs <;> simp

theorem poisson_shift (t r : ℝ) (z : ℂ) : halfDiscPoisson t r (z + (t : ℂ)) =
    (halfDiscPoisson 0 r z).map fun w => w + (t : ℂ) := by
  have hf := QuantumZipper.measurable_foldH
  have hs : Measurable fun w : ℂ => w + (t : ℂ) := by fun_prop
  unfold halfDiscPoisson
  rw [Measure.map_map hs hf]
  have e : (fun w : ℂ => w + (t : ℂ)) ∘ QuantumZipper.foldH = QuantumZipper.foldH ∘ fun w => w + (t : ℂ) := by
    funext w; exact (foldH_shift t w).symm
  rw [e, ← Measure.map_map hf hs]
  congr 1
  have hd : Measurable fun w : ℂ => ENNReal.ofReal ((r ^ 2 - ‖z + (t : ℂ) - t‖ ^ 2) / ‖w - (z + (t : ℂ))‖ ^ 2) := by
    fun_prop
  ext A hA
  rw [Measure.map_apply hs hA, withDensity_apply _ hA, withDensity_apply _ (hs hA), circ_shift,
    setLIntegral_map hA hd hs]
  refine lintegral_congr fun w => ?_
  congr 3 <;> simp

theorem bal_shift (t r : ℝ) (μ : Measure ℂ) : bal t r (μ.map fun z => z + (t : ℂ)) =
    (bal 0 r μ).map fun z => z + (t : ℂ) := by
  have hs : Measurable fun w : ℂ => w + (t : ℂ) := by fun_prop
  ext A hA
  have hf : Measurable fun z => halfDiscPoisson t r z A :=
    (Measure.measurable_coe hA).comp (QuantumZipper.K3.measurable_halfDiscPoisson t r)
  rw [Measure.map_apply hs hA, QuantumZipper.K3.bal_apply hA, QuantumZipper.K3.bal_apply (hs hA),
    lintegral_map hf hs]
  refine lintegral_congr fun z => ?_
  rw [poisson_shift, Measure.map_apply hs hA]

/-- The balayage of the edge average. -/
def bet (s r t : ℝ) : Measure ℂ := bal t r (eta s t)

theorem bet_shift (s r t : ℝ) : bet s r t = (bet s r 0).map fun z => z + (t : ℂ) := by
  unfold bet
  rw [eta_shift s t]
  exact bal_shift t r _

theorem bet_energy (s r t : ℝ) [IsFiniteMeasure (bet s r 0)] : kernelCov neumannH (bet s r t) (bet s r t) =
    kernelCov neumannH (bet s r 0) (bet s r 0) := by
  rw [bet_shift, cov_map (by fun_prop)]
  unfold kernelCov
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
  simp [neumannH]

end MoT.S10
