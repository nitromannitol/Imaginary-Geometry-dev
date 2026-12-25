import MoT.POIHDef

/-!
# part A: from the characteristic function to independence and Poisson laws
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.POIH

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
  {r : ι → ℝ≥0} {X : ι → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem IsPC.congr {Y : ι → Ω → ℝ} (h : IsPC r X P) (hY : ∀ i, X i =ᵐ[P] Y i) : IsPC r Y P := by
  intro θ
  rw [← h θ]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 hY] with ω hω
  simp only [hω]

omit [IsProbabilityMeasure P] in
theorem IsPC.charFun_map (h : IsPC r X P) (hX : ∀ i, AEMeasurable (X i) P) (i : ι) (t : ℝ) :
    charFun (P.map (X i)) t = Complex.exp ((r i : ℂ) * (Complex.exp (t * Complex.I) - 1)) := by
  classical
  have := h (Pi.single i t)
  have e1 : ∀ ω, ∑ j, ((Pi.single i t : ι → ℝ) j * X j ω : ℝ) * Complex.I = t * X i ω * Complex.I := by
    intro ω
    rw [Finset.sum_eq_single i] <;> simp +contextual
  have e2 : ∑ j, (r j : ℂ) * (Complex.exp ((Pi.single i t : ι → ℝ) j * Complex.I) - 1) =
      (r i : ℂ) * (Complex.exp (t * Complex.I) - 1) := by
    rw [Finset.sum_eq_single i] <;> simp +contextual
  simp_rw [e1] at this
  rw [e2] at this
  rw [charFun_apply_real, integral_map (hX i) (by fun_prop), this]

theorem IsPC.hasLaw (h : IsPC r X P) (hX : ∀ i, AEMeasurable (X i) P) (i : ι) :
    HasLaw (X i) ((poissonMeasure (r i)).map (fun k : ℕ => (k : ℝ))) P := by
  refine ⟨hX i, ?_⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [h.charFun_map hX, charFun_map_cast_poissonMeasure]

theorem IsPC.iIndepFun (h : IsPC r X P) (hX : ∀ i, AEMeasurable (X i) P) : iIndepFun X P := by
  rw [iIndepFun_iff_charFun_pi hX]
  intro t
  simp_rw [h.charFun_map hX]
  rw [← Complex.exp_sum, ← h (fun i => t i), charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp [PiLp.inner_apply, Finset.sum_mul]

/-- Conversely, independent Poisson variables have this characteristic function. -/
theorem isPC_of_indep (hX : ∀ i, HasLaw (X i) ((poissonMeasure (r i)).map (fun k : ℕ => (k : ℝ))) P)
    (hi : ProbabilityTheory.iIndepFun X P) : IsPC r X P := by
  intro θ
  have h1 := (iIndepFun_iff_charFun_pi fun i => (hX i).aemeasurable).1 hi (WithLp.toLp 2 θ)
  rw [charFun_apply, integral_map
    (by have := fun i => (hX i).aemeasurable
        fun_prop) (by fun_prop)] at h1
  simp only [(hX _).map_eq, charFun_map_cast_poissonMeasure] at h1
  rw [Complex.exp_sum, ← h1]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp [PiLp.inner_apply, Finset.sum_mul]

theorem IsPC.measure_zero (h : IsPC r X P) (hX : ∀ i, AEMeasurable (X i) P) (i : ι) :
    P.real {ω | X i ω = 0} = Real.exp (-r i) := by
  have h1 := (h.hasLaw hX i).map_eq
  have h2 : (P.map (X i)) {0} = ENNReal.ofReal (Real.exp (-r i)) := by
    rw [h1, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    have : (fun k : ℕ => (k : ℝ)) ⁻¹' {0} = {0} := by ext; simp
    rw [this, poissonMeasure_singleton]; simp
  rw [Measure.map_apply_of_aemeasurable (hX i) (measurableSet_singleton _)] at h2
  change (P (X i ⁻¹' {0})).toReal = _
  rw [h2, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- The mean of a Poisson variable. -/
theorem lintegral_poisson (a : ℝ≥0) : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂(poissonMeasure a) = a := by
  rw [lintegral_countable']
  simp only [poissonMeasure_singleton]
  have h0 : HasSum (fun n : ℕ => (n : ℝ) * (Real.exp (-a) * a ^ n / (n.factorial : ℝ))) a := by
    rw [← hasSum_nat_add_iff' 1]
    have h1 := (hasSum_one_poissonMeasure a).mul_left (a : ℝ)
    simp only [mul_one] at h1
    have e : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (Real.exp (-a) * a ^ (n + 1) / ((n + 1).factorial : ℝ))) =
        fun n : ℕ => (a : ℝ) * (Real.exp (-a) * a ^ n / (n.factorial : ℝ)) := by
      funext n
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [e]
    simpa using h1
  have h2 : ∀ n : ℕ, (n : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-a) * a ^ n / (n.factorial : ℝ)) =
      ENNReal.ofReal ((n : ℝ) * (Real.exp (-a) * a ^ n / (n.factorial : ℝ))) := by
    intro n
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  simp_rw [h2]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h0.summable, h0.tsum_eq, ENNReal.ofReal_coe_nnreal]

end MoT.POIH
