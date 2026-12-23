import InteractingSLE.Spec.Exist.Param12LimitGiry
import InteractingSLE.GFF.PushforwardLaw

/-!
# Node 79.1, `LawCode`: laws on a countable product read from their characters

A family of probability laws on `ι → ℝ` (`ι` countable) is almost everywhere measurable as soon as the characters of the rational
combinations of the coordinates are.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N79_1Lwc

/-- The character of the combination `∑ q i • x i` of the coordinates in `s`. -/
def chr {ι : Type} (c : Σ s : Finset ι, (s → ℚ)) (x : ι → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((∑ i : c.1, (c.2 i : ℝ) * x i : ℝ) : ℂ))

theorem continuous_chr {ι : Type} (c : Σ s : Finset ι, (s → ℚ)) : Continuous (chr c) := by
  unfold chr
  fun_prop

/-- Two finite measures with the same characters agree. -/
theorem ext_of_chr {ι : Type} {μ ν : Measure (ι → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ c, ∫ x, chr c x ∂μ = ∫ x, chr c x ∂ν) : μ = ν := by
  classical
  have huniv : μ univ = ν univ := by
    have h0 := h ⟨∅, fun _ => 0⟩
    simp only [chr, Finset.univ_eq_empty, Finset.sum_empty, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, integral_const, Complex.real_smul, mul_one] at h0
    have h0' : μ.real univ = ν.real univ := by exact_mod_cast h0
    rw [Measure.real, Measure.real] at h0'
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h0'
  refine ext_of_generate_finite (measurableCylinders fun _ : ι => ℝ) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders ?_ huniv
  intro C hC
  rw [mem_measurableCylinders] at hC
  obtain ⟨s, Sx, hSx, rfl⟩ := hC
  set pr : (ι → ℝ) → EuclideanSpace ℝ s := fun x => WithLp.toLp 2 (fun i : s => x i) with hprdef
  have hpr : Measurable pr := (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.2 fun i => measurable_pi_apply _)
  have hmS : MeasurableSet {y : EuclideanSpace ℝ s | y.ofLp ∈ Sx} := (WithLp.measurable_ofLp 2 _) hSx
  have hset : cylinder s Sx = pr ⁻¹' {y | y.ofLp ∈ Sx} := by
    ext T
    rfl
  have hrat : ∀ q : s → ℚ, charFun (μ.map pr) (WithLp.toLp 2 fun i => (q i : ℝ)) =
      charFun (ν.map pr) (WithLp.toLp 2 fun i => (q i : ℝ)) := by
    intro q
    rw [charFun_apply, charFun_apply, integral_map hpr.aemeasurable (by fun_prop),
      integral_map hpr.aemeasurable (by fun_prop)]
    have e : ∀ x : ι → ℝ, Complex.exp ((inner ℝ (pr x) (WithLp.toLp 2 fun i : s => (q i : ℝ)) : ℝ) * Complex.I) =
        chr ⟨s, q⟩ x := by
      intro x
      unfold chr
      rw [mul_comm, PiLp.inner_apply]
      rfl
    simp only [e]
    exact h ⟨s, q⟩
  have hdense : DenseRange fun q : s → ℚ => (WithLp.toLp 2 fun i => (q i : ℝ) : EuclideanSpace ℝ s) := by
    have h1 : DenseRange (Pi.map fun (_ : s) (r : ℚ) => (r : ℝ)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    exact (WithLp.toLp_surjective 2).denseRange.comp h1 (PiLp.continuous_toLp 2 _)
  have hchar : charFun (μ.map pr) = charFun (ν.map pr) :=
    continuous_charFun.ext_on hdense continuous_charFun (by rintro _ ⟨q, rfl⟩; exact hrat q)
  rw [hset, ← Measure.map_apply hpr hmS, ← Measure.map_apply hpr hmS, Measure.ext_of_charFun hchar]

/-- **Laws read from their characters.** -/
theorem aemeasurable_law {α ι : Type} [MeasurableSpace α] [Countable ι] {μ : Measure α} {ν : α → Measure (ι → ℝ)}
    (hp : ∀ᵐ a ∂μ, IsProbabilityMeasure (ν a)) (h : ∀ c, AEMeasurable (fun a => ∫ x, chr c x ∂ν a) μ) :
    AEMeasurable ν μ := by
  classical
  have : Nonempty (ι → ℝ) := ⟨fun _ => 0⟩
  have : StandardBorelSpace (ProbabilityMeasure (ι → ℝ)) :=
    InteractingSLE.Exist.Param12.ProbabilityMeasure.standardBorelSpace
  let Θ : ProbabilityMeasure (ι → ℝ) → (Σ s : Finset ι, (s → ℚ)) → ℂ := fun ν c => ∫ x, chr c x ∂(ν : Measure (ι → ℝ))
  have hΘ : Measurable Θ := measurable_pi_iff.2 fun c => by
    let κ : Kernel (ProbabilityMeasure (ι → ℝ)) (ι → ℝ) := ⟨fun ν => (ν : Measure (ι → ℝ)), measurable_subtype_coe⟩
    exact ((continuous_chr c).stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hinj : Function.Injective Θ := fun ν₁ ν₂ e => Subtype.ext (by
    have := ν₁.2
    have := ν₂.2
    exact ext_of_chr fun c => congrFun e c)
  have hemb : MeasurableEmbedding Θ := hΘ.measurableEmbedding hinj
  let G : ((Σ s : Finset ι, (s → ℚ)) → ℂ) → Measure (ι → ℝ) :=
    Function.extend Θ (fun ν => (ν : Measure (ι → ℝ))) fun _ => 0
  have hG : Measurable G := hemb.measurable_extend measurable_subtype_coe measurable_const
  have hτ : AEMeasurable (fun a c => ∫ x, chr c x ∂ν a) μ := aemeasurable_pi_iff.2 h
  refine (hG.comp_aemeasurable hτ).congr ?_
  filter_upwards [hp] with a ha
  show G (Θ ⟨ν a, ha⟩) = ν a
  exact hinj.extend_apply (fun ν : ProbabilityMeasure (ι → ℝ) => (ν : Measure (ι → ℝ))) (fun _ => 0) ⟨ν a, ha⟩

end IGBlueprint.Lib.N79_1Lwc
