import IGBlueprint.Lib.N25_2Plane

/-!
# Node 25.2, (R5): tools for clause two

* `tv_shift_zb`: the Cameron–Martin shift of a zero-boundary field by `f` moves its law by at most
  `√(exp E(f) − 1)` in variation, `E(f)` the Dirichlet energy (the tilt density `D` has
  `∫ D = 1` and `∫ D² = exp E(f)`; then `∫ |D − 1| ≤ (∫ (D − 1)²)^{1/2}`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N25_2

open IGBlueprint LQGMetric InteractingSLE.GFF QuantumZipper.CameronMartin

variable {W : Window}

/-- `∫ |g| ≤ (∫ g²)^{1/2}` on a probability space. -/
theorem integral_abs_le_sqrt {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : MemLp g 2 P) :
    ∫ ω, |g ω| ∂P ≤ Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have ha : MemLp (fun ω => |g ω|) 2 P := hg.abs
  have hv := variance_nonneg (fun ω => |g ω|) P
  rw [variance_eq_sub ha] at hv
  have e : P[(fun ω => |g ω|) ^ 2] = ∫ ω, g ω ^ 2 ∂P := by
    congr 1
    funext ω
    simp [sq_abs]
  rw [e] at hv
  apply Real.le_sqrt_of_sq_le
  have : (∫ ω, |g ω| ∂P) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂P := by linarith
  exact this

/-- **Variation of a Cameron–Martin shift.** -/
theorem tv_shift_zb (hadm : ZBAdmissible W) (hne : (points W).Nonempty)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Fld W}
    (hh : IsZeroBoundaryGFF W h P) (f : MarkovZB.zsSub (W : Set ℂ)) :
    tv ((P.map h).map (· + regular W f.1)) (P.map h) ≤
      Real.sqrt (Real.exp (QuantumZipper.dirichletEnergyOn (W : Set ℂ) f.1) - 1) := by
  set X : Test W → Ω → ℝ := fun φ ω => h ω φ with hXdef
  have hX : IsZBGFFProcess W X P := hh.process
  have hloc : LocallyIntegrableOn f.1 (points W) :=
    f.2.1.continuous.locallyIntegrable.locallyIntegrableOn _
  have hadd := measurable_add_fld (regular W f.1)
  have hpath : Measurable fun ω (j : Test W) => X j ω := measurable_ev.comp hh.measurable
  have L1 : ((P.map h).map (· + regular W f.1)).map ev =
      P.map (fun ω j => X j ω + ∫ x, f.1 x * j x) := by
    rw [Measure.map_map measurable_ev hadd, Measure.map_map (measurable_ev.comp hadd)
      hh.measurable]
    congr 1
    funext ω j
    show (h ω + regular W f.1) j = h ω j + ∫ x, f.1 x * j x
    rw [show (h ω + regular W f.1) j = h ω j + regular W f.1 j from rfl, regular_apply hloc]
  have L2 : (P.map h).map ev = P.map (fun ω j => X j ω) := by
    rw [Measure.map_map measurable_ev hh.measurable]
    rfl
  have hcm := MQ.map_tiltMeasure_cmSigma hadm hne hX f
  set σ := MQ.cmSigma f
  set D := tiltDensity X P σ with hD
  have hDm : Measurable D := measurable_tiltDensity hX.gaussian hX.measurable σ
  obtain ⟨hDi, hD1⟩ := tiltDensity_integral hX.gaussian hX.measurable hX.centered σ
  obtain ⟨hD2i, hD2⟩ := integral_tiltDensity_sq hX.gaussian hX.measurable hX.centered σ
  have hv : covNorm X P σ = QuantumZipper.dirichletEnergyOn (W : Set ℂ) f.1 :=
    MQ.covNorm_cmSigma hadm hX f
  have hD0 : ∀ ω, 0 ≤ D ω := fun ω => (Real.exp_pos _).le
  have hDL2 : MemLp D 2 P := (memLp_two_iff_integrable_sq hDm.aestronglyMeasurable).2 hD2i
  have hg : MemLp (fun ω => D ω - 1) 2 P := hDL2.sub (memLp_const 1)
  have hsq : ∫ ω, (D ω - 1) ^ 2 ∂P = Real.exp (covNorm X P σ) - 1 := by
    have e : (fun ω => (D ω - 1) ^ 2) = fun ω => D ω ^ 2 - 2 * D ω + 1 := by
      funext ω; ring
    have i1 : Integrable (fun ω => D ω ^ 2 - 2 * D ω) P := hD2i.sub (hDi.const_mul 2)
    rw [e, integral_add i1 (integrable_const 1), integral_sub hD2i (hDi.const_mul 2),
      integral_const_mul, hD2, hD1]
    have h1 : ∫ _ : Ω, (1 : ℝ) ∂P = 1 := by simp
    rw [h1]
    ring
  have hbound : ∫ ω, |D ω - 1| ∂P ≤
      Real.sqrt (Real.exp (QuantumZipper.dirichletEnergyOn (W : Set ℂ) f.1) - 1) := by
    rw [← hv, ← hsq]
    exact integral_abs_le_sqrt hg
  haveI : IsProbabilityMeasure (P.map h) :=
    (Measure.isProbabilityMeasure_map_iff hh.measurable.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure ((P.map h).map (· + regular W f.1)) :=
    (Measure.isProbabilityMeasure_map_iff hadd.aemeasurable).2 inferInstance
  refine tv_le fun A hA => ?_
  rcases hA with ⟨B, hB, rfl⟩
  set S := (fun ω (j : Test W) => X j ω) ⁻¹' B with hSdef
  have hS : MeasurableSet S := hpath hB
  have h1 : ((P.map h).map (· + regular W f.1)) (ev ⁻¹' B) =
      ∫⁻ ω in S, ENNReal.ofReal (D ω) ∂P := by
    rw [← Measure.map_apply measurable_ev hB, L1, ← hcm, Measure.map_apply hpath hB]
    unfold tiltMeasure
    rw [withDensity_apply _ hS]
    rfl
  have h2 : (P.map h) (ev ⁻¹' B) = P S := by
    rw [← Measure.map_apply measurable_ev hB, L2, Measure.map_apply hpath hB]
  have h1' : (((P.map h).map (· + regular W f.1)) (ev ⁻¹' B)).toReal = ∫ ω in S, D ω ∂P := by
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hDi.integrableOn
      (Filter.Eventually.of_forall hD0)]
    exact ENNReal.toReal_ofReal (setIntegral_nonneg hS fun ω _ => hD0 ω)
  have h2' : ((P.map h) (ev ⁻¹' B)).toReal = ∫ ω in S, (1 : ℝ) ∂P := by
    rw [h2, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  show |(((P.map h).map (· + regular W f.1)) (ev ⁻¹' B)).toReal -
    ((P.map h) (ev ⁻¹' B)).toReal| ≤ _
  rw [h1', h2', ← integral_sub hDi.integrableOn (integrable_const _).integrableOn]
  refine (abs_integral_le_integral_abs).trans ?_
  refine le_trans ?_ hbound
  exact setIntegral_le_integral (hg.integrable one_le_two).abs
    (Filter.Eventually.of_forall fun ω => abs_nonneg _)

end IGBlueprint.Lib.N25_2
