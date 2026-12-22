import IGBlueprint.Lib.ExtYuLineLaw
import IGBlueprint.Lib.ExtYuFormula

/-!
# The field of the line is integrable

At time zero the formula of the line is a fixed Gaussian characteristic function, so the hypothesis of
integrability in `law_of_line` can be dropped.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (H fwdHull)
open LQGMetric (DistOn TestOn)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYu

open InteractingSLE InteractingSLE.Sec7 InteractingSLE.Sec7.PocketTraversal InteractingSLE.Sec7.Lemma71C
open InteractingSLE.Coupling InteractingSLE.Restart.DomainMarkov InteractingSLE.Restart.DomainMarkov.K2
open InteractingSLE.Restart.DomainMarkov.Aux79

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A real variable with a Gaussian characteristic function is integrable. -/
theorem integrable_of_gaussian {Z : Ω → ℝ} (hZ : Measurable Z) {a b : ℝ}
    (h : ∀ t : ℝ, ∫ ω, Complex.exp (Complex.I * ((t * Z ω : ℝ) : ℂ)) ∂P =
      Complex.exp (Complex.I * ((t * a : ℝ) : ℂ) - ((t ^ 2 * b : ℝ) : ℂ) / 2)) : Integrable Z P := by
  have hb : 0 ≤ b := by
    have h1 : ‖∫ ω, Complex.exp (Complex.I * ((1 * Z ω : ℝ) : ℂ)) ∂P‖ ≤ 1 := by
      refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun ω => ?_)).trans (by simp)
      exact (Complex.norm_exp_I_mul_ofReal _).le
    rw [h 1, Complex.norm_exp] at h1
    have h2 : (Complex.I * ((1 * a : ℝ) : ℂ) - ((1 ^ 2 * b : ℝ) : ℂ) / 2).re = -(b / 2) := by
      rw [show ((1 ^ 2 * b : ℝ) : ℂ) / 2 = ((b / 2 : ℝ) : ℂ) by push_cast; ring]
      simp [Complex.sub_re, Complex.mul_re]
    rw [h2, Real.exp_le_one_iff] at h1
    linarith
  have hlaw : P.map Z = gaussianReal a b.toNNReal := by
    have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply_real, integral_map hZ.aemeasurable (by fun_prop), charFun_gaussianReal]
    have h1 : ∀ x, Complex.exp (↑t * ↑(Z x) * Complex.I) = Complex.exp (Complex.I * ((t * Z x : ℝ) : ℂ)) := fun x => by
      congr 1; push_cast; ring
    simp only [h1]
    rw [h t, Real.coe_toNNReal b hb]
    congr 1; push_cast; ring
  have h2 : Integrable id (P.map Z) := by
    rw [hlaw]; exact memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  exact (integrable_map_measure h2.aestronglyMeasurable hZ.aemeasurable).1 h2

/-- **The field is integrable**, from the formula at time zero. -/
theorem integrable_of_line {k : ℝ} {mL mR : ℕ} {ρL xL : Fin mL → ℝ} {ρR xR : Fin mR → ℝ} {γ : Ω → ℝ → ℂ}
    (hγ : ∀ ω, IsDrivenCurve (γ ω)) {U : ℝ≥0 → Ω → ℝ≥0∞} (hU : ∀ ω, U 0 ω = 0)
    {X : Ω → DistOn upperHalfPlaneOpens} (hX : ∀ ψ : TestOn upperHalfPlaneOpens, Measurable fun ω => X ω ψ)
    (hline : ∀ ψ : TestOn upperHalfPlaneOpens, ∃ Φ : Ω → ℂ,
      (∫ ω, Complex.exp (Complex.I * (X ω ψ : ℂ)) ∂P = ∫ ω, Φ ω ∂P) ∧
      ∀ᵐ ω ∂P, U 0 ω ≠ ⊤ → Disjoint (tsupport ψ) (fillH (γ ω '' Icc 0 (U 0 ω).toReal)) →
        Φ ω = cfAt k (fun t ω => segDriver (γ ω) t) (bheProc k ρL ρR (fun t ω => segDriver (γ ω) t)
          (geomLW (fun t ω => segDriver (γ ω) t) fun _ => xL)
          (geomRW (fun t ω => segDriver (γ ω) t) fun _ => xR)) ψ 1
          (fun ω => (clockE (γ ω) (U 0 ω)).toNNReal) ω) (φ : TestOn upperHalfPlaneOpens) :
    Integrable (fun ω => X ω φ) P := by
  set u := bheProc k ρL ρR (fun _ (_ : Ω) => (0 : ℝ)) (geomLW (fun _ (_ : Ω) => (0 : ℝ)) fun _ => xL)
    (geomRW (fun _ (_ : Ω) => (0 : ℝ)) fun _ => xR) with hu
  obtain ⟨ω₁⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  set m : ℂ → ℝ := fun z => couplingMean k (fun _ => (0 : ℝ)) 0 (u ω₁ 0) z with hm
  have key : ∀ ψ : TestOn upperHalfPlaneOpens, ∫ ω, Complex.exp (Complex.I * (X ω ψ : ℂ)) ∂P =
      Complex.exp (Complex.I * ((∫ z, m z * ψ z : ℝ) : ℂ) -
        ((loewnerGreenEnergy (fun _ => (0 : ℝ)) 0 ψ : ℝ) : ℂ) / 2) := fun ψ => by
    obtain ⟨Φ, h1, h2⟩ := hline ψ
    rw [h1]
    have h3 : ∀ᵐ ω ∂P, Φ ω = Complex.exp (Complex.I * ((∫ z, m z * ψ z : ℝ) : ℂ) -
        ((loewnerGreenEnergy (fun _ => (0 : ℝ)) 0 ψ : ℝ) : ℂ) / 2) := by
      filter_upwards [h2] with ω h4
      have h5 : (clockE (γ ω) (U 0 ω)).toNNReal = 0 := by rw [hU ω, clockE_zero (hγ ω)]; rfl
      have h6 : fillH (γ ω '' Icc 0 (U 0 ω).toReal) = ∅ := by
        rw [← fwdHull_clockE (hγ ω) (by rw [hU ω]; exact ENNReal.zero_ne_top), h5]
        obtain ⟨V, -, T₁, hV, -, hT, -, hVe, -⟩ := exists_stopped_trace (hγ ω) (T := 0)
          (by rw [ENNReal.coe_zero]; exact PocketPhaseMeans.capLife_pos (hγ ω))
        have h7 := fwdHull_eq_of_eqOn (W := V) le_rfl hT hVe
        rw [NNReal.coe_zero, ← h7]
        exact QuantumZipper.RS.fwdHull_zero_eq_empty hV
      rw [h4 (by rw [hU ω]; exact ENNReal.zero_ne_top) (by rw [h6]; exact disjoint_empty _)]
      have h8 := cfAt_congr (κ := k) (pL := ρL) (yL := xL) (pR := ρR) (yR := xR) (V := fun _ (_ : Ω) => (0 : ℝ))
        (V' := fun t ω => segDriver (γ ω) t) (r := fun ω => (clockE (γ ω) (U 0 ω)).toNNReal) (ω := ω) continuous_const
        (fun t ht => by
          rw [h5] at ht
          rw [le_antisymm ht zero_le]
          exact ((hγ ω).segDriver_spec.1).symm) ψ
      rw [← h8, cfAt, h5]
      simp only [NNReal.coe_zero, Complex.ofReal_one, one_pow, mul_one, one_mul]
      rfl
    rw [integral_congr_ae h3]; simp
  refine integrable_of_gaussian (hX φ) (a := ∫ z, m z * φ z) (b := loewnerGreenEnergy (fun _ => (0 : ℝ)) 0 φ)
    fun t => ?_
  have h1 := key (t • φ)
  have e1 : ∀ ω, X ω (t • φ) = t * X ω φ := fun ω => by rw [map_smul]; rfl
  have e2 : ((t • φ : TestOn upperHalfPlaneOpens) : ℂ → ℝ) = t • (φ : ℂ → ℝ) := rfl
  have e3 : ∫ z, m z * (t • φ : TestOn upperHalfPlaneOpens) z = t * ∫ z, m z * φ z := by
    rw [← integral_const_mul]; congr 1; funext z
    rw [e2, Pi.smul_apply, smul_eq_mul]; ring
  simp only [e1] at h1
  rw [h1, e3, e2, WholeField.loewnerGreenEnergy_smul]

end IGBlueprint.Lib.ExtYu
