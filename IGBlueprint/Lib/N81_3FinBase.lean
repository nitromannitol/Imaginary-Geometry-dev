import IGBlueprint.Lib.N81_3FinDefs
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N38_6FinAsm
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N29_2TipLogRead
import IGBlueprint.Lib.N75_0FinTime
import IGBlueprint.Lib.N21_2FinObs

/-! # Node 81.3: the sample space and the reading of a stub from its circle path

`Q0` is the law of two independent Wiener paths and a uniform angle. `exists_ray`: the stationary ray as a function of the sample. `det`: on a set of full
measure the circle path up to time `t` determines the ray up to time `t`. `read_stub`: a Borel function reads the stub, the angle correction and the argument of
the tip from the circle path. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N81_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 QuantumZipper.RS OneLaw

/-- One Wiener law on continuous paths. -/
def W0 : Measure CPath := RadTransfer.exists_wiener.choose

instance : IsProbabilityMeasure W0 := RadTransfer.exists_wiener.choose_spec.1
theorem brown0 : IsBrownianReal RadTransfer.canonBM0 W0 := RadTransfer.exists_wiener.choose_spec.2.1
theorem zero0 : ∀ᵐ f ∂W0, f.1 0 = 0 := RadTransfer.exists_wiener.choose_spec.2.2

instance : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability

/-- The sample law: two independent Wiener paths and a uniform angle. -/
def Q0 : Measure EntranceSample := (W0.prod W0).prod circleAngleLaw

instance : IsProbabilityMeasure Q0 := by unfold Q0; infer_instance

theorem brownInc (n : ℕ) : IsBrownianReal (entranceIncrement bilateralNoise n) (W0.prod W0) :=
  isBrownianReal_entranceIncrement brown0.toIsPreBrownianReal n

theorem ae_fst {q : CPath × CPath → Prop} (h : ∀ᵐ x ∂W0.prod W0, q x) : ∀ᵐ x ∂Q0, q x.1 := by
  have hf : MeasurePreserving (Prod.fst : EntranceSample → CPath × CPath) Q0 (W0.prod W0) := measurePreserving_fst
  exact ae_of_ae_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ h)

variable {q ρ μ : ℝ}

/-- The stationary ray as a function of the sample. -/
theorem exists_ray (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) : ∃ R : EntranceSample → PlaneRay, Measurable R ∧ Q0.map R = wpLaw q ρ μ ∧
    ∀ᵐ x ∂Q0, R x = rawEntranceRay q ρ μ x := by
  obtain ⟨R, hRm, hc, he, -, hg⟩ := exists_entranceRay_version (μ := μ) hq hρ brown0 zero0
  exact ⟨R, hRm, (planeLaw_unique hq hρ (N38_6Fin.wp_law' μ hq hρ) (entranceRay_planeLaw hq hρ brown0 zero0 hRm hc he hg)).symm, he⟩

/-- The circle phase, as a function of `ρ` alone. -/
def ph (ρ : ℝ) (e : PlaneRay) (t : ℝ) : ℝ := -e.reciprocalCenter ρ t
/-- The angle correction, as a function of `ρ` alone. -/
def ac (ρ : ℝ) (e : PlaneRay) (t : ℝ) : ℝ := ρ*e.reciprocalGap t/(ρ+2)+e.reciprocalCorrection t

theorem circlePhase_eq (p : PairParameters) : IGBlueprint.circlePhase p = ph p.ρ := rfl
theorem angleCorrection_eq (p : PairParameters) : angleCorrection p = ac p.ρ := rfl

theorem ph_apply (ρ : ℝ) (e : PlaneRay) (t : ℝ) : ph ρ e t = e.U t - ρ * (fullTurn - e.X t)/(ρ+2) := by
  simp only [ph, PlaneRay.reciprocalCenter, PlaneRay.reciprocalU, PlaneRay.reciprocalGap]; ring

theorem ph_continuous {e : PlaneRay} (hU : Continuous e.U) (hX : Continuous e.X) : Continuous (ph ρ e) := by
  have : ph ρ e = fun t => e.U t - ρ * (fullTurn - e.X t)/(ρ+2) := funext (ph_apply ρ e)
  rw [this]; fun_prop

/-- The increments of the circle phase are those of the noise. -/
theorem ph_sub (hq : 0 < q) (hρ : -2 < ρ) (x : EntranceSample) (s t : ℝ) :
    ph ρ (rawEntranceRay q ρ μ x) s - ph ρ (rawEntranceRay q ρ μ x) t =
      2/(ρ+2)*(Real.sqrt q*(bilateralNoise s x.1 - bilateralNoise t x.1) + q*μ*(s-t)) := by
  have hq' : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hn : ρ + 2 ≠ 0 := by linarith
  rw [← readNoise_rawEntranceRay hq hρ (μ := μ) x s, ← readNoise_rawEntranceRay hq hρ (μ := μ) x t, ph_apply, ph_apply]
  unfold readNoise
  field_simp
  ring

/-- Two continuous angles with the same circle path up to `t` have the same increments. -/
theorem inc_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {t : ℝ} (h : ∀ s ≤ t, cis (f s) = cis (g s)) {s : ℝ} (hs : s ≤ t) :
    f s - f t = g s - g t := by
  have h1 := N21_2Fin.liftInc_cis (hf.comp (continuous_id.min (continuous_const (y := t)))) t s
  have h2 := N21_2Fin.liftInc_cis (hg.comp (continuous_id.min (continuous_const (y := t)))) t s
  have h3 : (fun r => cis ((f ∘ fun x => min (id x) t) r)) = fun r => cis ((g ∘ fun x => min (id x) t) r) :=
    funext fun r => h _ (min_le_right _ _)
  rw [h3, h2] at h1
  simpa [min_eq_left hs] using h1.symm

/-- The gap up to time `t` is determined by the noise up to time `t`. -/
theorem gap_det (hρ : -2 < ρ) {w w' : CPath × CPath} (hw : ∀ n, Fin q ρ μ π (entranceIncrement bilateralNoise n) w)
    (hw' : ∀ n, Fin q ρ μ π (entranceIncrement bilateralNoise n) w') {t : ℝ}
    (h : ∀ s ≤ t, bilateralNoise s w - bilateralNoise t w = bilateralNoise s w' - bilateralNoise t w') {s : ℝ} (hs : s ≤ t) :
    entranceGap q ρ μ bilateralNoise w s = entranceGap q ρ μ bilateralNoise w' s := by
  have ha : 0 < (ρ + 2) / 2 := by linarith
  have hc (n : ℕ) (ω : CPath × CPath) : Continuous fun u => entranceIncrement bilateralNoise n u ω :=
    ((continuous_bilateralNoise ω).comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  unfold entranceGap limUnder
  congr 1
  refine Filter.map_congr ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (-s)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hsn : 0 ≤ s + n := by linarith [show (N : ℝ) ≤ n from Nat.cast_le.2 hn]
  have key : gapPath q ρ μ π (entranceIncrement bilateralNoise n) w (s + (n : ℝ)).toNNReal =
      gapPath q ρ μ π (entranceIncrement bilateralNoise n) w' (s + (n : ℝ)).toNNReal := by
    refine OneStrong.gLim_congr (hc n) (hc n) ha (fun u hu => ?_) le_rfl
    have hu' : (u : ℝ) ≤ s + n := by
      have := NNReal.coe_le_coe.2 hu
      rwa [Real.coe_toNNReal _ hsn] at this
    have h1 := h (-(n : ℝ) + u) (by linarith)
    have h2 := h (-(n : ℝ)) (by linarith)
    simp only [entranceIncrement]
    linarith
  simp only [entranceGapApprox, radProc, hw n, hw' n, if_true, Radial.oneGap, OneRad.build]
  simp only [add_sub_cancel_left, sub_sub_cancel]
  exact key

end IGBlueprint.Lib.N81_3Fin
