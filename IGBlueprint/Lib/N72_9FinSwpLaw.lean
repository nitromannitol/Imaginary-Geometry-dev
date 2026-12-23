import IGBlueprint.Lib.N72_9FinSwpFil
import IGBlueprint.Lib.N21_1KernelBorelTest
import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.OneStrong

/-!
# Node 72.9, `SweepStep`: a property of the driver passes to all rational restarts

The driver of a word without weights is `√q` times a Brownian motion. A property which holds almost surely for this driver holds for almost all codes of the
Wiener measure (`wiener_of_radial`), and so almost surely for the driver after the time `s` (`rest_all`). `ae_fst`: a property of the first coordinate which
holds almost surely for a law on pairs holds almost surely for the first marginal, without measurability.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_9FinSwp
open IGBlueprint IGBlueprint.Lib InteractingSLE
open InteractingSLE.Sec2.Assembly (PCode enc)
open InteractingSLE.Exist.Param12 (wienerCode map_enc_eq_wienerCode)
open IGBlueprint.Lib.N21_1Pair

/-- **From a law on pairs to its first marginal**, for a property which may be not measurable. -/
theorem ae_fst {A B : Type} [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B] {μ : Measure (A × B)} [IsFiniteMeasure μ]
    {Q : A → Prop} (h : ∀ᵐ x ∂μ, Q x.1) : ∀ᵐ a ∂μ.map Prod.fst, Q a := by
  have h1 : (μ.map Prod.fst).compProd (condDistrib Prod.snd Prod.fst μ) = μ := by
    rw [compProd_map_condDistrib measurable_fst.aemeasurable measurable_snd.aemeasurable]
    exact Measure.map_id
  rw [← h1] at h
  filter_upwards [Measure.ae_ae_of_ae_compProd h] with a ha
  exact ha.exists.choose_spec

variable {q : ℝ} {a : CircleWord} {F : Angle → Prop}

/-- The driver of a word without weights. -/
theorem driver_eq (hw : a.w = 0) (hρ : ∀ i, a.ρ i = 0) {r : Radial} {B : Angle} (h : r.solves q 0 a B) (hl : r.life = ⊤) :
    r.W = fun t => √q * B t := by
  funext t
  have := (h.2 t (by rw [hl]; exact le_top)).2.2.2
  rw [this, hw]
  simp [hρ]

theorem isProb_wiener : IsProbabilityMeasure wienerCode := N21_1KernelBorel.wiener_noise.isProbabilityMeasure'

/-- **From the radial law to the Wiener measure.** -/
theorem wiener_of_radial (hq : 0 < q) (ha : a.ordered) (hk : ¬a.killed) (hw : a.w = 0) (hρ : ∀ i, a.ρ i = 0)
    (hl : ∀ᵐ r ∂radial q 0 a, r.life = ⊤) (h : ∀ᵐ r ∂radial q 0 a, F r.W) : ∀ᵐ c ∂wienerCode, F fun t => √q * codeNoise t c := by
  let Q : Measure PCode := wienerCode
  have hQ : IsFilteredBrownianReal codeFiltration codeNoise Q := N21_1KernelBorel.wiener_noise
  let : IsProbabilityMeasure Q := hQ.isProbabilityMeasure'
  let G := usualAugmentation codeFiltration Q
  let : G.IsRightContinuous := Ito.isRightContinuous_usualAugmentation _ _
  have hG : IsFilteredBrownianReal G codeNoise Q := Ito.isFilteredBrownianReal_usualAugmentation hQ
  obtain ⟨Y, hY⟩ := exists_radialSDE_live (μ := 0) hq ha hk hG continuous_codeNoise codeNoise_zero
    (fun N hm h0 => Ito.measurableSet_usualAugmentation_of_null hm h0 0)
  have hL : RadialLaw q 0 a (Q.map Y) := ⟨⟨PCode, inferInstance, Q⟩, G, Y, codeNoise, hY, hY.2.1.aemeasurable, rfl⟩
  have e : Q.map Y = radial q 0 a := radialLaw_unique hq hL (Classical.epsilon_spec ⟨_, hL⟩)
  rw [← e] at h hl
  filter_upwards [ae_of_ae_map hY.2.1.aemeasurable h, ae_of_ae_map hY.2.1.aemeasurable hl, hY.2.2.2.2] with c h1 h2 h3
  rwa [driver_eq hw hρ h3 h2] at h1

/-- The code of the driver after the time `s`. -/
def restCode (q : ℝ) (s : ℝ≥0) (r : Radial) : PCode := enc fun t => (r.W (s + t) - r.W s) / √q

theorem measurable_restCode (s : ℝ≥0) : Measurable (restCode q s) :=
  IGBlueprint.Lib.OneStrong.measurable_enc.comp (measurable_pi_iff.2 fun t =>
    ((RadTransfer.measurable_W (s + t)).sub (RadTransfer.measurable_W s)).div_const _)

/-- **A property of the driver holds after every fixed time.** -/
theorem rest_all (hq : 0 < q) (ha : a.ordered) (hk : ¬a.killed) (hw : a.w = 0) (hρ : ∀ i, a.ρ i = 0)
    (hl : ∀ᵐ r ∂radial q 0 a, r.life = ⊤) (h : ∀ᵐ r ∂radial q 0 a, F r.W) (s : ℝ≥0) :
    ∀ᵐ r ∂radial q 0 a, F fun t => r.W (s + t) - r.W s := by
  have hW := wiener_of_radial hq ha hk hw hρ hl h
  obtain ⟨P, hP, G, X, hX, hXc, hL⟩ := exists_radialCode_experiment (μ := 0) hq ha hk
  have hq0 : √q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hm : (radial q 0 a).map (restCode q s) = wienerCode := by
    rw [← hL, Measure.map_map (measurable_restCode s) hX.2.1, ← map_enc_eq_wienerCode (hX.2.2.1.1.toIsPreBrownianReal.shift s)]
    rw [← hL] at hl
    refine Measure.map_congr ?_
    filter_upwards [ae_of_ae_map hX.2.1.aemeasurable hl, hX.2.2.2.2] with c h1 h2
    have e := driver_eq hw hρ h2 h1
    have h3 : (fun t => ((X c).W (s + t) - (X c).W s) / √q) = fun t => codeNoise (s + t) c - codeNoise s c := by
      funext t
      rw [e]
      field_simp
    exact congrArg enc h3
  rw [← hm] at hW
  have hc : ∀ᵐ r ∂radial q 0 a, Continuous r.W := by
    rw [← hL]
    exact ae_radial_of_experiment hX.2.1 hXc (ae_of_all _ fun c => (hXc c).1)
  filter_upwards [ae_of_ae_map (measurable_restCode s).aemeasurable hW, hc] with r h1 h2
  convert h1 using 2 with t
  have hf : Continuous fun t : ℝ≥0 => (r.W (s + t) - r.W s) / √q :=
    ((h2.comp (continuous_const.add continuous_id)).sub continuous_const).div_const _
  unfold codeNoise restCode
  rw [decodeAngle_enc hf]
  simp only [add_zero, sub_self, zero_div, sub_zero]
  field_simp

end IGBlueprint.Lib.N72_9FinSwp
