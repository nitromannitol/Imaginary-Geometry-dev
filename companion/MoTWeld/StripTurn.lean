import MoTWeld.BankTimes
import IGBlueprint.Lib.N76_1FinTransport
import IGBlueprint.Lib.N76_1FinDirCov

/-!
# The half turn `z ↦ πi - z` of the strip, on the field, its area and the median
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Weld.Reversal

/-- The turn of the strip. -/
def turn (z : ℂ) : ℂ := π * Complex.I - z

theorem turn_turn (z : ℂ) : turn (turn z) = z := sub_sub_cancel _ _

/-- The turn as a homeomorphism. -/
def turnH : ℂ ≃ₜ ℂ where
  toFun := turn
  invFun := turn
  left_inv := turn_turn
  right_inv := turn_turn
  continuous_toFun := continuous_const.sub continuous_id
  continuous_invFun := continuous_const.sub continuous_id

theorem turn_strip {z : ℂ} : turn z ∈ points quantumStrip ↔ z ∈ points quantumStrip := by
  have h : ∀ {w : ℂ}, w ∈ points quantumStrip → turn w ∈ points quantumStrip := fun hw => conf_turn.maps hw
  exact ⟨fun hz => by simpa only [turn_turn] using h hz, h⟩

theorem turn_closure {z : ℂ} (hz : z ∈ closure stripArea) : turn z ∈ closure stripArea := by
  refine (map_mem_closure turnH.continuous hz fun w hw => ?_)
  rw [← points_strip] at hw ⊢
  exact turn_strip.2 hw

theorem measurePreserving_turn : MeasurePreserving turn (volume : Measure ℂ) volume :=
  Measure.measurePreserving_sub_left volume _

/-! ## The field -/

/-- The left shore is the turned field. -/
theorem shore_apply (g : Fld quantumStrip) (φ : Test quantumStrip) :
    ∃ ψ : Test quantumStrip, (∀ z, ψ z = φ (turn z)) ∧ stripShore g .left φ = g ψ := by
  obtain ⟨P, h1, h2, -, h4⟩ := Lib.N4_6FieldCompose.pullAdd_rule (U := quantumStrip) (V := quantumStrip)
    (f := fun z => π * Complex.I - z) (b := fun _ => 0) conf_turn.diff conf_turn.inj conf_turn.maps continuousOn_const
  refine ⟨P φ, fun z => ?_, ?_⟩
  · by_cases hz : z ∈ points quantumStrip
    · have := h4 φ (turn z) (turn_strip.2 hz)
      have hd : deriv (fun z : ℂ => π * Complex.I - z) (turn z) = -1 := by simp
      rw [hd, norm_neg, norm_one, one_pow, mul_one] at this
      rw [← this]
      exact congrArg _ (turn_turn z).symm
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz ((P φ).tsupport_subset h),
        image_eq_zero_of_notMem_tsupport fun h => hz (turn_strip.1 (φ.tsupport_subset h))]
  · have := h2 g φ
    simp only [zero_mul, integral_zero, add_zero] at this
    unfold stripShore
    rw [ite_eq_left rfl]
    exact this

theorem shore_shore (g : Fld quantumStrip) : stripShore (stripShore g .left) .left = g := by
  refine Lib.N25_2.fld_ext fun φ => ?_
  obtain ⟨ψ, h1, e1⟩ := shore_apply (stripShore g .left) φ
  obtain ⟨χ, h2, e2⟩ := shore_apply g ψ
  rw [e1, e2]
  congr 1
  ext z
  rw [h2, h1, turn_turn]

/-! ## Circles -/

theorem circleAverage_turn (f : ℂ → ℝ) (z : ℂ) (r : ℝ) :
    Real.circleAverage f (turn z) r = Real.circleAverage (fun v => f (turn v)) z r := by
  rw [← Real.circleAverage_neg_radius]
  unfold Real.circleAverage
  congr 2
  funext t
  congr 1
  simp only [turn, circleMap]
  push_cast
  ring

theorem ball_turn {z : ℂ} {r : ℝ} : Metric.closedBall (turn z) r ⊆ points quantumStrip ↔ Metric.closedBall z r ⊆ points quantumStrip := by
  have h : ∀ {w : ℂ}, Metric.closedBall w r ⊆ points quantumStrip → Metric.closedBall (turn w) r ⊆ points quantumStrip := by
    intro w hw v hv
    refine turn_strip.1 (hw ?_)
    rw [Metric.mem_closedBall, dist_eq_norm] at hv ⊢
    rw [show turn v - w = -(v - turn w) by unfold turn; ring, norm_neg]
    exact hv
  exact ⟨fun hz => by simpa only [turn_turn] using h hz, h⟩

theorem kernel_turn {t : ℝ} (z : ℂ) (r : ℝ) (w : ℂ) :
    Real.circleAverage (fun v => radialMollifier ((turn w - v) / t) / ((∫ x : ℂ, radialMollifier x) * t ^ 2)) z r =
      Real.circleAverage (fun v => radialMollifier ((w - v) / t) / ((∫ x : ℂ, radialMollifier x) * t ^ 2)) (turn z) r := by
  rw [circleAverage_turn]
  congr 1
  funext v
  congr 1
  have : (w - turn v) / (t : ℂ) = -((turn w - v) / t) := by unfold turn; ring
  rw [this]
  simp [radialMollifier]

theorem circleTerm_turn (g : Fld quantumStrip) (z : ℂ) (r : ℝ) (n : ℕ) :
    circleTerm (stripShore g .left) z r n = circleTerm g (turn z) r n := by
  unfold circleTerm
  by_cases h : 0 < r ∧ Metric.closedBall z (r + ((n : ℝ) + 1)⁻¹) ⊆ points quantumStrip
  · have h' : 0 < r ∧ Metric.closedBall (turn z) (r + ((n : ℝ) + 1)⁻¹) ⊆ points quantumStrip := ⟨h.1, ball_turn.2 h.2⟩
    rw [ite_eq_left h, ite_eq_left h']
    obtain ⟨ψ, h1, e1⟩ := shore_apply g (circleTest (U := quantumStrip) z r n)
    rw [e1]
    congr 1
    ext w
    rw [h1, Lib.N76_1Fin.circleTest_apply h.1 h.2, Lib.N76_1Fin.circleTest_apply h'.1 h'.2]
    exact kernel_turn z r w
  · have h' : ¬(0 < r ∧ Metric.closedBall (turn z) (r + ((n : ℝ) + 1)⁻¹) ⊆ points quantumStrip) := fun h' => h ⟨h'.1, ball_turn.1 h'.2⟩
    rw [ite_eq_right h, ite_eq_right h']

theorem quantumCircle_turn (g : Fld quantumStrip) (z : ℂ) (r : ℝ) :
    quantumCircle (stripShore g .left) z r = quantumCircle g (turn z) r := by
  unfold quantumCircle
  congr 1
  funext n
  exact circleTerm_turn g z r n

/-! ## The area -/

theorem localArea_turn (γ : ℝ) (g : Fld quantumStrip) (ε : ℝ) :
    localArea γ (stripShore g .left) ε = (localArea γ g ε).map turn := by
  have hm : Measurable turn := turnH.continuous.measurable
  ext S hS
  rw [Measure.map_apply hm hS]
  unfold localArea weight
  rw [withDensity_apply _ hS, withDensity_apply _ (hm hS), Measure.restrict_restrict hS, Measure.restrict_restrict (hm hS)]
  have h1 := measurePreserving_turn.setLIntegral_comp_preimage_emb turnH.measurableEmbedding
    (fun z => ENNReal.ofReal (ε ^ (γ ^ 2 / 2) * Real.exp (γ * quantumCircle (stripShore g .left) z ε)))
    (S ∩ {z | Metric.closedBall z ε ⊆ points quantumStrip})
  rw [← h1]
  have h2 : turn ⁻¹' (S ∩ {z | Metric.closedBall z ε ⊆ points quantumStrip}) =
      turn ⁻¹' S ∩ {z | Metric.closedBall z ε ⊆ points quantumStrip} := by
    ext z
    exact and_congr_right fun _ => ball_turn
  rw [h2]
  refine lintegral_congr fun z => ?_
  rw [quantumCircle_turn, turn_turn]

theorem map_apply_turn (μ : Measure ℂ) (S : Set ℂ) : μ.map turn S = μ (turn ⁻¹' S) :=
  turnH.measurableEmbedding.map_apply μ S

theorem integral_turn (μ : Measure ℂ) (f : ℂ → ℝ) : ∫ x, f x ∂(μ.map turn) = ∫ x, f (turn x) ∂μ :=
  turnH.measurableEmbedding.integral_map f

theorem vague_core {μ : Measure ℂ} (h0 : μ (points quantumStrip)ᶜ = 0)
    (h1 : ∀ B ⊆ points quantumStrip, IsCompact B → μ B < ⊤) :
    μ.map turn (points quantumStrip)ᶜ = 0 ∧ ∀ B ⊆ points quantumStrip, IsCompact B → μ.map turn B < ⊤ := by
  refine ⟨?_, fun B hB hc => ?_⟩
  · rw [map_apply_turn]
    convert h0 using 2
    ext z
    exact not_congr turn_strip
  · rw [map_apply_turn]
    exact h1 _ (fun z hz => turn_strip.1 (hB hz)) (turnH.isCompact_preimage.2 hc)

theorem areaLimit_turn {γ : ℝ} {g : Fld quantumStrip} (H : AreaLimit γ g (areaLimit γ g)) (hne : areaLimit γ g ≠ 0) :
    AreaLimit γ (stripShore g .left) ((areaLimit γ g).map turn) ∧ areaLimit γ (stripShore g .left) = (areaLimit γ g).map turn := by
  have hf : ∀ {f : ℂ → ℝ}, HasCompactSupport f → tsupport f ⊆ points quantumStrip →
      HasCompactSupport (f ∘ turn) ∧ tsupport (f ∘ turn) ⊆ points quantumStrip := fun {f} h1 h2 =>
    ⟨h1.comp_homeomorph turnH, by
      rw [show tsupport (f ∘ turn) = turn ⁻¹' tsupport f from tsupport_comp_eq_preimage f turnH]
      exact fun z hz => turn_strip.1 (h2 hz)⟩
  constructor
  · obtain ⟨h1, h2⟩ := vague_core H.1 H.2.1
    refine ⟨h1, h2, fun f c hs ht => ?_⟩
    have := H.2.2 (f ∘ turn) (c.comp turnH.continuous) (hf hs ht).1 (hf hs ht).2
    rw [integral_turn]
    refine this.congr fun ε => ?_
    rw [localArea_turn, integral_turn]
    rfl
  · have hd : dyadicVague (points quantumStrip) (localArea γ g) (areaLimit γ g) := by
      by_cases h : ∃ μ, dyadicVague (points quantumStrip) (localArea γ g) μ
      · have e : areaLimit γ g = h.choose := dite_eq_left h
        rw [e]
        exact h.choose_spec
      · exact absurd (dite_eq_right h) hne
    refine Lib.N76_1Fin.dyadicMeasure_eq quantumStrip.isOpen ?_
    obtain ⟨h1, h2⟩ := vague_core hd.1 hd.2.1
    refine ⟨h1, h2, fun B hB hc => ?_, fun f c hs ht => ?_⟩
    · filter_upwards [hd.2.2.1 (turn ⁻¹' B) (fun z hz => turn_strip.1 (hB hz)) (turnH.isCompact_preimage.2 hc)] with n hn
      rwa [localArea_turn, map_apply_turn]
    · have := hd.2.2.2 (f ∘ turn) (c.comp turnH.continuous) (hf hs ht).1 (hf hs ht).2
      rw [integral_turn]
      refine this.congr fun n => ?_
      rw [localArea_turn, integral_turn]
      rfl

/-! ## The median -/

theorem median_turn {μ : Measure ℂ} [IsFiniteMeasure μ] (h : smoothedMedian μ) : smoothedMedian (μ.map turn) := by
  have hr : Measurable Complex.re := Complex.measurable_re
  have hm : Measurable turn := turnH.continuous.measurable
  unfold smoothedMedian smoothedMedianAt at h ⊢
  have e1 : (μ.map turn).map Complex.re = (μ.map Complex.re).map Neg.neg := by
    rw [Measure.map_map hr hm, Measure.map_map measurable_neg hr]
    congr 1
    funext z
    simp [turn]
  set ν := μ.map Complex.re
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  set c := ν.conv (gaussianReal 0 1) with hc
  have : IsFiniteMeasure c := by rw [hc]; infer_instance
  have e2 : (ν.map Neg.neg).conv (gaussianReal 0 1) = c.map Neg.neg := by
    have e3 : gaussianReal 0 1 = (gaussianReal 0 1).map (Neg.neg : ℝ → ℝ) := by
      rw [gaussianReal_map_neg, neg_zero]
    rw [hc]
    conv_lhs => rw [e3]
    exact (Measure.map_conv_addMonoidHom (μ := ν) (ν := gaussianReal 0 1) (-AddMonoidHom.id ℝ) measurable_neg).symm
  have u0 : (μ.map turn) univ = μ univ := by rw [map_apply_turn, preimage_univ]
  have u1 : c univ = μ univ := by
    rw [hc]
    have : ν univ = μ univ := by rw [Measure.map_apply hr MeasurableSet.univ, preimage_univ]
    rw [← this]
    simp [Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ, ← univ_prod_univ, Measure.prod_prod]
  have hna : c {0} = 0 := by
    rw [hc, Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton _),
      Measure.prod_apply (measurable_add (measurableSet_singleton _))]
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    have : Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' {0}) = {-x} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [this]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton _
  rw [e1, e2, u0, Measure.map_apply measurable_neg measurableSet_Iic]
  have h3 : (Neg.neg : ℝ → ℝ) ⁻¹' Iic 0 = Ici 0 := by ext x; simp
  rw [h3]
  have h4 : c (Iio 0) = μ univ / 2 := by
    rw [← h, measure_congr (Iio_ae_eq_Iic' hna)]
  rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _), h4, u1]
  exact ENNReal.sub_half (measure_ne_top _ _)

/-- **The turned field keeps the median translation.** -/
theorem centered_turn {γ : ℝ} {g : Fld quantumStrip} (H : centeredStrip γ g) : centeredStrip γ (stripShore g .left) := by
  obtain ⟨h1, h2, h3⟩ := H
  have hne : areaLimit γ g ≠ 0 := fun h => by
    have := h2.1
    rw [h] at this
    simp at this
  obtain ⟨a, b⟩ := areaLimit_turn h1 hne
  have : IsFiniteMeasure (areaLimit γ g) := ⟨h2.2⟩
  refine ⟨by rw [b]; exact a, ?_, ?_⟩
  · rw [b, map_apply_turn, preimage_univ]
    exact h2
  · rw [b]
    exact median_turn h3

end MoT.Weld.Reversal
