import IGBlueprint.Lib.ExtRohdeSchrammBCount
import IGBlueprint.Lib.ExtBeffaraOnePoint
import InteractingSLE.Foundations.SLE.All

/-!
# Mean box counting of the SLE trace (`box_counting`), proved

For `κ < 8` the one-point estimate `P(dist(z, γ) < ε) ≍ ε^{1-κ/8}` (locally uniformly in `ℍ`) and
the counting lemmas of `ExtRohdeSchrammBCount` give a mean covering number of order `ε^{-(1+κ/8)}`.
For `κ ≥ 8` the trace is the closed half-plane and the order is `ε^{-2}`.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtRohdeSchramm.Box

open QuantumZipper QuantumZipper.RS InteractingSLE

/-- The upper one-point bound on a probability space in any universe. -/
theorem prob_infDist_le_univ {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ z ∈ H, ∀ ε : ℝ, 0 < ε →
        ε < z.im / 2 → P {ω | infDist z (sleTrace κ B ω '' Ici 0) < ε}
          ≤ ENNReal.ofReal (C * (ε / z.im) ^ (1 - κ / 8) * (z.im / ‖z‖) ^ (8 / κ - 1)) := by
  obtain ⟨C, hC, h⟩ := ExtBeffara.prob_infDist_le hκ hκ8
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ B hB z hz ε hε hεz
  obtain ⟨G, hGm, hGc, -, hG, hae⟩ := exists_good_version0 hB
  have hm := measurable_toCPath hGm hGc
  have : IsProbabilityMeasure (P.map (toCPath G hGc)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have h1 := h (P.map (toCPath G hGc)) canonBM
    (isBrownianReal_canonBM hG.toIsPreBrownianReal hGm hGc) z hz ε hε hεz
  refine le_trans (measure_mono_ae ?_) ((Measure.le_map_apply hm.aemeasurable _).trans h1)
  filter_upwards [hae] with ω hω h2
  have hdr : drive κ B ω = drive κ G ω := funext fun s => by simp [drive, hω]
  show infDist z (sleTrace κ G ω '' Ici 0) < ε
  unfold sleTrace
  rw [← hdr]
  exact h2

/-- The one-point events are measurable up to null sets. -/
theorem nullMeasurableSet_infDist {κ : ℝ} (hκ : 0 < κ) (hκ8 : κ < 8) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (z : ℂ)
    (ε : ℝ) : NullMeasurableSet {ω | infDist z (sleTrace κ B ω '' Ici 0) < ε} P := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨η, -, hηm, hηc, hηe⟩ := exists_measurable_sleTrace hB hκ hκ8
  have hms : MeasurableSet (⋃ q : ℚ, {ω | dist z (η ω (max (q : ℝ) 0)) < ε}) :=
    MeasurableSet.iUnion fun q => measurableSet_lt
      (measurable_const.dist ((measurable_pi_apply _).comp hηm)) measurable_const
  refine hms.nullMeasurableSet.congr ?_
  filter_upwards [hηe] with ω hω
  refine propext ?_
  show (ω ∈ ⋃ q : ℚ, {ω | dist z (η ω (max (q : ℝ) 0)) < ε}) ↔
    infDist z (sleTrace κ B ω '' Ici 0) < ε
  rw [infDist_lt_iff ⟨_, mem_image_of_mem _ (mem_Ici.2 le_rfl)⟩, mem_iUnion]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨_, mem_image_of_mem _ (mem_Ici.2 (le_max_right (q : ℝ) 0)), ?_⟩
    rw [← hω (mem_Ici.2 (le_max_right (q : ℝ) 0))]; exact hq
  · rintro ⟨_, ⟨t, ht, rfl⟩, hd⟩
    have ht0 : max t 0 = t := max_eq_left ht
    have ho : IsOpen {s : ℝ | dist z (η ω (max s 0)) < ε} :=
      isOpen_lt (continuous_const.dist ((hηc ω).comp (continuous_id.max continuous_const)))
        continuous_const
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open ho
      ⟨t, by rw [mem_ofPred_eq, ht0, hω ht]; exact hd⟩
    exact ⟨q, hq⟩

/-- **From one-point bounds to the exponent**, for a bounded open set in `ℍ`. -/
theorem limsup_of_one_point {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → Set ℂ}
    {A : Set ℂ} (hA : A.Nonempty) (hAo : IsOpen A) (hAb : Bornology.IsBounded A)
    (hAH : closure A ⊆ H) {p : ℝ} (hT : ∀ ω, (T ω).Nonempty)
    (hm : ∀ z ∈ H, ∀ ε : ℝ, NullMeasurableSet {ω | infDist z (T ω) < ε} P)
    (hup : ∀ h : ℝ, 0 < h → ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, h ≤ z.im → ∀ ε : ℝ, 0 < ε → ε < h / 2 →
      P {ω | infDist z (T ω) < ε} ≤ ENNReal.ofReal (C * ε ^ p))
    (hlow : ∀ h R : ℝ, 0 < h → 0 < R → ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, h ≤ z.im → ‖z‖ ≤ R →
      ∀ ε : ℝ, 0 < ε → ε < h / 2 → ENNReal.ofReal (c * ε ^ p) ≤ P {ω | infDist z (T ω) < ε}) :
    limsup (fun ε : ℝ => ENNReal.log (∫⁻ ω, (covN ε (T ω ∩ A) : ℝ≥0∞) ∂P) /
      ((|Real.log ε| : ℝ) : EReal)) (𝓝[>] 0) = ((2 - p : ℝ) : EReal) := by
  obtain ⟨q₀, hq₀, hmin⟩ := hAb.isCompact_closure.exists_isMinOn hA.closure
    Complex.continuous_im.continuousOn
  have hq₀im : 0 < q₀.im := hAH hq₀
  set h := q₀.im / 2 with hh
  have hh0 : 0 < h := by positivity
  have hAh : ∀ q ∈ A, 2 * h ≤ q.im := fun q hq => by
    have h1 : q₀.im ≤ q.im := hmin (subset_closure hq)
    linarith
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.1 hAb
  set R := max R₀ 1 with hR
  have hR0 : 0 < R := lt_max_of_lt_right one_pos
  have hAR : ∀ q ∈ A, ‖q‖ ≤ R := fun q hq => (hR₀ q hq).trans (le_max_left _ _)
  obtain ⟨z₀, hz₀⟩ := hA
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hAo z₀ hz₀
  set ρ := δ / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hball' : ball z₀ (2 * ρ) ⊆ A := by rw [hρ, mul_div_cancel₀ _ (two_ne_zero)]; exact hball
  have hcl : closedBall z₀ ρ ⊆ A := (closedBall_subset_ball (by linarith)).trans hball'
  obtain ⟨C, hC, hC'⟩ := hup h hh0
  obtain ⟨c, hc, hc'⟩ := hlow h R hh0 hR0
  refine limsup_log_div (c := (ρ / 8) ^ 2 * c) (C := (2 * R + 5) ^ 2 * C) (by positivity)
    (by positivity) ?_
  have hmin0 : 0 < min (min (h / 2) 1) ρ := lt_min (lt_min (by positivity) one_pos) hρ0
  filter_upwards [Ioo_mem_nhdsGT hmin0] with ε hε
  have h1 : ε < h / 2 := hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : ε ≤ 1 := (hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have h3 : ε < ρ := hε.2.trans_le (min_le_right _ _)
  have hhz : ∀ z ∈ closedBall z₀ ρ, h ≤ z.im := fun z hz => by linarith [hAh z (hcl hz)]
  rw [neg_sub]
  exact ⟨le_lintegral_covN hAb hc.le hball' hε.1 h3
      (fun z hz => hm z (hh0.trans_le (hhz z hz)) ε) (Eventually.of_forall hT)
      (fun z hz => hc' z (hhz z hz) (hAR z (hcl hz)) ε hε.1 h1),
    lintegral_covN_le hR0.le hC.le hAR hAh hC' hε.1 h1 h2⟩

/-- **Rohde–Schramm, Theorem 8.1**: exactly `IGBlueprint.External.RohdeSchramm.box_counting`. -/
theorem _root_.IGBlueprint.Lib.ExtRohdeSchramm.box_counting {κ : ℝ} (hκ : 0 < κ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (A : Set ℂ)
    (hA : A.Nonempty) (hAo : IsOpen A) (hAb : Bornology.IsBounded A) (hAH : closure A ⊆ H) :
    limsup (fun ε : ℝ =>
        ENNReal.log (∫⁻ ω, ((sInf {n : ℕ | ∃ F : Finset ℂ, F.card = n ∧
          sleTrace κ B ω '' Ici 0 ∩ A ⊆ ⋃ c ∈ F, Metric.closedBall c ε} : ℕ) : ℝ≥0∞) ∂P) /
          ((|Real.log ε| : ℝ) : EReal)) (𝓝[>] 0) =
      ((if κ < 8 then 1 + κ / 8 else 2 : ℝ) : EReal) := by
  have hne : ∀ ω, (sleTrace κ B ω '' Ici 0).Nonempty := fun ω =>
    ⟨_, mem_image_of_mem _ (mem_Ici.2 le_rfl)⟩
  rcases lt_or_ge κ 8 with hκ8 | hκ8
  · have hp : 0 < 1 - κ / 8 := by linarith
    have hβ : 0 < 8 / κ - 1 := by rw [sub_pos, lt_div_iff₀ hκ]; linarith
    have key := limsup_of_one_point (P := P) (T := fun ω => sleTrace κ B ω '' Ici 0) hA hAo hAb hAH
      (p := 1 - κ / 8) hne (fun z _ ε => nullMeasurableSet_infDist hκ hκ8 hB z ε) ?_ ?_
    · rw [ite_eq_left hκ8, show (1 + κ / 8 : ℝ) = 2 - (1 - κ / 8) by ring]
      exact key
    · intro h hh
      obtain ⟨C, hC, hC'⟩ := prob_infDist_le_univ hκ hκ8
      refine ⟨C * (1 / h) ^ (1 - κ / 8), by positivity, fun z hz ε hε hεh => ?_⟩
      have hz0 : 0 < z.im := hh.trans_le hz
      have hzn : 0 < ‖z‖ := hz0.trans_le (Complex.im_le_norm z)
      refine (hC' P B hB z hz0 ε hε (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : (z.im / ‖z‖) ^ (8 / κ - 1) ≤ 1 := Real.rpow_le_one (by positivity)
        ((div_le_one hzn).2 (Complex.im_le_norm z)) hβ.le
      have h2 : (ε / z.im) ^ (1 - κ / 8) ≤ (1 / h * ε) ^ (1 - κ / 8) := by
        refine Real.rpow_le_rpow (by positivity) ?_ hp.le
        rw [one_div_mul_eq_div]; gcongr
      calc _ ≤ C * (1 / h * ε) ^ (1 - κ / 8) * 1 := by gcongr
        _ = _ := by rw [Real.mul_rpow (by positivity) hε.le]; ring
    · intro h R hh hR
      refine ⟨(1 / 4) ^ (1 - κ / 8) * (1 / R) ^ (1 - κ / 8) * (h / R) ^ (8 / κ - 1), by positivity,
        fun z hz hzR ε hε hεh => ?_⟩
      have hz0 : 0 < z.im := hh.trans_le hz
      have hzn : 0 < ‖z‖ := hz0.trans_le (Complex.im_le_norm z)
      refine (ENNReal.ofReal_le_ofReal ?_).trans
        (ExtBeffara.le_prob_infDist hκ hκ8 P B hB hz0 hε (by linarith))
      have h1 : (h / R) ^ (8 / κ - 1) ≤ (z.im / ‖z‖) ^ (8 / κ - 1) :=
        Real.rpow_le_rpow (by positivity) (by gcongr) hβ.le
      have h2 : (1 / R * ε) ^ (1 - κ / 8) ≤ (ε / z.im) ^ (1 - κ / 8) := by
        refine Real.rpow_le_rpow (by positivity) ?_ hp.le
        rw [one_div_mul_eq_div]
        have := (Complex.im_le_norm z).trans hzR
        gcongr
      calc _ = (1 / 4) ^ (1 - κ / 8) * (1 / R * ε) ^ (1 - κ / 8) * (h / R) ^ (8 / κ - 1) := by
            rw [Real.mul_rpow (by positivity) hε.le]; ring
        _ ≤ _ := by gcongr
  · have hfill := ae_sleTrace_image_eq_Hbar_of_eight_le hB hκ8
    have hzero : ∀ z ∈ H, ∀ ε : ℝ, 0 < ε →
        ∀ᵐ ω ∂P, infDist z (sleTrace κ B ω '' Ici 0) < ε := by
      intro z hz ε hε
      filter_upwards [hfill] with ω hω
      rw [hω, infDist_zero_of_mem (QuantumZipper.H_subset_Hbar hz)]; exact hε
    have key := limsup_of_one_point (P := P) (T := fun ω => sleTrace κ B ω '' Ici 0) hA hAo hAb hAH
      (p := 0) hne ?_ ?_ ?_
    · rw [ite_eq_right (not_lt.2 hκ8)]
      rw [sub_zero] at key
      exact key
    · intro z hz ε
      rcases le_or_gt ε 0 with hε | hε
      · have : {ω | infDist z (sleTrace κ B ω '' Ici 0) < ε} = ∅ :=
          eq_empty_of_forall_notMem fun ω hω => absurd hω (not_lt.2 (hε.trans infDist_nonneg))
        rw [this]; exact MeasurableSet.empty.nullMeasurableSet
      · exact NullMeasurableSet.of_compl (NullMeasurableSet.of_null (hzero z hz ε hε))
    · intro h _
      exact ⟨1, one_pos, fun z _ ε _ _ => by simpa using prob_le_one⟩
    · intro h R hh _
      refine ⟨1, one_pos, fun z hz _ ε hε _ => ?_⟩
      have h1 : P {ω | infDist z (sleTrace κ B ω '' Ici 0) < ε} = 1 :=
        le_antisymm prob_le_one (by
          rw [← measure_univ (μ := P)]
          refine measure_mono_ae ?_
          filter_upwards [hzero z (hh.trans_le hz) ε hε] with ω hω _ using hω)
      rw [h1]; simp

end IGBlueprint.Lib.ExtRohdeSchramm.Box
