import MoTWeld.StripMedian
import IGBlueprint.Lib.N76_1FinTransport
import IGBlueprint.Lib.N76_1FinDirCov

/-!
# A real translation of the strip: the field, its area and the median

The centering at the median forgets a translation (`center_trans`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Weld.Labelled

/-! ## Limits of measures under a homeomorphism -/

section homeo

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {U : Set X} (e : X ≃ₜ X) {m : ℝ → Measure X} {μ : Measure X}

theorem core_homeo (hU : e ⁻¹' U = U) (h0 : μ Uᶜ = 0) (h1 : ∀ B ⊆ U, IsCompact B → μ B < ⊤) :
    μ.map e Uᶜ = 0 ∧ ∀ B ⊆ U, IsCompact B → μ.map e B < ⊤ := by
  refine ⟨?_, fun B hB hc => ?_⟩
  · rw [e.measurableEmbedding.map_apply, preimage_compl, hU]; exact h0
  · rw [e.measurableEmbedding.map_apply]
    exact h1 _ (hU ▸ preimage_mono hB) (e.isCompact_preimage.2 hc)

omit [MeasurableSpace X] [BorelSpace X] in
theorem test_homeo (hU : e ⁻¹' U = U) {f : X → ℝ} (h1 : HasCompactSupport f) (h2 : tsupport f ⊆ U) :
    HasCompactSupport (f ∘ e) ∧ tsupport (f ∘ e) ⊆ U :=
  ⟨h1.comp_homeomorph e, by
    rw [show tsupport (f ∘ e) = e ⁻¹' tsupport f from tsupport_comp_eq_preimage f e]
    exact hU ▸ preimage_mono h2⟩

theorem vague_homeo (hU : e ⁻¹' U = U) (H : vagueLocal U m μ) : vagueLocal U (fun ε => (m ε).map e) (μ.map e) := by
  obtain ⟨h1, h2⟩ := core_homeo e hU H.1 H.2.1
  refine ⟨h1, h2, fun f c hs ht => ?_⟩
  obtain ⟨a, b⟩ := test_homeo e hU hs ht
  simp only [e.measurableEmbedding.integral_map]
  exact H.2.2 (f ∘ e) (c.comp e.continuous) a b

theorem dyadic_homeo (hU : e ⁻¹' U = U) (H : dyadicVague U m μ) : dyadicVague U (fun ε => (m ε).map e) (μ.map e) := by
  obtain ⟨h1, h2⟩ := core_homeo e hU H.1 H.2.1
  refine ⟨h1, h2, fun B hB hc => ?_, fun f c hs ht => ?_⟩
  · filter_upwards [H.2.2.1 (e ⁻¹' B) (hU ▸ preimage_mono hB) (e.isCompact_preimage.2 hc)] with n hn
    rwa [e.measurableEmbedding.map_apply]
  · obtain ⟨a, b⟩ := test_homeo e hU hs ht
    simp only [e.measurableEmbedding.integral_map]
    exact H.2.2.2 (f ∘ e) (c.comp e.continuous) a b

/-- The measure of the dyadic limit moves with the approximations, if it is not zero. -/
theorem dyadicMeasure_homeo [ProperSpace X] [SecondCountableTopology X] (ho : IsOpen U) (hU : e ⁻¹' U = U)
    (hne : dyadicMeasure U m ≠ 0) : dyadicMeasure U (fun ε => (m ε).map e) = (dyadicMeasure U m).map e := by
  have hd : dyadicVague U m (dyadicMeasure U m) := by
    by_cases h : ∃ μ, dyadicVague U m μ
    · have e1 : dyadicMeasure U m = h.choose := dite_eq_left h
      rw [e1]; exact h.choose_spec
    · exact absurd (dite_eq_right h) hne
  exact Lib.N76_1Fin.dyadicMeasure_eq ho (dyadic_homeo e hU hd)

end homeo

/-! ## The field -/

/-- The strip field seen from the section `Re z = τ`. -/
def tr (τ : ℝ) (g : Fld quantumStrip) : Fld quantumStrip := pullAdd quantumStrip (fun z => z + τ) (fun _ => 0) g

theorem tr_eq (γ τ : ℝ) (g : Fld quantumStrip) : tr τ g = chg γ quantumStrip (fun z => z + τ) g := by
  unfold tr chg; rw [Disk.corr_trans]

theorem center_tr (γ : ℝ) (g : Fld quantumStrip) : centerDiskAtMedian γ g = tr (Disk.med (areaLimit γ g)) g := by
  rw [Disk.center_eq, tr_eq γ]

theorem trans_strip (τ : ℝ) {z : ℂ} : z + τ ∈ points quantumStrip ↔ z ∈ points quantumStrip := by
  rw [mem_strip, mem_strip]; simp

theorem tr_apply (τ : ℝ) (g : Fld quantumStrip) (φ : Test quantumStrip) :
    ∃ ψ : Test quantumStrip, (∀ z, ψ z = φ (z - τ)) ∧ tr τ g φ = g ψ := by
  have hc := Disk.conf_trans τ
  obtain ⟨P, h1, h2, -, h4⟩ := Lib.N4_6FieldCompose.pullAdd_rule (U := quantumStrip) (V := quantumStrip)
    (f := fun z => z + τ) (b := fun _ => 0) hc.diff hc.inj hc.maps continuousOn_const
  refine ⟨P φ, fun z => ?_, ?_⟩
  · have hz' : z - τ ∈ points quantumStrip ↔ z ∈ points quantumStrip := by
      rw [← trans_strip τ, sub_add_cancel]
    by_cases hz : z ∈ points quantumStrip
    · have := h4 φ (z - τ) (hz'.2 hz)
      have hd : deriv (fun z : ℂ => z + τ) (z - τ) = 1 := by simp
      rw [hd, norm_one, one_pow, mul_one, sub_add_cancel] at this
      exact this
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz ((P φ).tsupport_subset h),
        image_eq_zero_of_notMem_tsupport fun h => hz (hz'.1 (φ.tsupport_subset h))]
  · have := h2 g φ
    simp only [zero_mul, integral_zero, add_zero] at this
    exact this

theorem tr_tr (σ τ : ℝ) (g : Fld quantumStrip) : tr σ (tr τ g) = tr (τ + σ) g := by
  rw [tr_eq 1, tr_eq 1, tr_eq 1, chg_comp 1 (Disk.conf_trans τ) (Disk.conf_trans σ)]
  congr 1
  funext z
  simp only [Function.comp_apply]; push_cast; ring

/-! ## The circle kernel -/

theorem kernel_trans (τ : ℝ) {t : ℝ} (z : ℂ) (r : ℝ) (w : ℂ) :
    Real.circleAverage (fun v => radialMollifier ((w - τ - v) / t) / ((∫ x : ℂ, radialMollifier x) * t ^ 2)) z r =
      Real.circleAverage (fun v => radialMollifier ((w - v) / t) / ((∫ x : ℂ, radialMollifier x) * t ^ 2)) (z + τ) r := by
  unfold Real.circleAverage
  congr 2
  funext θ
  have : w - τ - circleMap z r θ = w - circleMap (z + τ) r θ := by simp only [circleMap]; ring
  beta_reduce
  rw [this]

theorem ball_trans (τ : ℝ) {z : ℂ} {r : ℝ} :
    Metric.closedBall (z + τ) r ⊆ points quantumStrip ↔ Metric.closedBall z r ⊆ points quantumStrip := by
  constructor
  · intro h v hv
    refine (trans_strip τ).1 (h ?_)
    rw [Metric.mem_closedBall, dist_eq_norm] at hv ⊢
    rwa [add_sub_add_right_eq_sub]
  · intro h v hv
    have : v - τ ∈ points quantumStrip := h (by
      rw [Metric.mem_closedBall, dist_eq_norm] at hv ⊢
      rwa [show v - τ - z = v - (z + τ) by ring])
    simpa using (trans_strip τ).2 this

theorem circleTerm_trans (τ : ℝ) (g : Fld quantumStrip) (z : ℂ) (r : ℝ) (n : ℕ) :
    circleTerm (tr τ g) z r n = circleTerm g (z + τ) r n := by
  unfold circleTerm
  by_cases h : 0 < r ∧ Metric.closedBall z (r + ((n : ℝ) + 1)⁻¹) ⊆ points quantumStrip
  · have h' : 0 < r ∧ Metric.closedBall (z + τ) (r + ((n : ℝ) + 1)⁻¹) ⊆ points quantumStrip := ⟨h.1, (ball_trans τ).2 h.2⟩
    rw [ite_eq_left h, ite_eq_left h']
    obtain ⟨ψ, h1, e1⟩ := tr_apply τ g (circleTest (U := quantumStrip) z r n)
    rw [e1]
    congr 1
    ext w
    rw [h1, Lib.N76_1Fin.circleTest_apply h.1 h.2, Lib.N76_1Fin.circleTest_apply h'.1 h'.2]
    exact kernel_trans τ z r w
  · have h' : ¬(0 < r ∧ Metric.closedBall (z + τ) (r + ((n : ℝ) + 1)⁻¹) ⊆ points quantumStrip) := fun h' => h ⟨h'.1, (ball_trans τ).1 h'.2⟩
    rw [ite_eq_right h, ite_eq_right h']

theorem quantumCircle_trans (τ : ℝ) (g : Fld quantumStrip) (z : ℂ) (r : ℝ) :
    quantumCircle (tr τ g) z r = quantumCircle g (z + τ) r := by
  unfold quantumCircle
  congr 1
  funext n
  exact circleTerm_trans τ g z r n

/-! ## The area -/

/-- `z ↦ z - τ`. -/
def back (τ : ℝ) : ℂ ≃ₜ ℂ := Homeomorph.subRight (τ : ℂ)

theorem back_strip (τ : ℝ) : back τ ⁻¹' points quantumStrip = points quantumStrip := by
  ext z
  show z - τ ∈ points quantumStrip ↔ z ∈ points quantumStrip
  rw [← trans_strip τ, sub_add_cancel]

theorem localArea_trans (γ τ : ℝ) (g : Fld quantumStrip) (ε : ℝ) : localArea γ (tr τ g) ε = (localArea γ g ε).map (back τ) := by
  have hm : Measurable (back τ) := (back τ).continuous.measurable
  have hp : MeasurePreserving (back τ) (volume : Measure ℂ) volume := measurePreserving_sub_right volume (τ : ℂ)
  ext S hS
  rw [Measure.map_apply hm hS]
  unfold localArea weight
  rw [withDensity_apply _ hS, withDensity_apply _ (hm hS), Measure.restrict_restrict hS, Measure.restrict_restrict (hm hS)]
  have h1 := hp.setLIntegral_comp_preimage_emb (back τ).measurableEmbedding
    (fun z => ENNReal.ofReal (ε ^ (γ ^ 2 / 2) * Real.exp (γ * quantumCircle (tr τ g) z ε)))
    (S ∩ {z | Metric.closedBall z ε ⊆ points quantumStrip})
  have h2 : back τ ⁻¹' (S ∩ {z | Metric.closedBall z ε ⊆ points quantumStrip}) =
      back τ ⁻¹' S ∩ {z | Metric.closedBall z ε ⊆ points quantumStrip} := by
    ext z
    refine and_congr_right fun _ => ?_
    show Metric.closedBall (z - τ) ε ⊆ points quantumStrip ↔ Metric.closedBall z ε ⊆ points quantumStrip
    rw [← ball_trans τ, sub_add_cancel]
  rw [← h1, h2]
  refine lintegral_congr fun z => ?_
  rw [quantumCircle_trans, show back τ z + τ = z from sub_add_cancel z _]

theorem areaLimit_trans {γ : ℝ} (τ : ℝ) {g : Fld quantumStrip} (hne : areaLimit γ g ≠ 0) :
    areaLimit γ (tr τ g) = (areaLimit γ g).map (back τ) := by
  have h := dyadicMeasure_homeo (U := points quantumStrip) (back τ) quantumStrip.isOpen (back_strip τ) hne
  unfold areaLimit at h ⊢
  rw [← h]
  congr 1
  funext ε
  exact localArea_trans γ τ g ε

theorem AreaLimit_trans {γ : ℝ} (τ : ℝ) {g : Fld quantumStrip} {μ : Measure ℂ} (H : AreaLimit γ g μ) : AreaLimit γ (tr τ g) (μ.map (back τ)) := by
  have h := vague_homeo (back τ) (back_strip τ) H
  unfold AreaLimit
  rwa [show localArea γ (tr τ g) = fun ε => (localArea γ g ε).map (back τ) from funext (localArea_trans γ τ g)]

/-! ## The median -/

theorem map_back_univ (τ : ℝ) (μ : Measure ℂ) : μ.map (back τ) univ = μ univ := by
  rw [(back τ).measurableEmbedding.map_apply, preimage_univ]

theorem median_trans (τ : ℝ) (μ : Measure ℂ) (x : ℝ) : smoothedMedianAt (μ.map (back τ)) x ↔ smoothedMedianAt μ (x + τ) := by
  have h : Disk.smooth₁ (μ.map (back τ)) (Iic x) = Disk.smooth₁ μ (Iic (x + τ)) := by
    rw [Disk.smooth_apply _ measurableSet_Iic, Disk.smooth_apply _ measurableSet_Iic, (back τ).measurableEmbedding.lintegral_map]
    refine lintegral_congr fun z => congrArg _ ?_
    ext y
    show (z - τ).re + y ≤ x ↔ z.re + y ≤ x + τ
    rw [Complex.sub_re, Complex.ofReal_re]
    constructor <;> intro h <;> linarith
  show Disk.smooth₁ _ _ = _ ↔ Disk.smooth₁ _ _ = _
  rw [h, map_back_univ]

theorem med_trans (τ : ℝ) {μ : Measure ℂ} (h : μ univ ∈ Ioo 0 ⊤) : Disk.med (μ.map (back τ)) = Disk.med μ - τ :=
  Disk.med_eq (by rwa [map_back_univ]) ((median_trans τ μ _).2 (by rw [sub_add_cancel]; exact Disk.med_spec h))

theorem ne_zero_of {μ : Measure ℂ} (h : μ univ ∈ Ioo 0 ⊤) : μ ≠ 0 := fun h0 => by rw [h0] at h; exact lt_irrefl _ h.1

/-- **The centering forgets a translation.** -/
theorem center_trans {γ : ℝ} (τ : ℝ) {g : Fld quantumStrip} (h : areaLimit γ g univ ∈ Ioo 0 ⊤) :
    centerDiskAtMedian γ (tr τ g) = centerDiskAtMedian γ g := by
  rw [center_tr, center_tr, areaLimit_trans τ (ne_zero_of h), med_trans τ h, tr_tr]
  congr 1; ring

/-- The centered field is centered. -/
theorem centered_center {γ : ℝ} {g : Fld quantumStrip} (H : AreaLimit γ g (areaLimit γ g)) (h : areaLimit γ g univ ∈ Ioo 0 ⊤) :
    centeredStrip γ (centerDiskAtMedian γ g) := by
  rw [center_tr]
  refine ⟨?_, ?_, ?_⟩
  · rw [areaLimit_trans _ (ne_zero_of h)]; exact AreaLimit_trans _ H
  · rw [areaLimit_trans _ (ne_zero_of h), map_back_univ]; exact h
  · rw [areaLimit_trans _ (ne_zero_of h)]
    exact (median_trans _ _ _).2 (by rw [zero_add]; exact Disk.med_spec h)

end MoT.Weld.Labelled
