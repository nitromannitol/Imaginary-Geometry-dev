import IGBlueprint.Lib.N76_4DiskTurn

/-! Node 76.4: the law of a bead disk is invariant under turning the disk. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4Turn

open IGBlueprint.Lib.N76_4

theorem add_real (m : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ => z + m) (points quantumStrip) ∧
    InjOn (fun z : ℂ => z + m) (points quantumStrip) ∧
    MapsTo (fun z : ℂ => z + m) (points quantumStrip) (points quantumStrip) := by
  refine ⟨by fun_prop, fun a _ b _ h => add_right_cancel h, fun z hz => ?_⟩
  rw [IGBlueprint.Lib.N76_1Readings.points_strip] at hz ⊢
  simpa only [stripArea, mem_setOf_eq, Complex.add_im, Complex.ofReal_im, add_zero] using hz

theorem turn_eq (h : Fld quantumStrip) :
    turn h = pullAdd quantumStrip reflectC (fun _ => 0) h := by
  unfold turn stripShore
  rw [if_pos rfl]
  rfl

theorem center_turn (γ : ℝ) (k : Fld quantumStrip)
    (h1 : AreaLimit γ k (areaLimit γ k)) (h2 : areaLimit γ k univ ∈ Ioo 0 ⊤)
    (h3 : AreaLimit γ (turn k) (areaLimit γ (turn k))) :
    turn (centerDiskAtMedian γ k) = centerDiskAtMedian γ (turn k) := by
  have ha : areaLimit γ (turn k) = (areaLimit γ k).map reflectC :=
    IGBlueprint.Lib.N76_1.vague_unique quantumStrip.isOpen h3 (areaLimit_turn h1)
  have hu : areaLimit γ (turn k) univ = areaLimit γ k univ := by
    rw [ha, Measure.map_apply measurable_reflectC MeasurableSet.univ, preimage_univ]
  set m : ℝ := Classical.epsilon (smoothedMedianAt (areaLimit γ k)) with hm
  have h4 : centerDiskAtMedian γ k =
      pullAdd quantumStrip (fun z => z + (m : ℂ)) (fun _ => 0) k := by
    unfold centerDiskAtMedian
    simp only [if_pos h2]
    rfl
  have h5 : centerDiskAtMedian γ (turn k) =
      pullAdd quantumStrip (fun z => z + ((-m : ℝ) : ℂ)) (fun _ => 0) (turn k) := by
    unfold centerDiskAtMedian
    have h2' : areaLimit γ (turn k) univ ∈ Ioo 0 ⊤ := hu ▸ h2
    simp only [if_pos h2']
    rw [ha, median_turn _ h2, ← hm]
  have hrd : DifferentiableOn ℂ reflectC (points quantumStrip) := by
    unfold reflectC
    fun_prop
  have hri : InjOn reflectC (points quantumStrip) := fun a _ b _ h => by
    have := congrArg reflectC h
    rwa [reflectC_reflectC, reflectC_reflectC] at this
  obtain ⟨d1, i1, m1⟩ := add_real m
  obtain ⟨d2, i2, m2⟩ := add_real (-m)
  rw [h5, h4, turn_eq, turn_eq]
  rw [N4_6FieldCompose.pullAdd_comp (U := quantumStrip) (V := quantumStrip) (W := quantumStrip)
      d1 i1 m1 continuousOn_const hrd hri reflectC_mapsTo continuousOn_const,
    N4_6FieldCompose.pullAdd_comp (U := quantumStrip) (V := quantumStrip) (W := quantumStrip)
      hrd hri reflectC_mapsTo continuousOn_const d2 i2 m2 continuousOn_const]
  congr 1
  funext z
  simp only [Function.comp_apply, reflectC]
  push_cast
  ring

/-- The sample of the turned disk: the two legs are exchanged and the lateral field turned. -/
def swapSample (z : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × Fld quantumStrip × ℝ) :=
  Prod.map Prod.swap (Prod.map turn id) z

theorem measurable_swapSample : Measurable swapSample :=
  measurable_swap.prodMap (measurable_turn.prodMap measurable_id)

theorem uncentered_turn (z : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × Fld quantumStrip × ℝ)
    (h1 : z.1.1 0 = 0) (h2 : z.1.2 0 = 0) :
    uncenteredDisk (swapSample z) = turn (uncenteredDisk z) := by
  obtain ⟨⟨x, y⟩, g, c⟩ := z
  dsimp only at h1 h2
  obtain ⟨Q, hQ, happ, hint⟩ := turn_test
  set F : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ) → ℂ → ℝ := fun a b u =>
    c - (if 0 ≤ u.re then a u.re.toNNReal else b (-u.re).toNNReal) with hF
  have hcont : ∀ a b : C(ℝ≥0, ℝ), a 0 = 0 → b 0 = 0 → Continuous (F a b) := by
    intro a b ha hb
    have e : F a b = fun u => c - (a u.re.toNNReal + b (-u.re).toNNReal) := by
      funext u
      simp only [hF]
      split_ifs with h
      · rw [Real.toNNReal_of_nonpos (neg_nonpos.2 h), hb, add_zero]
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge h), ha, zero_add]
    rw [e]
    have hr : Continuous fun u : ℂ => u.re.toNNReal :=
      continuous_real_toNNReal.comp Complex.continuous_re
    have hl : Continuous fun u : ℂ => (-u.re).toNNReal :=
      continuous_real_toNNReal.comp Complex.continuous_re.neg
    exact continuous_const.sub ((a.continuous.comp hr).add (b.continuous.comp hl))
  have hrefl : ∀ u, F x y (reflectC u) = F y x u := by
    intro u
    have e : ∀ a b : C(ℝ≥0, ℝ), a 0 = 0 → b 0 = 0 → ∀ v : ℂ,
        F a b v = c - (a v.re.toNNReal + b (-v.re).toNNReal) := by
      intro a b ha hb v
      simp only [hF]
      split_ifs with h
      · rw [Real.toNNReal_of_nonpos (neg_nonpos.2 h), hb, add_zero]
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge h), ha, zero_add]
    rw [e x y h1 h2, e y x h2 h1, re_reflectC, neg_neg, add_comm]
  have hreg : ∀ a b : C(ℝ≥0, ℝ), a 0 = 0 → b 0 = 0 → ∀ φ : Test quantumStrip,
      regular quantumStrip (F a b) φ = ∫ v, F a b v * φ v := fun a b ha hb φ =>
    IGBlueprint.Lib.N25_2.regular_apply
      ((hcont a b ha hb).continuousOn.locallyIntegrableOn quantumStrip.isOpen.measurableSet) φ
  have hr : turn (regular quantumStrip (F x y)) = regular quantumStrip (F y x) := by
    refine DFunLike.ext _ _ fun φ => ?_
    change stripShore _ .left φ = _
    rw [happ, hreg x y h1 h2, hint, hreg y x h2 h1]
    simp only [hrefl]
  change turn g + regular quantumStrip (F y x) =
    turn (g + regular quantumStrip (F x y))
  rw [← hr]
  refine DFunLike.ext _ _ fun φ => ?_
  change stripShore g .left φ + stripShore (regular quantumStrip (F x y)) .left φ =
    stripShore (g + regular quantumStrip (F x y)) .left φ
  rw [happ, happ, happ]
  rfl

/-- The law of the bead disk is invariant under turning. -/
theorem disk_turn (γ W : ℝ) (hdisk : DiskReadings γ W) (N : Measure (Fld quantumStrip))
    (hN : diskHeightLaw γ W N) : N.map turn = N := by
  obtain ⟨X, G, hX, hG, rfl⟩ := hN
  obtain ⟨hu, hc, hread, -⟩ := hdisk
  haveI := hX.1
  haveI := hG.1
  haveI : SFinite (weight volume
      (fun c : ℝ => (γ / 2) * Real.exp (-(γ / 2 - W / γ) * c))) := by
    unfold weight
    infer_instance
  set D := diskSamples γ W X G with hD
  have hσ : D.map swapSample = D := by
    have e : swapSample = Prod.map Prod.swap (Prod.map turn id) := rfl
    simp only [hD, diskSamples, e]
    rw [← Measure.map_prod_map _ _ measurable_swap (measurable_turn.prodMap measurable_id),
      Measure.prod_swap, ← Measure.map_prod_map _ _ measurable_turn measurable_id,
      lateral_turn G hG, Measure.map_id]
  have h0 : ∀ᵐ x ∂X, x 0 = 0 := hX.2.1.mono fun x hx => hx.2.1
  have hz : ∀ᵐ z ∂D, z.1.1 0 = 0 ∧ z.1.2 0 = 0 := by
    have h2 : ∀ᵐ p ∂(X.prod X), p.1 0 = 0 ∧ p.2 0 = 0 :=
      (Measure.quasiMeasurePreserving_fst.ae h0).and (Measure.quasiMeasurePreserving_snd.ae h0)
    rw [hD]
    unfold diskSamples
    exact Measure.quasiMeasurePreserving_fst.ae h2
  have r1 : ∀ᵐ z ∂D, StripReadings γ (uncenteredDisk z) := hread X G hX hG
  have r2 : ∀ᵐ z ∂D, StripReadings γ (uncenteredDisk (swapSample z)) :=
    ae_of_ae_map (p := fun w => StripReadings γ (uncenteredDisk w))
      measurable_swapSample.aemeasurable (by rw [hσ]; exact r1)
  have he : (fun z => turn (centerDiskAtMedian γ (uncenteredDisk z))) =ᵐ[D]
      fun z => centerDiskAtMedian γ (uncenteredDisk (swapSample z)) := by
    filter_upwards [hz, r1, r2] with z h0 h1 h2
    have e := uncentered_turn z h0.1 h0.2
    rw [e] at h2 ⊢
    exact center_turn γ _ h1.2.1 h1.2.2.2.1 h2.2.1
  calc (D.map (centerDiskAtMedian γ ∘ uncenteredDisk)).map turn
      = D.map (fun z => turn (centerDiskAtMedian γ (uncenteredDisk z))) :=
        Measure.map_map measurable_turn (hc.comp hu)
    _ = D.map (fun z => centerDiskAtMedian γ (uncenteredDisk (swapSample z))) :=
        Measure.map_congr he
    _ = (D.map swapSample).map (centerDiskAtMedian γ ∘ uncenteredDisk) :=
        (Measure.map_map (hc.comp hu) measurable_swapSample).symm
    _ = D.map (centerDiskAtMedian γ ∘ uncenteredDisk) := by rw [hσ]

end IGBlueprint.Lib.N76_4Turn
