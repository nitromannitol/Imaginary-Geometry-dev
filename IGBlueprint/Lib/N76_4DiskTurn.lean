import IGBlueprint.Lib.N76_4Turn
import IGBlueprint.Lib.N76_1CircleRead
import IGBlueprint.Lib.N76_1
import IGBlueprint.Lib.N25_2FieldBasics

/-! Node 76.4: the disk law of a bead is invariant under turning the bead. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4Turn

open IGBlueprint.Lib.N76_4 IGBlueprint.Lib.N76_1CircleRead

/-- The turned field. -/
abbrev turn (h : Fld quantumStrip) : Fld quantumStrip := stripShore h .left

theorem circleKernel_turn (t : ℝ) (z : ℂ) (r : ℝ) (w : ℂ) :
    circleKernel t (z, r) (reflectC w) = circleKernel t (reflectC z, r) w := by
  unfold circleKernel
  rw [← Real.circleAverage_neg_radius (c := reflectC z)]
  unfold Real.circleAverage
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h : w - circleMap (reflectC z) (-r) θ = -(reflectC w - circleMap z r θ) := by
    simp only [circleMap, reflectC]
    push_cast
    ring
  have hb : ∀ u : ℂ, scaledBump t (-u) = scaledBump t u := fun u => by
    simp only [scaledBump, neg_div, norm_neg]
  simp only [h, hb]

theorem ball_turn {z : ℂ} {ρ : ℝ} (h : closedBall z ρ ⊆ points quantumStrip) :
    closedBall (reflectC z) ρ ⊆ points quantumStrip := by
  intro w hw
  have h1 : reflectC w ∈ closedBall z ρ := by
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    have : reflectC w - z = -(w - reflectC z) := by
      unfold reflectC
      ring
    rwa [this, norm_neg]
  exact (reflectC_mem_iff w).1 (h h1)

theorem ball_turn_iff (z : ℂ) (ρ : ℝ) :
    closedBall (reflectC z) ρ ⊆ points quantumStrip ↔ closedBall z ρ ⊆ points quantumStrip :=
  ⟨fun h => by simpa only [reflectC_reflectC] using ball_turn h, ball_turn⟩

theorem circleTerm_turn (h : Fld quantumStrip) (z : ℂ) (r : ℝ) (n : ℕ) :
    circleTerm (turn h) z r n = circleTerm h (reflectC z) r n := by
  obtain ⟨Q, hQ, happ, -⟩ := turn_test
  unfold circleTerm
  simp only [ball_turn_iff]
  refine if_ctx_congr Iff.rfl (fun hg => ?_) fun _ => rfl
  have ht : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have hval : ∀ (y : ℂ), closedBall y (r + ((n : ℝ) + 1)⁻¹) ⊆ points quantumStrip → ∀ w,
      circleTest (U := quantumStrip) y r n w = circleKernel ((n : ℝ) + 1)⁻¹ (y, r) w := by
    intro y hy w
    have hs := circleKernel_support ht (y, r)
    rw [abs_of_pos hg.1] at hs
    change asTest quantumStrip (circleKernel ((n : ℝ) + 1)⁻¹ (y, r)) w = _
    exact Classical.epsilon_spec (show ∃ ψ : Test quantumStrip, ∀ v,
        ψ v = circleKernel ((n : ℝ) + 1)⁻¹ (y, r) v from
      ⟨⟨circleKernel ((n : ℝ) + 1)⁻¹ (y, r), circleKernel_smooth ht _, circleKernel_compact ht _,
        hs.trans hy⟩, fun _ => rfl⟩) w
  have he : Q (circleTest (U := quantumStrip) z r n) =
      circleTest (U := quantumStrip) (reflectC z) r n := by
    refine DFunLike.ext _ _ fun w => ?_
    rw [hQ, hval z hg.2, hval _ ((ball_turn_iff z _).2 hg.2), circleKernel_turn]
  change stripShore h .left _ = _
  rw [happ, he]

theorem quantumCircle_turn (h : Fld quantumStrip) (z : ℂ) (r : ℝ) :
    quantumCircle (turn h) z r = quantumCircle h (reflectC z) r := by
  unfold quantumCircle
  exact congrArg _ (funext fun n => circleTerm_turn h z r n)

theorem measurable_reflectC : Measurable reflectC := by
  unfold reflectC
  fun_prop

theorem localArea_turn (γ : ℝ) (h : Fld quantumStrip) (ε : ℝ) :
    localArea γ (turn h) ε = (localArea γ h ε).map reflectC := by
  set S : Set ℂ := {z | closedBall z ε ⊆ points quantumStrip} with hS
  set g : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (ε ^ (γ ^ 2 / 2) *
    Real.exp (γ * quantumCircle h z ε)) with hg
  have hgm : Measurable g := by
    have hq : Measurable fun z : ℂ => quantumCircle h z ε :=
      (IGBlueprint.Lib.N76_1Readings.measurable_quantumCircle quantumStrip).comp
        (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    exact (((hq.const_mul γ).exp).const_mul _).ennreal_ofReal
  have h1 : localArea γ h ε = (volume.restrict S).withDensity g := rfl
  have h2 : localArea γ (turn h) ε = (volume.restrict S).withDensity (g ∘ reflectC) := by
    unfold localArea weight
    simp only [quantumCircle_turn]
    rfl
  have hpre : reflectC ⁻¹' S = S := Set.ext fun z => ball_turn_iff z ε
  have hmp : MeasurePreserving reflectC (volume : Measure ℂ) volume :=
    Measure.measurePreserving_sub_left volume ((π : ℂ) * Complex.I)
  have hmS : MeasurableSet S := by
    have h := IGBlueprint.Lib.N76_1ReadBasics.measurableSet_ball_inside quantumStrip.isOpen
    exact (measurable_id.prodMk (measurable_const (a := ε))) h
  have hmr : (volume.restrict S).map reflectC = volume.restrict S := by
    have := (hmp.restrict_preimage hmS).map_eq
    rwa [hpre] at this
  rw [h1, h2]
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply measurable_reflectC hs, withDensity_apply _ hs,
    withDensity_apply _ (measurable_reflectC hs)]
  have h6 := setLIntegral_map (μ := volume.restrict S) hs
    (hgm.comp measurable_reflectC) measurable_reflectC
  rw [hmr] at h6
  have h7 : (fun x => (g ∘ reflectC) (reflectC x)) = g := by
    funext x
    simp only [Function.comp_apply, reflectC_reflectC]
  rw [h7] at h6
  exact h6

theorem areaLimit_turn {γ : ℝ} {h : Fld quantumStrip} {μ : Measure ℂ}
    (hμ : AreaLimit γ h μ) : AreaLimit γ (turn h) (μ.map reflectC) := by
  obtain ⟨h0, hK, hf⟩ := hμ
  have hS : MeasurableSet (points quantumStrip) := quantumStrip.isOpen.measurableSet
  have hpre : reflectC ⁻¹' points quantumStrip = points quantumStrip :=
    Set.ext fun z => reflectC_mem_iff z
  have hinv : Function.Involutive reflectC := reflectC_reflectC
  have hcont : Continuous reflectC := by
    unfold reflectC
    fun_prop
  refine ⟨?_, fun B hB hBc => ?_, fun f hfc hfs hft => ?_⟩
  · rw [Measure.map_apply measurable_reflectC hS.compl, preimage_compl, hpre]
    exact h0
  · rw [Measure.map_apply measurable_reflectC hBc.measurableSet]
    have he : reflectC ⁻¹' B = reflectC '' B :=
      (congrFun (Set.image_eq_preimage_of_inverse hinv.leftInverse hinv.rightInverse) B).symm
    rw [he]
    exact hK _ (image_subset_iff.2 (by rw [hpre]; exact hB)) (hBc.image hcont)
  · have hfc' : Continuous (f ∘ reflectC) := hfc.comp hcont
    have hfs' : HasCompactSupport (f ∘ reflectC) :=
      hfs.comp_homeomorph (Homeomorph.subLeft ((π : ℂ) * Complex.I))
    have hft' : tsupport (f ∘ reflectC) ⊆ points quantumStrip := by
      refine (tsupport_comp_subset_preimage f hcont).trans ?_
      exact (preimage_mono hft).trans hpre.subset
    have h1 := hf _ hfc' hfs' hft'
    have hI : ∀ ρ : Measure ℂ, ∫ x, f x ∂(ρ.map reflectC) = ∫ x, (f ∘ reflectC) x ∂ρ :=
      fun ρ => integral_map measurable_reflectC.aemeasurable hfc.aestronglyMeasurable
    simp only [localArea_turn, hI]
    exact h1

/-- The smoothed median of a finite nonzero measure on the line. -/
theorem median_unique (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ν ≠ 0) :
    ∃! y, (ν.conv (gaussianReal 0 1)) (Iic y) = ν univ / 2 := by
  set l := ν.conv (gaussianReal 0 1) with hl
  haveI : IsFiniteMeasure l := by
    rw [hl]
    infer_instance
  have hap : ∀ s : Set ℝ, MeasurableSet s →
      l s = ∫⁻ x, gaussianReal 0 1 ((fun t => x + t) ⁻¹' s) ∂ν := by
    intro s hs
    rw [← lintegral_indicator_one hs, hl, Measure.lintegral_conv (measurable_one.indicator hs)]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_indicator_one (measurable_const_add x hs)]
    rfl
  haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  haveI : NullSingletonClass l := by
    refine ⟨fun y => ?_⟩
    rw [hap _ (measurableSet_singleton y)]
    have : ∀ x : ℝ, gaussianReal 0 1 ((fun t => x + t) ⁻¹' {y}) = 0 := by
      intro x
      refine Set.Subsingleton.measure_zero (fun a ha b hb => ?_) _
      simp only [mem_preimage, mem_singleton_iff] at ha hb
      linarith
    simp only [this, lintegral_zero]
  have huniv : l univ = ν univ := by
    rw [hap _ MeasurableSet.univ]
    simp
  have hpos : 0 < ν univ := pos_iff_ne_zero.2 (Measure.measure_univ_ne_zero.2 hν)
  have hIoc : ∀ a b : ℝ, a < b → 0 < l (Ioc a b) := by
    intro a b hab
    rw [hap _ measurableSet_Ioc]
    have hg : ∀ x : ℝ, 0 < gaussianReal 0 1 ((fun t => x + t) ⁻¹' Ioc a b) := by
      intro x
      rw [preimage_const_add_Ioc, pos_iff_ne_zero]
      intro h0
      have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0)) h0
      rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
      linarith
    have hm : Measurable fun x : ℝ => gaussianReal 0 1 ((fun t => x + t) ⁻¹' Ioc a b) :=
      measurable_measure_prodMk_left (ν := gaussianReal 0 1)
        (measurable_add (measurableSet_Ioc (a := a) (b := b)))
    rw [lintegral_pos_iff_support hm]
    have : Function.support (fun x : ℝ => gaussianReal 0 1 ((fun t => x + t) ⁻¹' Ioc a b))
        = univ := eq_univ_of_forall fun x => (hg x).ne'
    rw [this]
    exact hpos
  set F : ℝ → ℝ := fun y => l.real (Iic y) with hF
  have hstrict : StrictMono F := by
    intro a b hab
    have he : l (Iic b) = l (Iic a) + l (Ioc a b) := by
      rw [← measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, Iic_union_Ioc_eq_Iic hab.le]
    refine ENNReal.toReal_strict_mono (measure_ne_top _ _) ?_
    rw [he]
    exact ENNReal.lt_add_right (measure_ne_top _ _) (hIoc a b hab).ne'
  have hcont : Continuous F := by
    have hp := intervalIntegral.continuous_primitive (μ := l) (f := fun _ => (1 : ℝ))
      (fun _ _ => intervalIntegrable_const) 0
    have he : F = fun y => F 0 + ∫ _ in (0 : ℝ)..y, (1 : ℝ) ∂l := by
      funext y
      have hsum : ∀ a b : ℝ, a ≤ b → F b = F a + l.real (Ioc a b) := by
        intro a b hab
        simp only [hF]
        rw [← measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
          Iic_union_Ioc_eq_Iic hab]
      rw [intervalIntegral.integral_const', smul_eq_mul, mul_one]
      rcases le_total 0 y with h | h
      · rw [Ioc_eq_empty (not_lt.2 h), measureReal_empty, sub_zero]
        exact hsum 0 y h
      · rw [Ioc_eq_empty (not_lt.2 h), measureReal_empty, zero_sub, hsum y 0 h]
        ring
    rw [he]
    exact continuous_const.add hp
  set c : ℝ := (ν univ / 2).toReal with hc
  have htop : ν univ ≠ ⊤ := measure_ne_top _ _
  have hhalf : ν univ / 2 ≠ ⊤ := (ENNReal.div_lt_top htop two_ne_zero).ne
  have hcpos : 0 < c :=
    ENNReal.toReal_pos (ENNReal.div_ne_zero.2 ⟨hpos.ne', ENNReal.ofNat_ne_top⟩) hhalf
  have hclt : c < (ν univ).toReal :=
    ENNReal.toReal_strict_mono htop (ENNReal.half_lt_self hpos.ne' htop)
  have hbot : Tendsto F atBot (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atBot (μ := l) (s := fun y : ℝ => Iic y)
      (fun _ => measurableSet_Iic.nullMeasurableSet) (fun _ _ h => Iic_subset_Iic.2 h)
      ⟨0, measure_ne_top _ _⟩
    have he : ⋂ y : ℝ, Iic y = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have := mem_iInter.1 hx (x - 1)
      simp only [mem_Iic] at this
      linarith
    rw [he, measure_empty] at h1
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  have htopF : Tendsto F atTop (𝓝 (ν univ).toReal) := by
    have h1 := tendsto_measure_Iic_atTop (α := ℝ) l
    rw [huniv] at h1
    exact (ENNReal.tendsto_toReal htop).comp h1
  obtain ⟨a, ha⟩ := (hbot.eventually_lt_const hcpos).exists
  obtain ⟨b, hb⟩ := (htopF.eventually_const_lt hclt).exists
  obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨a, ha.le⟩ ⟨b, hb.le⟩
  have hiff : ∀ y, l (Iic y) = ν univ / 2 ↔ F y = c := fun y =>
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hhalf).symm
  exact ⟨y, (hiff y).2 hy, fun y' hy' => hstrict.injective (((hiff y').1 hy').trans hy.symm)⟩

theorem conv_neg_Iic (ν : Measure ℝ) [IsFiniteMeasure ν] (y : ℝ) :
    ((ν.map Neg.neg).conv (gaussianReal 0 1)) (Iic y) =
      (ν.conv (gaussianReal 0 1)) (Ici (-y)) := by
  have hap : ∀ (ρ : Measure ℝ) [SFinite ρ] (s : Set ℝ), MeasurableSet s →
      (ρ.conv (gaussianReal 0 1)) s =
        ∫⁻ x, gaussianReal 0 1 ((fun t => x + t) ⁻¹' s) ∂ρ := by
    intro ρ _ s hs
    rw [← lintegral_indicator_one hs, Measure.lintegral_conv (measurable_one.indicator hs)]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_indicator_one (measurable_const_add x hs)]
    rfl
  rw [hap _ _ measurableSet_Iic, hap _ _ measurableSet_Ici]
  have hm : Measurable fun x : ℝ => gaussianReal 0 1 ((fun t => x + t) ⁻¹' Iic y) :=
    measurable_measure_prodMk_left (ν := gaussianReal 0 1)
      (measurable_add (measurableSet_Iic (a := y)))
  rw [lintegral_map hm measurable_neg]
  refine lintegral_congr fun x => ?_
  have hsym : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  conv_lhs => rw [← hsym]
  rw [Measure.map_apply measurable_neg (measurable_const_add _ measurableSet_Iic)]
  congr 1
  ext t
  simp only [mem_preimage, mem_Iic, mem_Ici]
  constructor <;> intro h <;> linarith

theorem median_turn (μ : Measure ℂ) (hμ : μ univ ∈ Ioo 0 ⊤) :
    Classical.epsilon (smoothedMedianAt (μ.map reflectC)) =
      -Classical.epsilon (smoothedMedianAt μ) := by
  haveI : IsFiniteMeasure μ := ⟨hμ.2⟩
  set ν := μ.map Complex.re with hν
  have hνu : ν univ = μ univ := by
    rw [hν, Measure.map_apply Complex.measurable_re MeasurableSet.univ, preimage_univ]
  have hν0 : ν ≠ 0 := by
    rw [← Measure.measure_univ_ne_zero, hνu]
    exact hμ.1.ne'
  have hmap : (μ.map reflectC).map Complex.re = ν.map Neg.neg := by
    rw [hν, Measure.map_map Complex.measurable_re measurable_reflectC,
      Measure.map_map measurable_neg Complex.measurable_re]
    exact congrArg (fun f => μ.map f) (funext fun z => re_reflectC z)
  have htot : (μ.map reflectC) univ = ν univ := by
    rw [Measure.map_apply measurable_reflectC MeasurableSet.univ, preimage_univ, hνu]
  have hex := median_unique ν hν0
  have h1 : smoothedMedianAt μ (Classical.epsilon (smoothedMedianAt μ)) := by
    refine Classical.epsilon_spec (p := smoothedMedianAt μ) ?_
    obtain ⟨y, hy, -⟩ := hex
    exact ⟨y, hy.trans (by rw [hνu])⟩
  have hiff : ∀ x, smoothedMedianAt (μ.map reflectC) x ↔ smoothedMedianAt μ (-x) := by
    intro x
    unfold smoothedMedianAt
    rw [hmap, htot, conv_neg_Iic, ← hν, ← hνu]
    set l := ν.conv (gaussianReal 0 1) with hl
    haveI : IsFiniteMeasure l := by
      rw [hl]
      infer_instance
    haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hsing : l {-x} = 0 := by
      rw [← lintegral_indicator_one (measurableSet_singleton _), hl,
        Measure.lintegral_conv (measurable_one.indicator (measurableSet_singleton _))]
      have : ∀ a : ℝ, ∫⁻ b, ({-x} : Set ℝ).indicator 1 (a + b) ∂(gaussianReal 0 1) = 0 := by
        intro a
        have e : (fun b : ℝ => ({-x} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) (a + b)) =
            ({-x - a} : Set ℝ).indicator 1 := by
          funext b
          have : a + b = -x ↔ b = -x - a := by
            constructor <;> intro h <;> linarith
          simp only [indicator_apply, mem_singleton_iff, this, Pi.one_apply]
        rw [e, lintegral_indicator_one (measurableSet_singleton _), measure_singleton]
      simp only [this, lintegral_zero]
    have huniv : l univ = ν univ := by
      rw [hl, Measure.conv, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
        ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := gaussianReal 0 1), mul_one]
    have hsplit : l (Ici (-x)) = ν univ - l (Iic (-x)) := by
      have he : l (Iio (-x)) = l (Iic (-x)) := by
        refine le_antisymm (measure_mono Iio_subset_Iic_self) ?_
        rw [← Iio_union_right]
        exact (measure_union_le _ _).trans (by rw [hsing, add_zero])
      rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _), he, huniv]
    rw [hsplit]
    have htop : ν univ ≠ ⊤ := by
      rw [hνu]
      exact hμ.2.ne
    have hle : l (Iic (-x)) ≤ ν univ := huniv ▸ measure_mono (subset_univ _)
    constructor
    · intro h
      have h2 : ν univ - (ν univ - l (Iic (-x))) = ν univ - ν univ / 2 := by rw [h]
      rwa [ENNReal.sub_sub_cancel htop hle, ENNReal.sub_half htop] at h2
    · intro h
      rw [h, ENNReal.sub_half htop]
  have h2 : smoothedMedianAt (μ.map reflectC)
      (Classical.epsilon (smoothedMedianAt (μ.map reflectC))) := by
    refine Classical.epsilon_spec (p := smoothedMedianAt (μ.map reflectC)) ⟨_, (hiff _).2
      (by rwa [neg_neg])⟩
  have h3 := (hiff _).1 h2
  have h4 := hex.unique (y₁ := -Classical.epsilon (smoothedMedianAt (μ.map reflectC)))
    (y₂ := Classical.epsilon (smoothedMedianAt μ)) (h3.trans (by rw [hνu])) (h1.trans (by rw [hνu]))
  rw [← h4, neg_neg]

end IGBlueprint.Lib.N76_4Turn
