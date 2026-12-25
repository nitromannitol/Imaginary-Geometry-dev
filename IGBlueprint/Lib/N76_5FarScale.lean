import IGBlueprint.Lib.N76_5Beadwindow
import IGBlueprint.Lib.N76_1FinTransport
import IGBlueprint.Lib.N76_1FinRead

/-! Lemma 76.5, far field: a constant added to a bead field scales the disk law, and the bead
intensity is invariant under the scaling of a wedge. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.N765

open IGBlueprint.Lib.N76_1CircleRead IGBlueprint.Lib.N76_1Fin

theorem far_circle_add {U : Window} (h : Fld U) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hb : closedBall z r ⊆ points U)
    (ht : Tendsto (fun n => h (circleTest (U := U) z r n)) atTop (𝓝 (quantumCircle h z r)))
    (s : ℝ) : quantumCircle (h + regular U (fun _ => s)) z r = quantumCircle h z r + s := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall z r).exists_cthickening_subset_open U.isOpen hb
  rw [cthickening_closedBall hδ.le hr.le] at hsub
  have hev : ∀ᶠ n : ℕ in atTop, closedBall z (r + ((n : ℝ) + 1)⁻¹) ⊆ points U := by
    have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    filter_upwards [h0.eventually_lt_const hδ] with n hn
    exact (closedBall_subset_closedBall (by linarith)).trans hsub
  have key : Tendsto (circleTerm (h + regular U (fun _ => s)) z r) atTop
      (𝓝 (quantumCircle h z r + s)) := by
    refine (ht.add_const s).congr' ?_
    filter_upwards [hev] with n hn
    have htn : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hval : ∀ w, circleTest (U := U) z r n w = circleKernel ((n : ℝ) + 1)⁻¹ (z, r) w := by
      intro w
      have hs := circleKernel_support htn (z, r)
      rw [abs_of_pos hr] at hs
      change asTest U (circleKernel ((n : ℝ) + 1)⁻¹ (z, r)) w = _
      exact Classical.epsilon_spec (show ∃ ψ : Test U, ∀ v,
          ψ v = circleKernel ((n : ℝ) + 1)⁻¹ (z, r) v from
        ⟨⟨circleKernel ((n : ℝ) + 1)⁻¹ (z, r), circleKernel_smooth htn _,
          circleKernel_compact htn _, hs.trans hn⟩, fun _ => rfl⟩) w
    have h1 : regular U (fun _ => s) (circleTest (U := U) z r n) = s := by
      rw [Lib.N25_2.regular_apply (locallyIntegrable_const _ |>.locallyIntegrableOn _)]
      simp_rw [hval]
      rw [integral_const_mul, IGBlueprint.Lib.N76_1Fin.integral_circleKernel htn, mul_one]
    unfold circleTerm
    rw [if_pos ⟨hr, hn⟩]
    change _ = h (circleTest (U := U) z r n) + regular U (fun _ => s) (circleTest (U := U) z r n)
    rw [h1]
  unfold quantumCircle at key ⊢
  exact scalarLimit_eq key

set_option maxHeartbeats 1600000 in
/-- A constant added to the field multiplies the area measure. -/
theorem far_area_add {U : Window} {γ : ℝ} {h : Fld U} (hc : CirclePatch h (points U))
    (hμ : AreaLimit γ h (areaLimit γ h)) (s : ℝ) :
    areaLimit γ (h + regular U (fun _ => s))
      = ENNReal.ofReal (Real.exp (γ * s)) • areaLimit γ h := by
  set μ := areaLimit γ h with hμdef
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ * s)) with hcdef
  set h' := h + regular U (fun _ => s) with hh'
  have hmq : ∀ (g : Fld U) (ε : ℝ), Measurable fun z : ℂ =>
      ENNReal.ofReal (ε ^ (γ ^ 2 / 2) * Real.exp (γ * quantumCircle g z ε)) := by
    intro g ε
    have hq : Measurable fun z : ℂ => quantumCircle g z ε :=
      (IGBlueprint.Lib.N76_1Readings.measurable_quantumCircle U).comp
        (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    exact (((hq.const_mul γ).exp).const_mul _).ennreal_ofReal
  have hK : ∀ K ⊆ points U, IsCompact K → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (localArea γ h' ε).restrict K = c • (localArea γ h ε).restrict K ∧ localArea γ h ε K < ⊤ := by
    intro K hKU hKc
    obtain ⟨δ, hδ, hcont, hp⟩ := hc K hKU hKc
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    set S : Set ℂ := {z | closedBall z ε ⊆ points U} with hS
    set g : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (ε ^ (γ ^ 2 / 2) *
      Real.exp (γ * quantumCircle h z ε)) with hg
    set g' : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (ε ^ (γ ^ 2 / 2) *
      Real.exp (γ * quantumCircle h' z ε)) with hg'
    have e1 : localArea γ h ε = (volume.restrict S).withDensity g := rfl
    have e2 : localArea γ h' ε = (volume.restrict S).withDensity g' := rfl
    have hae : g' =ᵐ[(volume.restrict S).restrict K] c • g := by
      refine (ae_restrict_mem hKc.measurableSet).mono fun z hz => ?_
      obtain ⟨hb, htd⟩ := hp z hz ε hε
      have hq := far_circle_add h hε.1 hb htd s
      simp only [hg, hg', Pi.smul_apply, smul_eq_mul, hcdef]
      rw [hh', hq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_add, Real.exp_add]
      congr 1
      ring
    constructor
    · rw [e1, e2, restrict_withDensity hKc.measurableSet, restrict_withDensity hKc.measurableSet,
        withDensity_congr_ae hae, withDensity_smul c (show Measurable g from hmq h ε)]
    · have hq : ContinuousOn (fun z : ℂ => quantumCircle h z ε) K :=
        hcont.comp (continuousOn_id.prodMk continuousOn_const) fun z hz => ⟨hz, hε⟩
      have hf : ContinuousOn
          (fun z : ℂ => ε ^ (γ ^ 2 / 2) * Real.exp (γ * quantumCircle h z ε)) K :=
        continuousOn_const.mul (hq.const_smul γ).rexp
      obtain ⟨M, hM⟩ := (hKc.image_of_continuousOn hf).bddAbove
      rw [e1, withDensity_apply _ hKc.measurableSet]
      refine lt_of_le_of_lt (setLIntegral_mono measurable_const fun z hz =>
        ENNReal.ofReal_le_ofReal (hM (mem_image_of_mem _ hz))) ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((Measure.restrict_apply_le S K).trans_lt hKc.measure_lt_top)
  have hdy : dyadicVague (points U) (localArea γ h') (c • μ) := by
    refine ⟨?_, fun B hB hBc => ?_, fun B hB hBc => ?_, fun f hf hfs hft => ?_⟩
    · rw [Measure.smul_apply, hμ.1, smul_zero]
    · rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hμ.2.1 B hB hBc)
    · filter_upwards [tendsto_dyadic.eventually (hK B hB hBc)] with n hn
      rw [← Measure.restrict_apply_self, hn.1, Measure.smul_apply, Measure.restrict_apply_self,
        smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hn.2
    · have h1 := ((hμ.2.2 f hf hfs hft).comp tendsto_dyadic).const_mul c.toReal
      rw [integral_smul_measure, smul_eq_mul]
      refine h1.congr' ?_
      filter_upwards [tendsto_dyadic.eventually (hK _ hft hfs)] with n hn
      have h0 : ∀ z ∉ tsupport f, f z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
      rw [Function.comp_apply,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport f)
          (μ := localArea γ h' ((2 : ℝ) ^ n)⁻¹) h0, hn.1, integral_smul_measure, smul_eq_mul,
        setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  exact dyadicMeasure_eq U.isOpen hdy

theorem far_median_smul (ν : Measure ℂ) {c : ℝ≥0∞} (h0 : c ≠ 0) (ht : c ≠ ⊤) :
    smoothedMedianAt (c • ν) = smoothedMedianAt ν := by
  funext x
  have e : ((c • ν).map Complex.re).conv (gaussianReal 0 1)
      = c • (ν.map Complex.re).conv (gaussianReal 0 1) := by
    unfold Measure.conv
    rw [Measure.map_smul _ Complex.measurable_re.aemeasurable, Measure.prod_smul_left,
      Measure.map_smul _ (show AEMeasurable (fun p : ℝ × ℝ => p.1 + p.2) _ from
        (measurable_fst.add measurable_snd).aemeasurable)]
  refine propext ?_
  unfold smoothedMedianAt
  rw [e, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_assoc]
  exact ENNReal.mul_right_inj h0 ht

/-- Centring commutes with adding a constant. -/
theorem far_center_add {γ : ℝ} {k : Fld quantumStrip} (hr : StripReadings γ k) (s : ℝ) :
    centerDiskAtMedian γ (k + regular quantumStrip (fun _ => s))
      = centerDiskAtMedian γ k + regular quantumStrip (fun _ => s) := by
  have ha := far_area_add hr.1 hr.2.1 s
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (γ * s)) with hc
  have h0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have ht : c ≠ ⊤ := ENNReal.ofReal_ne_top
  set m : ℝ := if areaLimit γ k univ ∈ Ioo 0 ⊤ then
    Classical.epsilon (smoothedMedianAt (areaLimit γ k)) else 0 with hm
  have e1 : centerDiskAtMedian γ k =
      pullAdd quantumStrip (fun z => z + (m : ℂ)) (fun _ => 0) k := rfl
  have e2 : centerDiskAtMedian γ (k + regular quantumStrip (fun _ => s)) =
      pullAdd quantumStrip (fun z => z + (m : ℂ)) (fun _ => 0)
        (k + regular quantumStrip (fun _ => s)) := by
    have hfin : (c • areaLimit γ k) univ ∈ Ioo 0 ⊤ ↔ areaLimit γ k univ ∈ Ioo 0 ⊤ := by
      rw [Measure.smul_apply, smul_eq_mul]
      refine and_congr ?_ ?_
      · rw [pos_iff_ne_zero, pos_iff_ne_zero, mul_ne_zero_iff, and_iff_right h0]
      · rw [lt_top_iff_ne_top, lt_top_iff_ne_top]
        refine not_congr ⟨fun h => ?_, fun h => ?_⟩
        · rcases ENNReal.mul_eq_top.1 h with ⟨-, h⟩ | ⟨h, -⟩
          exacts [h, absurd h ht]
        · rw [h, ENNReal.mul_top h0]
    have hmm : (if areaLimit γ (k + regular quantumStrip (fun _ => s)) univ ∈ Ioo 0 ⊤ then
        Classical.epsilon (smoothedMedianAt
          (areaLimit γ (k + regular quantumStrip (fun _ => s)))) else 0) = m := by
      rw [hm, ha]
      simp only [hfin, far_median_smul _ h0 ht]
    unfold centerDiskAtMedian
    simp only [hmm]
  obtain ⟨P, hP, hPk⟩ := pull_shift m
  rw [e2, e1]
  refine DFunLike.ext _ _ fun φ => ?_
  change _ = pullAdd quantumStrip (fun z => z + (m : ℂ)) (fun _ => 0) k φ
    + regular quantumStrip (fun _ => s) φ
  rw [hPk, hPk]
  change k (P φ) + regular quantumStrip (fun _ => s) (P φ) = _
  congr 1
  rw [Lib.N25_2.regular_apply (locallyIntegrable_const _ |>.locallyIntegrableOn _),
    Lib.N25_2.regular_apply (locallyIntegrable_const _ |>.locallyIntegrableOn _)]
  simp_rw [hP]
  rw [integral_const_mul, integral_const_mul, integral_sub_right_eq_self (fun z => φ z)]

theorem far_weight_shift (γ m s : ℝ) :
    (weight volume fun c => γ / 2 * Real.exp (-m * c)).map (· + s)
      = ENNReal.ofReal (Real.exp (m * s)) • weight volume fun c => γ / 2 * Real.exp (-m * c) := by
  set f : ℝ → ℝ≥0∞ := fun c => ENNReal.ofReal (γ / 2 * Real.exp (-m * c)) with hf
  have hfm : Measurable f := by rw [hf]; fun_prop
  have hft : ∀ c, f (c - s) = ENNReal.ofReal (Real.exp (m * s)) * f c := by
    intro c
    simp only [hf]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [show -m * (c - s) = m * s + -m * c by ring, Real.exp_add]
    ring
  unfold weight
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply (measurable_add_const s) hA, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ (hA.preimage (measurable_add_const s)), withDensity_apply _ hA,
    ← lintegral_indicator (hA.preimage (measurable_add_const s)), ← lintegral_indicator hA,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_sub_right_eq_self (((· + s) ⁻¹' A).indicator f) s]
  refine lintegral_congr fun c => ?_
  have hiff : c - s ∈ (· + s) ⁻¹' A ↔ c ∈ A := by rw [mem_preimage, sub_add_cancel]
  by_cases h : c ∈ A
  · rw [indicator_of_mem (hiff.2 h), indicator_of_mem h, hft]
  · rw [indicator_of_notMem (mt hiff.1 h), indicator_of_notMem h, mul_zero]

/-- **The disk law under a constant added to the field.** -/
theorem far_disk_scale {γ W : ℝ} (hdisk : DiskReadings γ W) {N : Measure (Fld quantumStrip)}
    (hN : diskHeightLaw γ W N) (s : ℝ) :
    N.map (fun k => k + regular quantumStrip (fun _ => s))
      = ENNReal.ofReal (Real.exp ((γ / 2 - W / γ) * s)) • N := by
  obtain ⟨X, G, hX, hG, e⟩ := hN
  have hXp := hX.1
  have hGp := hG.1
  set m := γ / 2 - W / γ with hm
  set w := weight volume (fun c : ℝ => γ / 2 * Real.exp (-m * c)) with hw
  have : SFinite w := by rw [hw]; unfold weight; infer_instance
  set F : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × Fld quantumStrip × ℝ → Fld quantumStrip :=
    centerDiskAtMedian γ ∘ uncenteredDisk with hF
  have hFm : Measurable F := hdisk.2.1.comp hdisk.1
  set A : Fld quantumStrip → Fld quantumStrip :=
    fun k => k + regular quantumStrip (fun _ => s) with hA
  have hAm : Measurable A := Lib.N25_2.measurable_add_fld _
  set T : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × Fld quantumStrip × ℝ
      → (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × Fld quantumStrip × ℝ :=
    Prod.map id (Prod.map id (· + s)) with hT
  have hTm : Measurable T := measurable_id.prodMap (measurable_id.prodMap (measurable_add_const s))
  have hD : diskSamples γ W X G = (X.prod X).prod (G.prod w) := rfl
  have hmp : MeasurePreserving MeasurableEquiv.prodAssoc (((X.prod X).prod G).prod w)
      (diskSamples γ W X G) := measurePreserving_prodAssoc (X.prod X) G w
  have h0X : ∀ᵐ x ∂X.prod X, x.1 0 = 0 ∧ x.2 0 = 0 := by
    have h : ∀ᵐ y ∂X, y 0 = 0 := hX.2.1.mono fun y hy => hy.2.1
    exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  have h0 : ∀ᵐ z ∂diskSamples γ W X G, z.1.1 0 = 0 ∧ z.1.2 0 = 0 := by
    rw [hD]
    exact Measure.quasiMeasurePreserving_fst.ae h0X
  have hae : (A ∘ F) =ᵐ[diskSamples γ W X G] (F ∘ T) := by
    filter_upwards [h0, hdisk.2.2.1 X G hX hG] with z hz hr
    have e1 : uncenteredDisk (T z) = uncenteredDisk z + regular quantumStrip (fun _ => s) := by
      change uncenteredDisk (z.1, z.2.1, z.2.2 + s) = uncenteredDisk (z.1, z.2.1, z.2.2) + _
      rw [uncentered_eq_add hz.1 hz.2 z.2.1 (z.2.2 + s), uncentered_eq_add hz.1 hz.2 z.2.1 z.2.2,
        add_assoc]
      congr 1
      refine DFunLike.ext _ _ fun φ => ?_
      change _ = regular quantumStrip (fun _ => z.2.2) φ + regular quantumStrip (fun _ => s) φ
      rw [Lib.N25_2.regular_apply (locallyIntegrable_const _ |>.locallyIntegrableOn _),
        Lib.N25_2.regular_apply (locallyIntegrable_const _ |>.locallyIntegrableOn _),
        Lib.N25_2.regular_apply (locallyIntegrable_const _ |>.locallyIntegrableOn _),
        integral_const_mul, integral_const_mul, integral_const_mul, add_mul]
    simp only [hF, hA, Function.comp_apply]
    rw [e1, far_center_add hr]
  have hDT : (diskSamples γ W X G).map T
      = ENNReal.ofReal (Real.exp (m * s)) • diskSamples γ W X G := by
    rw [hD, hT, ← Measure.map_prod_map _ _ measurable_id
      (measurable_id.prodMap (measurable_add_const s)), Measure.map_id,
      ← Measure.map_prod_map _ _ measurable_id (measurable_add_const s), Measure.map_id,
      hw, far_weight_shift, Measure.prod_smul_right, Measure.prod_smul_right]
  calc N.map A = ((diskSamples γ W X G).map F).map A := by rw [e]
    _ = (diskSamples γ W X G).map (A ∘ F) := Measure.map_map hAm hFm
    _ = (diskSamples γ W X G).map (F ∘ T) := Measure.map_congr hae
    _ = ((diskSamples γ W X G).map T).map F := (Measure.map_map hFm hTm).symm
    _ = _ := by rw [hDT, Measure.map_smul _ hFm.aemeasurable, e]

/-- The exponent of the time scaling of a wedge. -/
def farAlpha (γ W : ℝ) : ℝ := 1 - 2 * W / γ ^ 2

/-- The scaling of a bead point by the size `Δ`. -/
def farScale (γ W Δ : ℝ) (p : ℝ × Fld quantumStrip) : ℝ × Fld quantumStrip :=
  (Δ ^ (-(farAlpha γ W)) * p.1, p.2 + regular quantumStrip (fun _ => -(2 / γ) * Real.log Δ))

theorem measurable_farScale (γ W Δ : ℝ) : Measurable (farScale γ W Δ) :=
  (measurable_fst.const_mul _).prodMk ((Lib.N25_2.measurable_add_fld _).comp measurable_snd)

/-- **The bead intensity is invariant under scaling.** -/
theorem far_intensity_scale {γ W : ℝ} (hγ : 0 < γ) (hdisk : DiskReadings γ W)
    {N : Measure (Fld quantumStrip)} (hN : diskHeightLaw γ W N) {Δ : ℝ} (hΔ : 0 < Δ) :
    ((volume.restrict (Ioi (0 : ℝ))).prod N).map (farScale γ W Δ)
      = (volume.restrict (Ioi 0)).prod N := by
  have := (hdisk.2.2.2 N hN).1
  set a : ℝ := Δ ^ (-(farAlpha γ W)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hΔ _
  have hexp : Real.exp ((γ / 2 - W / γ) * (-(2 / γ) * Real.log Δ)) = a := by
    rw [ha, Real.rpow_def_of_pos hΔ]
    congr 1
    unfold farAlpha
    field_simp
  have e : farScale γ W Δ = Prod.map (a * ·)
      (fun k => k + regular quantumStrip (fun _ => -(2 / γ) * Real.log Δ)) := rfl
  have hvol : (volume.restrict (Ioi (0 : ℝ))).map (a * ·)
      = ENNReal.ofReal a⁻¹ • volume.restrict (Ioi 0) := by
    have h1 : (a * ·) ⁻¹' Ioi (0 : ℝ) = Ioi 0 :=
      Set.ext fun x => mul_pos_iff_of_pos_left ha0
    have h2 := Measure.restrict_map (μ := volume) (measurable_const_mul a)
      (measurableSet_Ioi (a := (0 : ℝ)))
    rw [h1, Real.map_volume_mul_left ha0.ne', Measure.restrict_smul,
      abs_of_pos (inv_pos.2 ha0)] at h2
    exact h2.symm
  have : SigmaFinite (N.map fun k => k + regular quantumStrip (fun _ => -(2 / γ) * Real.log Δ)) := by
    rw [far_disk_scale hdisk hN, hexp]
    exact inferInstanceAs (SigmaFinite (Real.toNNReal a • N))
  rw [e, ← Measure.map_prod_map _ _ (measurable_const_mul a)
    (Lib.N25_2.measurable_add_fld _), hvol, far_disk_scale hdisk hN, hexp,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.2 ha0.le), inv_mul_cancel₀ ha0.ne', ENNReal.ofReal_one,
    one_smul]

end IGBlueprint.N765
