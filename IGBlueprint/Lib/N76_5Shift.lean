import IGBlueprint.Lib.N76_4Totals
import IGBlueprint.Lib.N76_1FinTransport
import IGBlueprint.Lib.N76_1InwardRead
import IGBlueprint.Lib.N76_1CenteredCircles
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N25_2Pin

/-! Adding a constant to the field of a bead disk (piece of 76.5, disk lengths). The centering
commutes with it and both shore lengths are multiplied by `exp (γ δ / 2)`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.N765
open IGBlueprint.Lib.N76_4Poisson IGBlueprint.Lib.N76_1CircleRead

/-- The field with the constant `δ` added. -/
def addConst (δ : ℝ) (k : Fld quantumStrip) : Fld quantumStrip :=
  k + regular quantumStrip (fun _ => δ)

private theorem pointsStrip : points quantumStrip = stripArea := by
  have h : IsOpen stripArea :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  exact h.interior_eq

private theorem addConst_apply (δ : ℝ) (k : Fld quantumStrip) (φ : Test quantumStrip) :
    addConst δ k φ = k φ + δ * ∫ z, φ z := by
  have h := IGBlueprint.Lib.N25_2Pin.regular_const (V := quantumStrip) δ φ
  change k φ + regular quantumStrip (fun _ => δ) φ = _
  rw [h]
  rfl

/-! The centering commutes with the constant. -/

private theorem pullAdd_addConst {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f stripArea)
    (hi : InjOn f stripArea) (hm : MapsTo f stripArea stripArea) (δ : ℝ) (k : Fld quantumStrip) :
    pullAdd quantumStrip f (fun _ => 0) (addConst δ k)
      = addConst δ (pullAdd quantumStrip f (fun _ => 0) k) := by
  rw [← pointsStrip] at hd hi hm
  obtain ⟨P, -, p2, p3, -⟩ := IGBlueprint.Lib.N4_6FieldCompose.pullAdd_rule
    (U := quantumStrip) (V := quantumStrip) hd hi hm (b := fun _ => (0 : ℝ)) continuousOn_const
  ext φ
  have hP : ∫ y, P φ y = ∫ z, φ z := by simpa using p3 (fun _ => 1) φ
  rw [p2, addConst_apply, addConst_apply, p2, hP]
  simp

private theorem stripShore_addConst (δ : ℝ) (k : Fld quantumStrip) (s : Side) :
    stripShore (addConst δ k) s = addConst δ (stripShore k s) := by
  unfold stripShore
  split_ifs
  · refine pullAdd_addConst (f := fun z => π * Complex.I - z)
      ((differentiableOn_const _).sub differentiableOn_id)
      (fun a _ b _ h => sub_right_injective h) (fun z hz => ?_) δ k
    have h1 : (π * Complex.I - z).im = π - z.im := by simp
    exact ⟨by rw [h1]; linarith [hz.2], by rw [h1]; linarith [hz.1]⟩
  · rfl

/-! Scaling of the limit measures. -/

private theorem dyadicVague_scale {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {U : Set X} {m m' : ℝ → Measure X} {μ : Measure X}
    (h : dyadicVague U m μ) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hm : ∀ K ⊆ U, IsCompact K → MeasurableSet K →
      ∀ᶠ n : ℕ in atTop, (m' ((2:ℝ)^n)⁻¹).restrict K = c • (m ((2:ℝ)^n)⁻¹).restrict K)
    (hK : ∀ K : Set X, IsCompact K → MeasurableSet K) :
    dyadicVague U m' (c • μ) := by
  have happ : ∀ K ⊆ U, IsCompact K → ∀ᶠ n : ℕ in atTop,
      m' ((2:ℝ)^n)⁻¹ K = c * m ((2:ℝ)^n)⁻¹ K := fun K hKU hKc => by
    filter_upwards [hm K hKU hKc (hK K hKc)] with n hn
    have := congrArg (fun ν : Measure X => ν K) hn
    simpa [Measure.restrict_apply' (hK K hKc)] using this
  refine ⟨by simp [h.1], fun B hB hBc => ?_, fun B hB hBc => ?_, fun f hf hfc hfU => ?_⟩
  · simpa using ENNReal.mul_lt_top hc.lt_top (h.2.1 B hB hBc)
  · filter_upwards [happ B hB hBc, h.2.2.1 B hB hBc] with n h1 h2
    rw [h1]
    exact ENNReal.mul_lt_top hc.lt_top h2
  · have hres : ∀ ν : Measure X, ∫ x, f x ∂ν.restrict (tsupport f) = ∫ x, f x ∂ν := fun ν =>
      setIntegral_eq_integral_of_forall_compl_eq_zero
        fun x hx => image_eq_zero_of_notMem_tsupport hx
    rw [integral_smul_measure]
    refine ((h.2.2.2 f hf hfc hfU).const_smul c.toReal).congr' ?_
    filter_upwards [hm _ hfU hfc (hK _ hfc)] with n hn
    rw [← hres (m' _), hn, integral_smul_measure, hres]

private theorem weight_scale {X : Type} [MeasurableSpace X] (ρ : Measure X) {w w' : X → ℝ}
    {K : Set X} (hK : MeasurableSet K) {a : ℝ} (ha : 0 ≤ a) (h : ∀ x ∈ K, w' x = a * w x) :
    (weight ρ w').restrict K = ENNReal.ofReal a • (weight ρ w).restrict K := by
  unfold weight
  rw [restrict_withDensity hK, restrict_withDensity hK,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hK] with x hx
  rw [h x hx, ENNReal.ofReal_mul ha]
  rfl

private theorem scalarLimit_eq {a : ℕ → ℝ} {v : ℝ} (h : Tendsto a atTop (𝓝 v)) :
    scalarLimit a = v := by
  have hex : ∃ v, Tendsto a atTop (𝓝 v) := ⟨v, h⟩
  unfold scalarLimit
  rw [dite_eq_left hex]
  exact tendsto_nhds_unique (Classical.choose_spec hex) h

/-! Circle averages. -/

private theorem circleTest_strip {z : ℂ} {r : ℝ} {n : ℕ} (hr : 0 < r)
    (hb : closedBall z (r + ((n:ℝ)+1)⁻¹) ⊆ points quantumStrip) (w : ℂ) :
    circleTest (U := quantumStrip) z r n w = circleKernel ((n:ℝ)+1)⁻¹ (z, r) w := by
  have hε : (0:ℝ) < ((n:ℝ)+1)⁻¹ := by positivity
  have hsup : tsupport (circleKernel ((n:ℝ)+1)⁻¹ (z, r)) ⊆ points quantumStrip := by
    refine (circleKernel_support hε (z, r)).trans ?_
    rwa [show |(z, r).2| = r from abs_of_pos hr]
  have hex : ∃ φ : Test quantumStrip, ∀ w, φ w = circleKernel ((n:ℝ)+1)⁻¹ (z, r) w :=
    ⟨⟨_, circleKernel_smooth hε (z, r), circleKernel_compact hε (z, r), hsup⟩, fun _ => rfl⟩
  exact Classical.epsilon_spec hex w

private theorem quantumCircle_addConst (δ : ℝ) (k : Fld quantumStrip) {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hb : closedBall z r ⊆ points quantumStrip)
    (ht : Tendsto (fun n => k (circleTest (U := quantumStrip) z r n)) atTop
      (𝓝 (quantumCircle k z r))) :
    quantumCircle (addConst δ k) z r = quantumCircle k z r + δ := by
  have hfit : ∀ᶠ n : ℕ in atTop, closedBall z (r + ((n:ℝ)+1)⁻¹) ⊆ points quantumStrip := by
    obtain ⟨d, hd, hsub⟩ :=
      (isCompact_closedBall z r).exists_cthickening_subset_open quantumStrip.isOpen hb
    have h0 : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    filter_upwards [h0.eventually_le_const hd] with n hn
    rw [cthickening_closedBall hd.le hr.le, add_comm] at hsub
    exact (closedBall_subset_closedBall (by linarith)).trans hsub
  refine scalarLimit_eq ((ht.add_const δ).congr' ?_)
  filter_upwards [hfit] with n hn
  have h1 : ∫ w, circleTest (U := quantumStrip) z r n w = 1 := by
    rw [integral_congr_ae (Eventually.of_forall (circleTest_strip hr hn))]
    exact IGBlueprint.Lib.N76_1CenteredCircles.circleKernel_integral (by positivity) (z, r)
  rw [circleTerm, ite_eq_left ⟨hr, hn⟩, addConst_apply, h1, mul_one]

private theorem areaLimit_addConst (γ δ : ℝ) (k : Fld quantumStrip) (hk : StripReadings γ k) :
    areaLimit γ (addConst δ k) = ENNReal.ofReal (Real.exp (γ*δ)) • areaLimit γ k := by
  obtain ⟨hcp, -, -, hmass, -⟩ := hk
  have hne : ∃ μ, dyadicVague (points quantumStrip) (localArea γ k) μ := by
    by_contra h
    have h0 : areaLimit γ k = 0 := dite_eq_right h
    rw [h0] at hmass
    exact absurd hmass.1 (by simp)
  have hv : dyadicVague (points quantumStrip) (localArea γ k) (areaLimit γ k) := by
    have h0 : areaLimit γ k = hne.choose := dite_eq_left hne
    rw [h0]
    exact hne.choose_spec
  refine IGBlueprint.Lib.N76_1Fin.dyadicMeasure_eq quantumStrip.isOpen
    (dyadicVague_scale hv ENNReal.ofReal_ne_top (fun K hKU hKc hKm => ?_)
      fun K hK => hK.measurableSet)
  obtain ⟨d, hd, hc⟩ := hcp K hKU hKc
  filter_upwards [(IGBlueprint.Lib.N76_1Fin.tendsto_dyadic.mono_right
    nhdsWithin_le_nhds).eventually_lt_const hd] with n hn
  refine weight_scale _ hKm (Real.exp_pos _).le fun z hz => ?_
  have hpos : (0:ℝ) < ((2:ℝ)^n)⁻¹ := by positivity
  obtain ⟨hb, ht⟩ := hc.2 z hz _ ⟨hpos, hn⟩
  rw [quantumCircle_addConst δ k hpos hb ht, mul_add, Real.exp_add]
  ring

theorem center_addConst (γ δ : ℝ) (k : Fld quantumStrip) (hk : StripReadings γ k) :
    centerDiskAtMedian γ (addConst δ k) = addConst δ (centerDiskAtMedian γ k) := by
  have ha := areaLimit_addConst γ δ k hk
  have hmass : areaLimit γ k univ ∈ Ioo 0 ⊤ := hk.2.2.2.1
  set μ := areaLimit γ k with hμ
  set c := ENNReal.ofReal (Real.exp (γ*δ)) with hcdef
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmass' : (c • μ) univ ∈ Ioo 0 ⊤ := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ⟨ENNReal.mul_pos hc0 hmass.1.ne', ENNReal.mul_lt_top hct.lt_top hmass.2⟩
  have hmed : smoothedMedianAt (c • μ) = smoothedMedianAt μ := by
    funext x
    unfold smoothedMedianAt Measure.conv
    rw [Measure.map_smul, Measure.prod_smul_left, Measure.map_smul, Measure.smul_apply,
      Measure.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_assoc,
      ENNReal.mul_right_inj hc0 hct]
    all_goals fun_prop
  unfold centerDiskAtMedian
  rw [ha, ← hμ]
  dsimp only
  rw [ite_eq_left hmass', ite_eq_left hmass, hmed]
  set m := Classical.epsilon (smoothedMedianAt μ)
  refine pullAdd_addConst (f := fun z => z + (m:ℂ))
    (differentiableOn_id.add (differentiableOn_const _))
    (fun a _ b _ h => add_right_cancel h) (fun z hz => ?_) δ k
  have h1 : (z + (m:ℂ)).im = z.im := by simp
  exact ⟨by rw [h1]; exact hz.1, by rw [h1]; exact hz.2⟩

/-! Inward averages: half of the mass of a circle kernel centred on the line lies above it. -/

private theorem circleKernel_conj (ε y r : ℝ) (w : ℂ) :
    circleKernel ε ((y:ℂ), r) (starRingEnd ℂ w) = circleKernel ε ((y:ℂ), r) w := by
  have hb : ∀ u, scaledBump ε (starRingEnd ℂ u) = scaledBump ε u := fun u => by
    have h : ‖starRingEnd ℂ u / (ε:ℂ)‖ = ‖u / (ε:ℂ)‖ := by
      rw [norm_div, norm_div, Complex.norm_conj]
    unfold scaledBump
    rw [h]
  have hc : ∀ θ, scaledBump ε (starRingEnd ℂ w - circleMap (y:ℂ) r θ)
      = scaledBump ε (w - circleMap (y:ℂ) r (-θ)) := fun θ => by
    rw [← hb (w - _)]
    congr 1
    rw [map_sub]
    congr 1
    simp [circleMap, ← Complex.exp_conj]
  unfold circleKernel Real.circleAverage
  congr 1
  simp only [hc]
  rw [intervalIntegral.integral_comp_neg fun θ => scaledBump ε (w - circleMap (y:ℂ) r θ)]
  have hp : Function.Periodic (fun θ => scaledBump ε (w - circleMap (y:ℂ) r θ)) (2*π) :=
    fun θ => by simp only [periodic_circleMap (y:ℂ) r θ]
  simpa using hp.intervalIntegral_add_eq (-(2*π)) 0

private theorem integral_circleKernel_upper {ε : ℝ} (hε : 0 < ε) (y r : ℝ) :
    ∫ w in {w : ℂ | 0 < w.im}, circleKernel ε ((y:ℂ), r) w = 1/2 := by
  set f := circleKernel ε ((y:ℂ), r) with hf
  have hi : Integrable f :=
    (circleKernel_smooth hε _).continuous.integrable_of_hasCompactSupport
      (circleKernel_compact hε _)
  have h1 : ∫ w, f w = 1 :=
    IGBlueprint.Lib.N76_1CenteredCircles.circleKernel_integral hε _
  have hU : MeasurableSet {w : ℂ | 0 < w.im} :=
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hsym : ∫ w in {w : ℂ | 0 < w.im}ᶜ, f w = ∫ w in {w : ℂ | 0 < w.im}, f w := by
    have hmp : MeasurePreserving Complex.conjLIE volume volume := Complex.conjLIE.measurePreserving
    have hme : MeasurableEmbedding Complex.conjLIE :=
      Complex.conjLIE.toHomeomorph.measurableEmbedding
    have h2 := hmp.setIntegral_preimage_emb hme f {w : ℂ | 0 < w.im}
    have h3 : (fun w => f (Complex.conjLIE w)) = f := funext fun w => circleKernel_conj ε y r w
    have h4 : Complex.conjLIE ⁻¹' {w : ℂ | 0 < w.im} = {w : ℂ | w.im < 0} := by
      ext w
      simp
    rw [h4] at h2
    rw [← h2, show (∫ x in {w : ℂ | w.im < 0}, f (Complex.conjLIE x))
      = ∫ x in {w : ℂ | w.im < 0}, f x by rw [h3]]
    refine setIntegral_congr_set ?_
    have h0 : ∀ᵐ w : ℂ, w.im ≠ 0 := by
      have hq : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
        rw [Measure.volume_eq_prod]
        exact Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0)
      exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae hq
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [h0] with w hw
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h hw, le_of_lt⟩
  have h5 := integral_add_compl hU hi
  rw [hsym, h1] at h5
  linarith

private theorem tendsto_cut {ε : ℝ} (hε : 0 < ε) (y r : ℝ) :
    Tendsto (fun j : ℕ => ∫ w, Real.smoothTransition ((j:ℝ)*w.im-1) *
      circleKernel ε ((y:ℂ), r) w) atTop (𝓝 (1/2)) := by
  set f := circleKernel ε ((y:ℂ), r) with hf
  have hc : Continuous f := (circleKernel_smooth hε _).continuous
  have hi : Integrable f := hc.integrable_of_hasCompactSupport (circleKernel_compact hε _)
  have hU : MeasurableSet {w : ℂ | 0 < w.im} :=
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  rw [← integral_circleKernel_upper hε y r, ← hf, ← integral_indicator hU]
  refine tendsto_integral_of_dominated_convergence (fun w => ‖f w‖) (fun j => ?_) hi.norm
    (fun j => Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ?_)
  · exact ((Real.smoothTransition.continuous.comp
      ((continuous_const.mul Complex.continuous_im).sub continuous_const)).mul
        hc).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · refine tendsto_const_nhds.congr' ?_
    by_cases hw : 0 < w.im
    · have h : ∀ᶠ j : ℕ in atTop, (2:ℝ) ≤ (j:ℝ)*w.im :=
        (tendsto_natCast_atTop_atTop.atTop_mul_const hw).eventually_ge_atTop 2
      filter_upwards [h] with j hj
      rw [indicator_of_mem (show w ∈ {w : ℂ | 0 < w.im} from hw),
        Real.smoothTransition.one_of_one_le (by linarith), one_mul]
    · refine Eventually.of_forall fun j => ?_
      change {w : ℂ | 0 < w.im}.indicator f w = Real.smoothTransition ((j:ℝ)*w.im-1) * f w
      have h : (j:ℝ)*w.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) (not_lt.1 hw)
      rw [indicator_of_notMem (show w ∉ {w : ℂ | 0 < w.im} from hw),
        Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private theorem inwardTerm_addConst (δ : ℝ) (g : Fld quantumStrip) (y : ℝ) {ε : ℝ}
    (hε : ε ∈ Ioo (0:ℝ) 1) (n j : ℕ) :
    inwardTerm (addConst δ g) y ε n j = inwardTerm g y ε n j +
      2 * δ * ∫ w, Real.smoothTransition ((j:ℝ)*w.im-1) *
        circleKernel ((n:ℝ)+1)⁻¹ ((y:ℂ), ε) w := by
  have hd : (0:ℝ) < ((n:ℝ)+1)⁻¹ := by positivity
  have hgood := IGBlueprint.Lib.N76_1InwardRead.inward_test_good n j (p := (y, ε)) hε
  dsimp only at hgood
  have hker : ∀ w, circleTest (U := ⊤) (y:ℂ) ε n w
      = circleKernel ((n:ℝ)+1)⁻¹ ((y:ℂ), ε) w := fun w =>
    IGBlueprint.Lib.N76_1InwardRead.circleTest_plane_apply hd ((y:ℂ), ε) w
  have hfun : (fun w : ℂ => Real.smoothTransition ((j:ℝ)*w.im-1) * circleTest (U := ⊤) (y:ℂ) ε n w)
      = fun w => Real.smoothTransition ((j:ℝ)*w.im-1) *
        circleKernel ((n:ℝ)+1)⁻¹ ((y:ℂ), ε) w := funext fun w => by rw [hker]
  have hex : ∃ φ : Test quantumStrip, ∀ w, φ w = Real.smoothTransition ((j:ℝ)*w.im-1) *
      circleKernel ((n:ℝ)+1)⁻¹ ((y:ℂ), ε) w :=
    ⟨⟨_, hgood.1, hgood.2.1, hgood.2.2.trans pointsStrip.symm.subset⟩, fun _ => rfl⟩
  have hval : ∫ w, asTest quantumStrip (fun w => Real.smoothTransition ((j:ℝ)*w.im-1) *
        circleKernel ((n:ℝ)+1)⁻¹ ((y:ℂ), ε) w) w
      = ∫ w, Real.smoothTransition ((j:ℝ)*w.im-1) * circleKernel ((n:ℝ)+1)⁻¹ ((y:ℂ), ε) w :=
    integral_congr_ae (Eventually.of_forall (Classical.epsilon_spec hex))
  unfold inwardTerm
  rw [ite_eq_left hε, ite_eq_left hε, hfun, addConst_apply, hval]
  ring

private theorem inwardAverage_addConst (δ : ℝ) (g : Fld quantumStrip) (y : ℝ) {ε : ℝ}
    (hε : ε ∈ Ioo (0:ℝ) 1) (h : InwardConverges g y ε) :
    inwardAverage (addConst δ g) y ε = inwardAverage g y ε + δ := by
  have hin : ∀ᶠ n : ℕ in atTop, inwardInner (addConst δ g) y ε n = inwardInner g y ε n + δ := by
    filter_upwards [h.1] with n hn
    refine scalarLimit_eq ?_
    have hd : (0:ℝ) < ((n:ℝ)+1)⁻¹ := by positivity
    have := hn.add ((tendsto_cut hd y ε).const_mul (2*δ))
    rw [show 2 * δ * (1/2) = δ by ring] at this
    exact this.congr fun j => (inwardTerm_addConst δ g y hε n j).symm
  refine scalarLimit_eq ((h.2.add_const δ).congr' ?_)
  filter_upwards [hin] with n hn
  exact hn.symm

theorem fieldLength_addConst (γ δ : ℝ) (k : Fld quantumStrip) (hk : StripReadings γ k)
    (s : Side) :
    fieldLength γ s (addConst δ k)
      = ENNReal.ofReal (Real.exp (γ*δ/2)) * fieldLength γ s k := by
  obtain ⟨hpatch, -, -, hmass⟩ := hk.2.2.2.2 s
  unfold fieldLength
  rw [stripShore_addConst]
  set g := stripShore k s with hg
  have hne : ∃ μ, dyadicVague univ (stripLengthApprox γ g) μ := by
    by_contra h
    have h0 : stripLengthLimit γ g = 0 := dite_eq_right h
    rw [h0] at hmass
    exact absurd hmass.1 (by simp)
  have hv : dyadicVague univ (stripLengthApprox γ g) (stripLengthLimit γ g) := by
    have h0 : stripLengthLimit γ g = hne.choose := dite_eq_left hne
    rw [h0]
    exact hne.choose_spec
  have key : stripLengthLimit γ (addConst δ g)
      = ENNReal.ofReal (Real.exp (γ*δ/2)) • stripLengthLimit γ g := by
    refine IGBlueprint.Lib.N76_1Fin.dyadicMeasure_eq isOpen_univ
      (dyadicVague_scale hv ENNReal.ofReal_ne_top (fun K _ hKc hKm => ?_)
        fun K hK => hK.measurableSet)
    obtain ⟨d, hd, -, hc⟩ := hpatch K hKc
    have h2 := IGBlueprint.Lib.N76_1Fin.tendsto_dyadic.mono_right
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))
    filter_upwards [h2.eventually_lt_const hd.1] with n hn
    have hpos : (0:ℝ) < ((2:ℝ)^n)⁻¹ := by positivity
    have h1 : ((2:ℝ)^n)⁻¹ ∈ Ioo (0:ℝ) 1 := ⟨hpos, hn.trans_le hd.2⟩
    unfold stripLengthApprox
    rw [ite_eq_left h1, ite_eq_left h1]
    refine weight_scale _ hKm (Real.exp_pos _).le fun y hy => ?_
    rw [inwardAverage_addConst δ g y h1 (hc y hy _ ⟨hpos, hn⟩),
      show γ * (inwardAverage g y ((2:ℝ)^n)⁻¹ + δ) / 2
        = γ*δ/2 + γ * inwardAverage g y ((2:ℝ)^n)⁻¹ / 2 by ring, Real.exp_add]
    ring
  rw [key, Measure.smul_apply, smul_eq_mul]

end IGBlueprint.N765
