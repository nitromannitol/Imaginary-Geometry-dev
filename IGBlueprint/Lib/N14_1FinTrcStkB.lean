import IGBlueprint.Lib.N14_1FinTrcUni

/-!
# Node 11.4: the bounds for one stroke, with the wide forms of 11.1 and 11.3

* `stroke_bounds_uni`: the two bounds; `M` depends neither on the stroke nor on the two box data (in particular not on the families `F.K`).
* `two_strokes_uni`: two strokes with the same reference kernel `T.R`; the second one has room.
* `stroke_bounds`, `two_strokes`: the same for fixed box data.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N14_1FinTrc

open IGBlueprint
open IGBlueprint.Lib.N11_1Wid (Comparison.valid')
open IGBlueprint.Lib.N11_3Wid (departure' arrival' departures' arrivals')

/-- **The single transition.** The constant depends on the numbers only: not on the boxes, not on the data of the stroke,
hence not on the strip level, the unobserved ends or the families of crossings. -/
theorem stroke_bounds_uni (k δ B : ℝ) {H : ℝ} (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B)
    (N n : ℕ) (r r₂ : Side → ℝ) (hr : ∀ s, -2 < r s) (hr₂ : ∀ s, -2 < r₂ s) :
    ∃ M : ℝ, 0 < M ∧ ∀ F G : BoxData, F.valid N H → G.valid N H → F.fixed.launch ∉ F.box.w →
      ∀ T : Stroke n, T.Valid F G k r r₂ N B δ H →
      IsFiniteMeasure (T.reference F k) ∧
      T.law F k ≤ ENNReal.ofReal M • T.reference F k ∧
      ∀ Z : Set (Curve × Curve), MeasurableSet Z → Z ⊆ T.room F r δ →
        (T.reference F k).restrict Z ≤ ENNReal.ofReal M • T.law F k := by
  obtain ⟨p₁, M₁, hp₁, hM₁, hdep'⟩ := departures_uni N11_3Fin.markov N11_3Fin.reverse k δ B H hk hd hB N r hr
  obtain ⟨p₃, M₃, hp₃, hM₃, harr'⟩ := arrivals_uni k δ B H hk hd hB N r₂ hr₂
  obtain ⟨M₂, g₂, ok₂, _, hM₂, hcmp, _⟩ := N11_1Wid.n11_1_wide k δ B hk hd hB n N
  set c : ℝ := Real.exp M₁ * Real.exp M₂ * Real.exp M₃ with hc
  have hc0 : 0 < c := by positivity
  refine ⟨max c (c / (p₁ * p₃)), lt_max_of_lt_left hc0, fun F G hF hG hqF T hT => ?_⟩
  have hdep := hdep' F hF hqF
  obtain ⟨g₃, ok₃, harr₁, _⟩ := harr' G hG
  obtain ⟨hfin, hup, hlo⟩ := front_bounds T F k hF.1 hdep hT.dep hT.dom
  have := hfin
  have href : IsFiniteMeasure (T.reference F k) := by unfold Stroke.reference; infer_instance
  have hcr : Measurable F.box.crossing := N11_3Fin.meas_crossing hF.1
  -- the two other comparisons, at almost every front
  have mid : ∀ᵐ u ∂T.front F k, ∀ e : Curve → ℝ≥0∞, Measurable e →
      ∫⁻ m, e m ∂T.R (F.box.crossing u) ≤
          ENNReal.ofReal (Real.exp M₂) * ∫⁻ m, e m ∂T.mid k u false ∧
      ∫⁻ m, e m ∂T.mid k u false ≤
          ENNReal.ofReal (Real.exp M₂) * ∫⁻ m, e m ∂T.R (F.box.crossing u) := by
    filter_upwards [hT.mid] with u hu e he
    obtain ⟨hlog, _, _, hok, hbd⟩ := hcmp (T.cmp u) hu.1
    have hph := hT.meas_ph u
    have b := lintegral_weight_bounds (M := M₂) hlog (hok.mono fun x hx => hbd x hx) (fun x => e (T.ph u x)) (he.comp hph)
    have e1 : ∀ t, ∫⁻ m, e m ∂T.mid k u t = ∫⁻ x, e (T.ph u x) ∂(T.cmp u).law k t := fun t => lintegral_map he hph
    rw [← hu.2, e1, e1]
    refine ⟨b.1, ?_⟩
    have := mul_le_mul_right b.2 (ENNReal.ofReal (Real.exp M₂))
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_mul] at this
  have tail : ∀ᵐ u ∂T.front F k, ∀ᵐ m ∂T.mid k u false,
      T.L₂ (u, m) (T.E (u, m)) ≤ ENNReal.ofReal (Real.exp M₃) ∧
      ((F.box.crossing u, m) ∈ T.Open →
        ENNReal.ofReal (Real.exp (-M₃) * p₃) ≤ T.L₂ (u, m) (T.E (u, m))) := by
    filter_upwards [hT.far] with u hu
    filter_upwards [hu] with m hm
    obtain ⟨harrival, halt, hres⟩ := hm
    obtain ⟨h1, h2, hlog, hok, hbd⟩ := harr₁ (T.far u m) harrival
    have e0 : T.L₂ (u, m) (T.E (u, m)) =
        G.outer.complete (T.far u m).before.d k univ := by
      rw [← hres, Measure.restrict_apply_univ]
    have b := lintegral_weight_bounds (M := M₃) hlog (hok.mono fun x hx => hbd x hx)
      (fun _ => 1) measurable_const
    rw [lintegral_one, lintegral_one, ← e0] at b
    refine ⟨b.1.trans (mul_le_of_le_one_right' h1), fun hroom => ?_⟩
    have hroom := halt hroom
    refine le_trans ?_ b.2
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul_right ?_ _
    have hne : G.outer.complete (T.far u m).alt.d k univ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top h1
    calc ENNReal.ofReal p₃
        ≤ ENNReal.ofReal ((G.outer.complete (T.far u m).alt.d k).real univ) :=
          ENNReal.ofReal_le_ofReal (h2 hroom)
      _ = _ := ENNReal.ofReal_toReal hne
  have key : ∀ h : Curve × Curve → ℝ≥0∞, Measurable h →
      ∫⁻ z, h z ∂T.law F k ≤ ENNReal.ofReal c * ∫⁻ z, h z ∂T.reference F k ∧
      ((∀ z, h z ≠ 0 → z ∈ T.room F r δ) →
        ∫⁻ z, h z ∂T.reference F k ≤ ENNReal.ofReal (c / (p₁ * p₃)) * ∫⁻ z, h z ∂T.law F k) := by
    intro h hh
    set Φ : Curve → ℝ≥0∞ := fun s => ∫⁻ m, h (s, m) ∂T.R s with hΦ
    have Φm : Measurable Φ := Measurable.lintegral_kernel_prod_right' (κ := T.R) hh
    have eref : ∫⁻ z, h z ∂T.reference F k = ∫⁻ s, Φ s ∂F.base k := by
      unfold Stroke.reference
      rw [Measure.lintegral_compProd hh]
    have hs : ∀ u : Curve, Measurable fun m => h (F.box.crossing u, m) := fun u =>
      hh.comp measurable_prodMk_left
    rw [lintegral_law T F G k hF.1 hT h hh, eref]
    constructor
    · have step : ∫⁻ u, ∫⁻ m, h (F.box.crossing u, m) * T.L₂ (u, m) (T.E (u, m))
          ∂T.mid k u false ∂T.front F k ≤
          ∫⁻ u, ENNReal.ofReal (Real.exp M₃) * (ENNReal.ofReal (Real.exp M₂) *
            Φ (F.box.crossing u)) ∂T.front F k := by
        refine lintegral_mono_ae ?_
        filter_upwards [mid, tail] with u hu ht
        refine le_trans (lintegral_mono_ae (g := fun m =>
          ENNReal.ofReal (Real.exp M₃) * h (F.box.crossing u, m)) (ht.mono fun m hm => ?_)) ?_
        · rw [mul_comm]
          exact mul_le_mul_left hm.1 _
        · rw [lintegral_const_mul _ (hs u)]
          exact mul_le_mul_right (hu _ (hs u)).2 _
      refine step.trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (mul_le_mul_right (hup Φ Φm) _) _).trans (le_of_eq ?_)
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [hc]
      ring
    · intro hsupp
      have hΦsupp : ∀ s, Φ s ≠ 0 → F.openRoute T.dep r δ s := by
        intro s hs0
        by_contra hcon
        apply hs0
        have : (fun m => h (s, m)) = 0 := by
          funext m
          by_contra hm
          exact hcon (hsupp (s, m) hm).1
        show lintegral (T.R s) (fun m => h (s, m)) = 0
        rw [this]
        exact lintegral_zero
      set a : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-M₃) * p₃) with ha
      have step : ∫⁻ u, a * Φ (F.box.crossing u) ∂T.front F k ≤
          ENNReal.ofReal (Real.exp M₂) * ∫⁻ u, ∫⁻ m, h (F.box.crossing u, m) *
            T.L₂ (u, m) (T.E (u, m)) ∂T.mid k u false ∂T.front F k := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [mid, tail] with u hu ht
        refine (mul_le_mul_right (hu _ (hs u)).1 a).trans ?_
        rw [mul_left_comm]
        refine mul_le_mul_right ?_ _
        rw [← lintegral_const_mul _ (hs u)]
        refine lintegral_mono_ae (ht.mono fun m hm => ?_)
        by_cases h0 : h (F.box.crossing u, m) = 0
        · simp [h0]
        rw [mul_comm]
        exact mul_le_mul_right (hm.2 (hsupp _ h0).2) _
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at step
      have low := (mul_le_mul_right (hlo Φ Φm hΦsupp) a).trans step
      set b : ℝ≥0∞ := ENNReal.ofReal (Real.exp M₁ * Real.exp M₃ / (p₁ * p₃)) with hb
      have e1 : b * (a * ENNReal.ofReal (Real.exp (-M₁)) * ENNReal.ofReal p₁) = 1 := by
        rw [ha, hb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        congr 1
        rw [Real.exp_neg, Real.exp_neg]
        field_simp
      have := mul_le_mul_right low b
      have e2 : b * (a * (ENNReal.ofReal (Real.exp (-M₁)) * (ENNReal.ofReal p₁ *
          ∫⁻ s, Φ s ∂F.base k))) = ∫⁻ s, Φ s ∂F.base k := by
        rw [← mul_assoc (ENNReal.ofReal (Real.exp (-M₁))), ← mul_assoc a,
          ← mul_assoc a (ENNReal.ofReal (Real.exp (-M₁))), ← mul_assoc b, e1, one_mul]
      rw [e2, ← mul_assoc, hb, ← ENNReal.ofReal_mul (by positivity)] at this
      refine this.trans (le_of_eq ?_)
      congr 2
      rw [hc]
      ring
  refine ⟨href, ?_, fun Z hZ hZr => ?_⟩
  · refine Measure.le_iff.2 fun S hS => ?_
    have := (key (S.indicator 1) (measurable_one.indicator hS)).1
    rw [lintegral_indicator_one hS, lintegral_indicator_one hS] at this
    rw [Measure.smul_apply, smul_eq_mul]
    exact this.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  · refine Measure.le_iff.2 fun S hS => ?_
    have := (key ((S ∩ Z).indicator 1) (measurable_one.indicator (hS.inter hZ))).2 (by
      intro z hz
      exact hZr (mem_of_indicator_ne_zero hz).2)
    rw [lintegral_indicator_one (hS.inter hZ), lintegral_indicator_one (hS.inter hZ)] at this
    rw [Measure.restrict_apply hS, Measure.smul_apply, smul_eq_mul]
    exact this.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _))
      (measure_mono inter_subset_left))

/-- **Two strokes with the same reference**, with one constant for all box data. -/
theorem two_strokes_uni (k δ B : ℝ) {H : ℝ} (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B)
    (N n : ℕ) (r r₂ : Side → ℝ) (hr : ∀ s, -2 < r s) (hr₂ : ∀ s, -2 < r₂ s) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ F G : BoxData, F.valid N H → G.valid N H → F.fixed.launch ∉ F.box.w →
      ∀ T T' : Stroke n, T.Valid F G k r r₂ N B δ H → T'.Valid F G k r r₂ N B δ H → T.R = T'.R →
      ∀ Z : Set (Curve × Curve), MeasurableSet Z → Z ⊆ T'.room F r δ →
        (T.law F k).restrict Z ≤ M • (T'.law F k).restrict Z := by
  obtain ⟨M, -, h⟩ := stroke_bounds_uni (H := H) k δ B hk hd hB N n r r₂ hr hr₂
  refine ⟨ENNReal.ofReal M * ENNReal.ofReal M, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    fun F G hF hG hqF T T' hT hT' e Z hZ hZr => ?_⟩
  obtain ⟨-, h1, -⟩ := h F G hF hG hqF T hT
  obtain ⟨-, -, h2⟩ := h F G hF hG hqF T' hT'
  have e1 : T.reference F k = T'.reference F k := by unfold Stroke.reference; rw [e]
  refine Measure.le_iff.2 fun S hS => ?_
  have a1 := Measure.le_iff'.1 h1 (S ∩ Z)
  have a2 := Measure.le_iff'.1 (h2 Z hZ hZr) (S ∩ Z)
  rw [Measure.restrict_apply (hS.inter hZ), inter_assoc, inter_self] at a2
  rw [Measure.smul_apply, smul_eq_mul] at a1 a2 ⊢
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS, mul_assoc]
  rw [e1] at a1
  exact a1.trans (mul_le_mul_right a2 _)

/-- The two bounds for fixed box data. -/
theorem stroke_bounds (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (_hH : 0 < H)
    (N n : ℕ) (r r₂ : Side → ℝ) (hr : ∀ s, -2 < r s) (hr₂ : ∀ s, -2 < r₂ s) (F G : BoxData) (hF : F.valid N H)
    (hG : G.valid N H) (hqF : F.fixed.launch ∉ F.box.w) (_hqG : G.fixed.launch ∉ G.box.w) :
    ∃ M : ℝ, 0 < M ∧ ∀ T : Stroke n, T.Valid F G k r r₂ N B δ H →
      IsFiniteMeasure (T.reference F k) ∧
      T.law F k ≤ ENNReal.ofReal M • T.reference F k ∧
      ∀ Z : Set (Curve × Curve), MeasurableSet Z → Z ⊆ T.room F r δ →
        (T.reference F k).restrict Z ≤ ENNReal.ofReal M • T.law F k := by
  obtain ⟨M, hM, h⟩ := stroke_bounds_uni (H := H) k δ B hk hd hB N n r r₂ hr hr₂
  exact ⟨M, hM, h F G hF hG hqF⟩

/-- Two strokes with the same reference, for fixed box data. -/
theorem two_strokes (k δ B H : ℝ) (hk : ordinary k) (hd : 0 < δ) (hB : 0 < B) (_hH : 0 < H)
    (N n : ℕ) (r r₂ : Side → ℝ) (hr : ∀ s, -2 < r s) (hr₂ : ∀ s, -2 < r₂ s) (F G : BoxData) (hF : F.valid N H)
    (hG : G.valid N H) (hqF : F.fixed.launch ∉ F.box.w) (_hqG : G.fixed.launch ∉ G.box.w) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ T T' : Stroke n, T.Valid F G k r r₂ N B δ H → T'.Valid F G k r r₂ N B δ H → T.R = T'.R →
      ∀ Z : Set (Curve × Curve), MeasurableSet Z → Z ⊆ T'.room F r δ →
        (T.law F k).restrict Z ≤ M • (T'.law F k).restrict Z := by
  obtain ⟨M, hM, h⟩ := two_strokes_uni (H := H) k δ B hk hd hB N n r r₂ hr hr₂
  exact ⟨M, hM, h F G hF hG hqF⟩

end IGBlueprint.Lib.N14_1FinTrc
