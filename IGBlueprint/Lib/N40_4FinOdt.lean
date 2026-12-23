import IGBlueprint.Lib.N29_8FinOdd

/-!
# Node 40.4: two residual fields at a bank, the first one under a conditioned measure

The text of `Lib/N29_8FinOdd.lean` for two measures: the residual `D₁` is free given `G₁` under `P`, the residual `D` is free
given `G` under `Q`, and `P ≤ c • Q`. So `P` may be `Q` given an event which is not known at the later observation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Function
open scoped ENNReal ComplexConjugate
open IGBlueprint LQGMetric IGBlueprint.Lib.N26_2
open InteractingSLE.GFF (bumpFun bumpMass bumpMass_pos integral_mul_bumpFun_of_harmonic
  tsupport_bumpFun_subset contDiff_bumpFun bumpFun_nonneg bumpFun_le hasCompactSupport_bumpFun)

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_8Fin
open N25_5Fin N25_5BankRectangle N25_5BankTests N25_5BankChartEnergy N26_6

/-- Two residual fields and a bank chart, where the law of the second one is known under a larger measure `Q`. -/
structure Odt {Ω : Type} (G₁ G mΩ : MeasurableSpace Ω) (P Q : Measure Ω) {U : Window}
    (D₁ D : Ω → Fld U) (A B : Ω → Window) (f : Ω → ℂ → ℂ) (r : ℝ) (c : ℝ≥0∞) : Prop where
  h1 : G₁ ≤ mΩ
  ha : G ≤ mΩ
  hc0 : c < ⊤
  hPQ : P ≤ c • Q
  hs : ∀ᵐ x ∂P, B x ≤ A x ∧ A x ≤ U
  hsQ : ∀ᵐ x ∂Q, B x ≤ A x ∧ A x ≤ U
  g₁ : @GreenGiven U Ω mΩ P G₁ D₁ (fun _ => 0) (points ∘ A)
  g : @GreenGiven U Ω mΩ Q G D (fun _ => 0) (points ∘ B)
  hd : ∀ᵐ x ∂P, HarmonicDist (D₁ x - D x) (points (B x))
  hc₁ : @Recorded Ω mΩ (ℂ → ℂ) _ P G₁ f
  hc : @Recorded Ω mΩ (ℂ → ℂ) _ Q G f
  hf : ∀ᵐ x ∂P, bankChart (points (A x)) r (f x)
  hfQ : ∀ᵐ x ∂Q, bankChart (points (A x)) r (f x)

variable {Ω : Type} {G₁ G mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {U : Window}
  {D₁ D : Ω → Fld U} {A B : Ω → Window} {f : Ω → ℂ → ℂ} {r : ℝ} {c₀ : ℝ≥0∞}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- **The second moment of the difference at a chosen test.** -/
theorem Odt.moment (H : Odt G₁ G mΩ P Q D₁ D A B f r c₀) (φ : ℕ → Test U)
    {J : (ℂ → ℂ) → ℕ} (hJ : Measurable J) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ᵐ x ∂P, ∀ W : Window, W ≤ A x → ∀ t : ℝ, greenCov (points W) (t • φ (J (f x)) : Test U)
      (t • φ (J (f x)) : Test U) ≤ t ^ 2 * C)
    (hV' : ∀ᵐ x ∂Q, ∀ W : Window, W ≤ A x → ∀ t : ℝ, greenCov (points W) (t • φ (J (f x)) : Test U)
      (t • φ (J (f x)) : Test U) ≤ t ^ 2 * C) :
    ∫⁻ x, ENNReal.ofReal (((D₁ x - D x) (φ (J (f x)))) ^ 2) ∂P ≤ (2 + 2 * c₀) * ENNReal.ofReal C := by
  have hJm : AEMeasurable (fun x => J (f x)) P := hJ.comp_aemeasurable H.hc₁.1
  have k1 := moment_one H.h1 φ (fun i => H.hc₁.2 (J ⁻¹' {i}) (hJ (measurableSet_singleton i))) H.g₁ hC
    (hV.mono fun x hx => hx (A x) le_rfl)
  have k2 := moment_one H.ha φ (fun i => H.hc.2 (J ⁻¹' {i}) (hJ (measurableSet_singleton i))) H.g hC (by
      filter_upwards [hV', H.hsQ] with x h1 h2
      exact h1 (B x) h2.1)
  have hm1 : AEMeasurable (fun x => (D₁ x) (φ (J (f x)))) P :=
    aemeasurable_index (F := fun i x => (D₁ x) (φ i))
      (fun i => aemeasurable_apply H.g₁ (φ i)) hJm
  calc ∫⁻ x, ENNReal.ofReal (((D₁ x - D x) (φ (J (f x)))) ^ 2) ∂P
      ≤ ∫⁻ x, (2 * ENNReal.ofReal (((D₁ x) (φ (J (f x)))) ^ 2) +
          2 * ENNReal.ofReal (((D x) (φ (J (f x)))) ^ 2)) ∂P := by
        refine lintegral_mono fun x => ?_
        have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
        rw [h2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        show (D₁ x (φ (J (f x))) - D x (φ (J (f x)))) ^ 2 ≤
          2 * (D₁ x (φ (J (f x)))) ^ 2 + 2 * (D x (φ (J (f x)))) ^ 2
        nlinarith [sq_nonneg (D₁ x (φ (J (f x))) + D x (φ (J (f x))))]
    _ = 2 * ∫⁻ x, ENNReal.ofReal (((D₁ x) (φ (J (f x)))) ^ 2) ∂P +
          2 * ∫⁻ x, ENNReal.ofReal (((D x) (φ (J (f x)))) ^ 2) ∂P := by
        rw [lintegral_add_left' ((hm1.pow_const 2).ennreal_ofReal.const_mul 2),
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ ≤ 2 * ENNReal.ofReal C + 2 * (c₀ * ENNReal.ofReal C) := by
        gcongr
        refine (lintegral_mono' H.hPQ le_rfl).trans ?_
        rw [lintegral_smul_measure, smul_eq_mul]
        exact mul_le_mul_right k2 _
    _ = (2 + 2 * c₀) * ENNReal.ofReal C := by ring

/-- **Reading of a fixed test.** -/
theorem Odt.exists_reading (H : Odt G₁ G mΩ P Q D₁ D A B f r c₀) {K : Set ℂ} (hK : IsCompact K)
    {a c e s T : ℝ} (hac : a ≤ c) (he : 0 ≤ e) (hs : s < r) (hKR : K ⊆ bankRect a c e)
    (hR : bankRect a c e ⊆ ball 0 s) {τ : ℂ → ℝ} (hτ : smooth τ) (hτc : HasCompactSupport τ)
    (hτK : tsupport τ ⊆ interior K) (hT0 : 0 < T) (hT : ∀ w, |τ w| ≤ T) :
    ∃ Z : Ω → ℝ≥0∞, AEMeasurable Z P ∧
      ∫⁻ x, Z x ∂P ≤ (2 + 2 * c₀) * ENNReal.ofReal (2 * Real.pi * e ^ 2 * ((2 * T) ^ 2 * ((c - a) * e))) ∧
      ∀ᵐ x ∂P, MapsTo (f x) (halfDisk r) (points (B x)) →
        Z x = ENNReal.ofReal ((∫ w, hvalue (D₁ x - D x) (f x w) * τ w) ^ 2) := by
  have hKr : K ⊆ halfDisk r := fun w hw =>
    ⟨(hKR hw).2.1, ball_subset_ball hs.le (hR (hKR hw))⟩
  obtain ⟨φ, hφ⟩ := exists_testList U
  have hε : ∀ m : ℕ, 0 < T / ((m:ℝ) + 1) := fun m => by positivity
  choose J hJm hJ using fun m : ℕ => exists_select hφ hK hKr hτ hτc hτK (hε m)
  have hεT : ∀ m : ℕ, T / ((m:ℝ) + 1) ≤ T := fun m =>
    div_le_self hT0.le (by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith)
  have hc0 : 0 ≤ c - a := sub_nonneg.2 hac
  let N : ℕ → Ω → ℝ := fun m x => (D₁ x - D x) (φ (J m (f x)))
  have hNm : ∀ m, AEMeasurable (N m) P := fun m => by
    refine aemeasurable_index (F := fun i x => (D₁ x - D x) (φ i)) (fun i => ?_)
      ((hJm m).comp_aemeasurable H.hc₁.1)
    exact (aemeasurable_apply H.g₁ (φ i)).sub ((aemeasurable_apply H.g (φ i)).mono_ac (Measure.absolutelyContinuous_of_le_smul H.hPQ))
  refine ⟨fun x => liminf (fun m => ENNReal.ofReal (N m x ^ 2)) atTop, ?_, ?_, ?_⟩
  · exact aemeasurable_liminf fun m => ((hNm m).pow_const 2).ennreal_ofReal
  · refine (lintegral_liminf_le' fun m => ((hNm m).pow_const 2).ennreal_ofReal).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun m => ?_))
    have hC : 0 ≤ 2 * Real.pi * e ^ 2 * ((2 * T) ^ 2 * ((c - a) * e)) := by positivity
    refine H.moment φ (hJm m) hC ?_ ?_
    on_goal 1 => filter_upwards [H.hs, H.hf] with x h1 h2 W hW t
    on_goal 2 => filter_upwards [H.hsQ, H.hfQ] with x h1 h2 W hW t
    all_goals
      obtain ⟨h3, h4⟩ := hJ m (f x) (points (A x)) h1.2 h2
      refine greenCov_le h2 hW (φ (J m (f x))) hK hac he hs hKR hR h3 (fun w hw => ?_) t
      have h5 := abs_sub_abs_le_abs_sub (pull (f x) (φ (J m (f x))) w) (τ w)
      linarith [h4 w hw, hT w, hεT m]
  · filter_upwards [H.hs, H.hf, H.hd] with x h1 h2 h3 h5
    obtain ⟨d, hd, hrep⟩ := h3
    have hfK : MapsTo (f x) K (points (B x)) := h5.mono_left hKr
    have hfc : ContinuousOn (f x) (halfDisk r) := h2.2.1.continuousOn
    have hdc : ContinuousOn (fun w => d (f x w)) K :=
      hd.continuousOn.comp (hfc.mono hKr) hfK
    have hval : ∀ w ∈ K, hvalue (D₁ x - D x) (f x w) = d (f x w) := fun w hw =>
      N26_2.hvalue_eq (B x).isOpen (h1.1.trans h1.2) hd hrep (hfK hw)
    have hlim : (∫ w, hvalue (D₁ x - D x) (f x w) * τ w) = ∫ w in K, d (f x w) * τ w := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun w hw => by
        rw [image_eq_zero_of_notMem_tsupport fun h' => hw (interior_subset (hτK h')), mul_zero]]
      exact setIntegral_congr_fun hK.isClosed.measurableSet fun w hw => by rw [hval w hw]
    have hN : ∀ m, N m x = ∫ w in K, d (f x w) * pull (f x) (φ (J m (f x))) w := fun m => by
      obtain ⟨h6, -⟩ := hJ m (f x) (points (A x)) h1.2 h2
      show (D₁ x - D x) (φ (J m (f x))) = _
      rw [hrep _ (h6.trans (image_subset_iff.2 hfK)), integral_through h2 _ hK hKr h6]
    obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hdc
    have hNlim : Tendsto (fun m => N m x) atTop (𝓝 (∫ w in K, d (f x w) * τ w)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      refine squeeze_zero (g := fun m : ℕ => |L| * T * volume.real K * (1 / ((m:ℝ) + 1)))
        (fun m => norm_nonneg _) (fun m => ?_) ?_
      · obtain ⟨-, h7⟩ := hJ m (f x) (points (A x)) h1.2 h2
        have i1 : IntegrableOn (fun w => d (f x w) * pull (f x) (φ (J m (f x))) w) K :=
          (hdc.mul ((continuousOn_pull h2 (φ (J m (f x))).continuous).mono hKr)).integrableOn_compact hK
        have i2 : IntegrableOn (fun w => d (f x w) * τ w) K :=
          (hdc.mul hτ.continuous.continuousOn).integrableOn_compact hK
        rw [hN m, ← integral_sub i1 i2]
        refine (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top (C := |L| * (T / ((m:ℝ) + 1)))
          fun w hw => ?_).trans_eq (by ring)
        rw [← mul_sub, norm_mul]
        exact mul_le_mul ((hL w hw).trans (le_abs_self L)) (h7 w hw) (norm_nonneg _) (abs_nonneg _)
      · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (|L| * T * volume.real K)
        rwa [mul_zero] at this
    rw [hlim]
    exact (ENNReal.tendsto_ofReal (hNlim.pow 2)).liminf_eq

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- The difference of the means in the chart is harmonic on the missed half disk. -/
theorem Odt.harmonic (H : Odt G₁ G mΩ P Q D₁ D A B f r c₀) :
    ∀ᵐ x ∂P, MapsTo (f x) (halfDisk r) (points (B x)) →
      Harmonic (halfDisk r) (hvalue (D₁ x - D x) ∘ f x) := by
  filter_upwards [H.hs, H.hf, H.hd] with x h1 h2 h3 h5
  obtain ⟨d, hd, hrep⟩ := h3
  have hcomp : Harmonic (halfDisk r) (d ∘ f x) :=
    LQGMetric.harmonicOnNhd_comp_holo (B x).isOpen (isOpen_hd r) hd h2.2.1 h5
  intro w hw
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hcomp w hw)
  filter_upwards [(isOpen_hd r).mem_nhds hw] with v hv
  exact hvalue_eq (B x).isOpen (h1.1.trans h1.2) hd hrep (h5 hv)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] mΩ in
theorem cst (h : c₀ < ⊤) : ∃ b : ℝ, 0 ≤ b ∧ ∀ Y : ℝ, (2 + 2 * c₀) * ENNReal.ofReal Y = 4 * ENNReal.ofReal (b * Y) := by
  refine ⟨(2 + 2 * c₀.toReal) / 4, by positivity, fun Y => ?_⟩
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by simp
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have e : (2 + 2 * c₀) = ENNReal.ofReal (2 + 2 * c₀.toReal) := by
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal h.ne, ← h2]
  rw [e, h4, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- **Point values** have a uniformly bounded second moment on smaller half disks. -/
theorem Odt.point_moment (H : Odt G₁ G mΩ P Q D₁ D A B f r c₀) {u : ℝ} (hu0 : 0 < u) (hu : u < r) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ w ∈ halfDisk u, ∃ Z : Ω → ℝ≥0∞, AEMeasurable Z P ∧ ∫⁻ x, Z x ∂P ≤ C ∧
      ∀ᵐ x ∂P, x ∈ {x | MapsTo (f x) (halfDisk r) (points (B x))} →
        Z x = ENNReal.ofReal ((hvalue (D₁ x - D x) ∘ f x) w ^ 2) := by
  set κ : ℝ := min (1 / 4) ((r - u) / (16 * u)) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hκ1 : κ ≤ 1 / 4 := min_le_left _ _
  have hκ2 : κ * u ≤ (r - u) / 16 := by
    calc κ * u ≤ (r - u) / (16 * u) * u := mul_le_mul_of_nonneg_right (min_le_right _ _) hu0.le
      _ = _ := by field_simp
  have hbm := bumpMass_pos
  set e₁ : ℝ := expNegInvGlue 1 with he₁
  have he₁0 : 0 < e₁ := expNegInvGlue.pos_of_pos one_pos
  refine ⟨(2 + 2 * c₀) * ENNReal.ofReal (384 * Real.pi * e₁ ^ 2 / (κ ^ 3 * bumpMass ^ 2)),
    ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨by simp, ENNReal.mul_lt_top (by simp) H.hc0⟩) ENNReal.ofReal_lt_top, fun w hw => ?_⟩
  have hy : 0 < w.im := hw.1
  have hyu : w.im ≤ u := ((le_abs_self _).trans (Complex.abs_im_le_norm w)).trans
    (mem_ball_zero_iff.1 hw.2).le
  set δ : ℝ := κ * w.im with hδ
  have hδ0 : 0 < δ := mul_pos hκ0 hy
  have hδ1 : δ ≤ w.im / 4 := by rw [hδ]; nlinarith
  have hδ2 : δ ≤ (r - u) / 16 := (mul_le_mul_of_nonneg_left hyu hκ0.le).trans hκ2
  have hm : 0 < δ ^ 2 * bumpMass := by positivity
  let τ : ℂ → ℝ := fun v => (δ ^ 2 * bumpMass)⁻¹ * bumpFun w δ v
  have hτs : tsupport τ ⊆ closedBall w δ := by
    refine (closure_mono fun v hv => ?_).trans (tsupport_bumpFun_subset hδ0)
    exact right_ne_zero_of_mul hv
  have hR := bump_rect (s := (u + r) / 2) hw hδ0 (by linarith)
  obtain ⟨Z, h1, h2, h3⟩ := H.exists_reading (isCompact_closedBall w (2 * δ))
    (a := w.re - 3 * δ) (c := w.re + 3 * δ) (e := w.im + 2 * δ) (s := (u + r) / 2)
    (T := (δ ^ 2 * bumpMass)⁻¹ * e₁) (by linarith) (by linarith) (by linarith)
    (closedBall_sub_rect hδ0 (by linarith)) hR (τ := τ) (contDiff_const.mul (contDiff_bumpFun w δ))
    ((isCompact_closedBall w δ).of_isClosed_subset (isClosed_tsupport _) hτs)
    (hτs.trans ((closedBall_subset_ball (by linarith)).trans ball_subset_interior_closedBall))
    (by positivity) (fun v => by
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hm.le) (bumpFun_nonneg w δ v))]
      exact mul_le_mul_of_nonneg_left (bumpFun_le w δ v) (inv_nonneg.2 hm.le))
  refine ⟨Z, h1, h2.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _), ?_⟩
  · have h4 : (w.im + 2 * δ) ^ 3 ≤ (2 * w.im) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    calc 2 * Real.pi * (w.im + 2 * δ) ^ 2 * ((2 * ((δ ^ 2 * bumpMass)⁻¹ * e₁)) ^ 2 *
          ((w.re + 3 * δ - (w.re - 3 * δ)) * (w.im + 2 * δ)))
        = (w.im + 2 * δ) ^ 3 * (48 * Real.pi * e₁ ^ 2 * δ * ((δ ^ 2 * bumpMass)⁻¹) ^ 2) := by ring
      _ ≤ (2 * w.im) ^ 3 * (48 * Real.pi * e₁ ^ 2 * δ * ((δ ^ 2 * bumpMass)⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 384 * Real.pi * e₁ ^ 2 / (κ ^ 3 * bumpMass ^ 2) := by
          rw [hδ]
          field_simp
          ring
  · filter_upwards [h3, H.harmonic] with x h5 h6 hx
    rw [h5 hx]
    congr 2
    have hsub : closedBall w δ ⊆ halfDisk r := by
      refine fun v hv => ⟨?_, ball_subset_ball (by linarith) (hR (closedBall_sub_rect hδ0 (by linarith)
        (closedBall_subset_closedBall (by linarith) hv)))⟩
      exact (closedBall_sub_rect hδ0 (by linarith) (closedBall_subset_closedBall (by linarith) hv)).2.1
    have h7 := integral_mul_bumpFun_of_harmonic (isOpen_hd r) (h6 hx) hδ0 hsub
    calc ∫ v, hvalue (D₁ x - D x) (f x v) * τ v
        = (δ ^ 2 * bumpMass)⁻¹ * ∫ v, (hvalue (D₁ x - D x) ∘ f x) v * bumpFun w δ v := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun v => by
            show _ * ((δ ^ 2 * bumpMass)⁻¹ * bumpFun w δ v) = _ * (_ * _)
            simp only [comp_apply]; ring)
      _ = _ := by rw [h7]; field_simp

/-- **Local integrability** up to the diameter. -/
theorem Odt.integrable (H : Odt G₁ G mΩ P Q D₁ D A B f r c₀) (hr : 0 < r) :
    ∀ᵐ x ∂P, MapsTo (f x) (halfDisk r) (points (B x)) →
      LocallyIntegrableOn (oddExt (hvalue (D₁ x - D x) ∘ f x)) (ball (0 : ℂ) r) := by
  let u : ℕ → ℝ := fun n => r * (1 - 1 / ((n:ℝ) + 2))
  have hn2 : ∀ n : ℕ, 0 < 1 / ((n:ℝ) + 2) ∧ 1 / ((n:ℝ) + 2) < 1 := fun n =>
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]⟩
  have hu0 : ∀ n, 0 < u n := fun n => mul_pos hr (by linarith [(hn2 n).2])
  have hur : ∀ n, u n < r := fun n => by
    show r * (1 - 1 / ((n:ℝ) + 2)) < r
    nlinarith [(hn2 n).1]
  have hulim : Tendsto u atTop (𝓝 r) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp only [comp_apply]
      push_cast
      ring_nf
    have := (tendsto_const_nhds (x := (1:ℝ))).sub h1 |>.const_mul r
    simpa [u] using this
  have hsub : ∀ n, halfDisk (u n) ⊆ halfDisk r := fun n w hw => ⟨hw.1, ball_subset_ball (hur n).le hw.2⟩
  have hvol : ∀ n, volume (halfDisk (u n)) < ⊤ := fun n =>
    (measure_mono (halfDisk_subset_ball _)).trans_lt measure_ball_lt_top
  have hne : ∀ n, (halfDisk (u n)).Nonempty := fun n => by
    refine ⟨((u n / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · show 0 < (((u n / 2 : ℝ) : ℂ) * Complex.I).im
      simpa using hu0 n
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos (hu0 n))]
      exact half_lt_self (hu0 n)
  have hsq : ∀ᵐ x ∂P, ∀ n, x ∈ {x | MapsTo (f x) (halfDisk r) (points (B x))} →
      ∫⁻ w in halfDisk (u n), ENNReal.ofReal ((hvalue (D₁ x - D x) ∘ f x) w ^ 2) < ⊤ :=
    ae_all_iff.2 fun n => by
      obtain ⟨C, hC, h1⟩ := H.point_moment (hu0 n) (hur n)
      refine ae_lintegral_sq_lt_top (g := fun x => hvalue (D₁ x - D x) ∘ f x)
        (isOpen_hd _) (hne n) (hvol n) hC ?_ h1
      filter_upwards [H.harmonic] with x hx hE
      exact (hx hE).continuousOn.mono (hsub n)
  filter_upwards [hsq, H.harmonic] with x h1 h2 hE
  exact locallyIntegrableOn_of_halfDisks hulim fun n =>
    integrableOn_of_sq (isOpen_hd _) (hvol n) ((h2 hE).continuousOn.mono (hsub n)) (h1 n hE)

/-- **One dyadic transverse reading at the bank tends to zero.** -/
theorem Odt.bank_tendsto (H : Odt G₁ G mΩ P Q D₁ D A B f r c₀) {ψ : ℝ → ℝ} (hψ : smoothReal ψ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hψS : tsupport ψ ⊆ Ioo (-ρ) ρ) :
    ∀ᵐ x ∂P, x ∈ {x | MapsTo (f x) (halfDisk r) (points (B x))} →
      Tendsto (fun n => against (hvalue (D₁ x - D x) ∘ f x) (bankTest (hCap r) ψ n)) atTop (𝓝 0) := by
  obtain ⟨T₁, hT₁⟩ := (isCompact_Icc (a := -ρ) (b := ρ)).exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  obtain ⟨T₂, hT₂⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    bb_spec.1.continuous.continuousOn
  have hb1 : ∀ x, |ψ x| ≤ |T₁| + 1 := fun x => by
    by_cases hx : x ∈ Icc (-ρ) ρ
    · have := hT₁ x hx
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self T₁]
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hx (Ioo_subset_Icc_self (hψS h')), abs_zero]
      positivity
  have hb2 : ∀ t, |bb t| ≤ |T₂| + 1 := fun t => by
    by_cases ht : t ∈ Icc (1 / 2 : ℝ) 1
    · have := hT₂ t ht
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self T₂]
    · rw [bb_spec.2.1 t fun h' => ht (Ioo_subset_Icc_self h'), abs_zero]
      positivity
  set S₀ : ℝ := (|T₁| + 1) * (|T₂| + 1) with hS₀
  have hS₀0 : 0 < S₀ := by positivity
  set ρ₂ : ℝ := (2 * ρ + r) / 3 with hρ₂
  set ρ₃ : ℝ := (ρ + 2 * r) / 3 with hρ₃
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 / (2:ℝ) ^ m < (r - ρ₃) / 2 := by
    have hlim : Tendsto (fun n : ℕ => 2 * ((1:ℝ) / 2) ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1:ℝ) / 2) (by norm_num) (by norm_num)).const_mul 2
      rwa [mul_zero] at this
    obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds (show 0 < (r - ρ₃) / 2 by rw [hρ₃]; linarith))).exists
    exact ⟨m, by rwa [one_div, inv_pow, ← div_eq_mul_inv] at hm⟩
  have hd1 : ∀ n : ℕ, 2 / (2:ℝ) ^ (n + m) ≤ 2 / (2:ℝ) ^ m := fun n =>
    div_le_div_of_nonneg_left zero_le_two (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_add_left m n))
  obtain ⟨b₀, hb₀, hbY⟩ := cst H.hc0
  refine (ae_tendsto_zero (P := P) (E := {x | MapsTo (f x) (halfDisk r) (points (B x))})
    (I := fun n x => against (hvalue (D₁ x - D x) ∘ f x) (bankTest (hCap r) ψ (n + m)))
    (C := b₀ * (128 * Real.pi * S₀ ^ 2 * ρ₃)) (mul_nonneg hb₀ (mul_nonneg (by positivity) (by rw [hρ₃]; linarith))) fun n => ?_).mono
    fun x hx hE => (tendsto_add_atTop_iff_nat m).1 (hx hE)
  set d : ℝ := (2:ℝ) ^ (n + m) with hd
  have hd0 : 0 < d := by positivity
  have hdm : 2 / d < (r - ρ₃) / 2 := (hd1 n).trans_lt hm
  have hρ30 : 0 < ρ₃ := by rw [hρ₃]; linarith
  have hsupp : tsupport (gb bb ψ d) ⊆ interior (bankBox ρ₂ d) := by
    have hopen : IsOpen {z : ℂ | z.re ∈ Ioo (-ρ₂) ρ₂ ∧ z.im ∈ Ioo (1 / (4 * d)) (2 / d)} :=
      (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
    refine Subset.trans ?_ (interior_maximal (fun z hz =>
      mem_bankBox.2 ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩) hopen)
    intro z hz
    obtain ⟨h1, h2⟩ := transverse_support hd0 hψS hz
    have h3 := hψS h1
    have h4 : 1 / (4 * d) < 1 / (2 * d) := by
      apply one_div_lt_one_div_of_lt <;> linarith
    have h5 : d⁻¹ < 2 / d := by rw [← one_div]; gcongr; norm_num
    exact ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, h4.trans_le h2.1, h2.2.trans_lt h5⟩
  have hbox : bankBox ρ₂ d ⊆ bankRect (-ρ₃) ρ₃ (2 / d) := fun z hz => by
    obtain ⟨h1, h2⟩ := mem_bankBox.1 hz
    refine ⟨⟨?_, ?_⟩, ?_, h2.2⟩
    · change -ρ₃ < z.re; linarith [h1.1]
    · change z.re ≤ ρ₃; linarith [h1.2]
    · change 0 < z.im; exact (by positivity : 0 < 1 / (4 * d)).trans_le h2.1
  obtain ⟨Z, h1, h2, h3⟩ := H.exists_reading (isCompact_bankBox ρ₂ d) (a := -ρ₃) (c := ρ₃) (e := 2 / d)
    (s := (r + ρ₃) / 2) (T := S₀ * d) (by linarith) (by positivity) (by rw [hρ₃]; linarith) hbox
    (bankRect_subset_ball hρ30.le (by positivity) (by linarith)) (transverse_smooth hψ d)
    (transverse_compact hρ.le hd0 hψS) hsupp (by positivity) (fun w => by
      show |ψ w.re * d * bb (d * w.im)| ≤ _
      rw [abs_mul, abs_mul, abs_of_pos hd0]
      calc |ψ w.re| * d * |bb (d * w.im)| ≤ (|T₁| + 1) * d * (|T₂| + 1) := by
            gcongr
            · exact hb1 _
            · exact hb2 _
        _ = S₀ * d := by rw [hS₀]; ring)
  refine ⟨Z, h1, h2.trans ((hbY _).trans_le (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)), ?_⟩
  · have e1 : 2 * Real.pi * (2 / d) ^ 2 * ((2 * (S₀ * d)) ^ 2 * ((ρ₃ - -ρ₃) * (2 / d))) =
        128 * Real.pi * S₀ ^ 2 * ρ₃ * (1 / d) := by
      field_simp
      ring
    rw [e1, mul_assoc b₀]
    refine mul_le_mul_of_nonneg_left ?_ hb₀
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [one_div_pow, hd]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_add_right n m))
  · filter_upwards [h3] with x hx hE
    rw [hx hE]
    have hinv : ρ + ((2:ℝ) ^ (n + m))⁻¹ < r := by
      have : ((2:ℝ) ^ (n + m))⁻¹ ≤ 2 / d := by rw [← one_div]; gcongr; norm_num
      linarith
    congr 2
    show _ = ∫ z, hvalue (D₁ x - D x) (f x z) * (bankTest (hCap r) ψ (n + m) : ℂ → ℝ) z
    rw [bankTest_exact hρ.le hψ hψS hinv]

/-- **Two residual fields at a bank which the later observation has missed.** -/
theorem odt_of (H : Odt G₁ G mΩ P Q D₁ D A B f r c₀) : ∀ᵐ x ∂P, MapsTo (f x) (halfDisk r) (points (B x)) →
    ∀ u ∈ Ioo 0 r, oddAcross u (hvalue (D₁ x - D x) ∘ f x) := by
  obtain ⟨x₀, hx₀⟩ := H.hf.exists
  have hr : 0 < r := hx₀.1
  let V : TopologicalSpace.Opens ℂ := ⟨ball 0 r, isOpen_ball⟩
  have hall : ∀ᵐ x ∂P, ∀ j : ℕ × ℕ, x ∈ {x | MapsTo (f x) (halfDisk r) (points (B x))} →
      Tendsto (fun n => against (hvalue (D₁ x - D x) ∘ f x)
        (bankTest (hCap r) (dI (oddPart (distGen V j))) n)) atTop (𝓝 0) := ae_all_iff.2 fun j => by
    obtain ⟨h1, -, h3⟩ := oddPart_mem (r := r) (φ := distGen V j)
      ⟨(distGen V j).contDiff, (distGen V j).hasCompactSupport, (distGen V j).tsupport_subset⟩
    obtain ⟨h4, ρ, h5, h6, h7⟩ := trace_support h1 h3 hr
    exact H.bank_tendsto h4 h5 h6 h7
  filter_upwards [H.harmonic, H.integrable hr, hall] with x h1 h2 h3 hE u hu
  exact oddAcross_mono hu.2.le (oddAcross_of_countable hr (h1 hE) (h2 hE) fun j => h3 j hE)

end IGBlueprint.Lib.N40_4Fin
