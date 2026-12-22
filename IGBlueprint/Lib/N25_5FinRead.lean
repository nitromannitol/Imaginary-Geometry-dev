import IGBlueprint.Lib.N25_5FinMoment
import IGBlueprint.Lib.N25_5FinSelect
import IGBlueprint.Lib.N26_2L

/-! The difference of the two means, read through the bank chart against a fixed test of the half
disk, has a second moment bounded by the Green variance of the test at the bank
(Lib for node 25.5). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Function
open scoped ENNReal
open IGBlueprint LQGMetric

namespace IGBlueprint.Lib.N25_5Fin

open N25_5BankRectangle

/-- The hypotheses of node 25.5. -/
structure Setup {Ω : Type} (G₁ G mΩ : MeasurableSpace Ω) (P : Measure Ω) (b : Background)
    (h M₁ M : Ω → Fld b.U) (A B : Ω → Window) (f : Ω → ℂ → ℂ) (r : ℝ) : Prop where
  hg : G₁ ≤ G
  ha : G ≤ mΩ
  hs : ∀ᵐ x ∂P, B x ≤ A x ∧ A x ≤ b.U
  hm₁ : @SplitMean Ω mΩ b P G₁ h A M₁
  hm : @SplitMean Ω mΩ b P G h B M
  hc : @Recorded Ω mΩ (ℂ → ℂ) _ P G₁ f
  hf : ∀ᵐ x ∂P, bankChart (points (A x)) r (f x)

/-- The two means differ by a harmonic function where both are harmonic. -/
theorem exists_harmonic_sub {U : Window} {T T₁ : Fld U} {A B : Set ℂ} (hBA : B ⊆ A)
    (h : HarmonicDist T B) (h₁ : HarmonicDist T₁ A) :
    ∃ d, Harmonic B d ∧ Represents (T - T₁) B d := by
  obtain ⟨g, hg, hT⟩ := h
  obtain ⟨g₁, hg₁, hT₁⟩ := h₁
  have hg₁B : Harmonic B g₁ := fun z hz => hg₁ z (hBA hz)
  have hint : ∀ {u : ℂ → ℝ}, Harmonic B u → ∀ φ : Test U, tsupport φ ⊆ B →
      Integrable fun z => u z * φ z := fun {u} hu φ hφ => by
    have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
    have h1 : IntegrableOn (fun z => u z * φ z) (tsupport φ) :=
      ((hu.continuousOn.mono hφ).mul φ.continuous.continuousOn).integrableOn_compact hK
    exact h1.integrable_of_forall_notMem_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  refine ⟨fun z => g z - g₁ z, fun z hz => (hg z hz).sub (hg₁B z hz), fun φ hφ => ?_⟩
  show T φ - T₁ φ = _
  rw [hT φ hφ, hT₁ φ (hφ.trans hBA), ← integral_sub (hint hg φ hφ) (hint hg₁B φ hφ)]
  exact integral_congr_ae (Eventually.of_forall fun z => by show _ = (g z - g₁ z) * φ z; ring)

/-- Gluing over a countable random index. -/
theorem aemeasurable_index {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : ℕ → Ω → ℝ}
    (hF : ∀ i, AEMeasurable (F i) P) {J : Ω → ℕ} (hJ : AEMeasurable J P) :
    AEMeasurable (fun x => F (J x) x) P := by
  refine ⟨fun x => (hF (hJ.mk J x)).mk (F _) x, ?_, ?_⟩
  · have h : Measurable fun p : ℕ × Ω => (hF p.1).mk (F p.1) p.2 :=
      measurable_from_prod_countable_right fun i => (hF i).measurable_mk
    exact h.comp (hJ.measurable_mk.prodMk measurable_id)
  · filter_upwards [hJ.ae_eq_mk, ae_all_iff.2 fun i => (hF i).ae_eq_mk] with x h1 h2
    rw [← h1]
    exact h2 _

theorem aemeasurable_liminf {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : ℕ → Ω → ℝ≥0∞}
    (hF : ∀ i, AEMeasurable (F i) P) : AEMeasurable (fun x => liminf (fun i => F i x) atTop) P := by
  refine ⟨fun x => liminf (fun i => (hF i).mk (F i) x) atTop,
    Measurable.liminf fun i => (hF i).measurable_mk, ?_⟩
  filter_upwards [ae_all_iff.2 fun i => (hF i).ae_eq_mk] with x hx
  exact congrArg (fun u : ℕ → ℝ≥0∞ => liminf u atTop) (funext hx)

/-- The moment of one residual at the chosen test. -/
theorem moment_one {Ω : Type} {G mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Window} {W : Ω → Window} {Y : Ω → Fld U} (hG : G ≤ mΩ) (φ : ℕ → Test U) {J : Ω → ℕ}
    (hK : ∀ i, Known P G (J ⁻¹' {i})) (hY : @GreenGiven U Ω mΩ P G Y (fun _ => 0) (points ∘ W))
    {C : ℝ} (hC : 0 ≤ C) (hV : ∀ᵐ x ∂P, ∀ t : ℝ, greenCov (points (W x)) (t • φ (J x) : Test U)
      (t • φ (J x) : Test U) ≤ t ^ 2 * C) :
    ∫⁻ x, ENNReal.ofReal ((Y x (φ (J x))) ^ 2) ∂P ≤ ENNReal.ofReal C := by
  refine lintegral_index_le (F := fun i x => ENNReal.ofReal ((Y x (φ i)) ^ 2)) hG hK
    fun i S hS hSi => lintegral_sq_le hG hY (φ i) hS hC ?_
  filter_upwards [hV, hSi] with x h2 h3 hx t
  have := h2 t
  rwa [h3 hx] at this

variable {Ω : Type} {G₁ G mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {b : Background} {h M₁ M : Ω → Fld b.U} {A B : Ω → Window} {f : Ω → ℂ → ℂ} {r : ℝ}

theorem Setup.known (H : Setup G₁ G mΩ P b h M₁ M A B f r) {J : (ℂ → ℂ) → ℕ} (hJ : Measurable J) :
    ∀ i, Known P G₁ ((fun x => J (f x)) ⁻¹' {i}) := fun i =>
  H.hc.2 (J ⁻¹' {i}) (hJ (measurableSet_singleton i))

variable [IsProbabilityMeasure P]

/-- **The second moment of the difference at a chosen test.** -/
theorem Setup.moment (H : Setup G₁ G mΩ P b h M₁ M A B f r) (φ : ℕ → Test b.U)
    {J : (ℂ → ℂ) → ℕ} (hJ : Measurable J) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ᵐ x ∂P, ∀ W : Window, W ≤ A x → ∀ t : ℝ, greenCov (points W) (t • φ (J (f x)) : Test b.U)
      (t • φ (J (f x)) : Test b.U) ≤ t ^ 2 * C) :
    ∫⁻ x, ENNReal.ofReal (((M x - M₁ x) (φ (J (f x)))) ^ 2) ∂P ≤ 4 * ENNReal.ofReal C := by
  have hJm : AEMeasurable (fun x => J (f x)) P := hJ.comp_aemeasurable H.hc.1
  have k1 := moment_one (H.hg.trans H.ha) φ (H.known hJ) H.hm₁.2.2.2.2 hC
    (hV.mono fun x hx => hx (A x) le_rfl)
  have k2 := moment_one H.ha φ (fun i => by
    obtain ⟨S, hS, hSJ⟩ := H.known hJ i
    exact ⟨S, H.hg _ hS, hSJ⟩) H.hm.2.2.2.2 hC (by
      filter_upwards [hV, H.hs] with x h1 h2
      exact h1 (B x) h2.1)
  have hm1 : AEMeasurable (fun x => (h x - M₁ x) (φ (J (f x)))) P :=
    aemeasurable_index (F := fun i x => (h x - M₁ x) (φ i))
      (fun i => aemeasurable_apply H.hm₁.2.2.2.2 (φ i)) hJm
  calc ∫⁻ x, ENNReal.ofReal (((M x - M₁ x) (φ (J (f x)))) ^ 2) ∂P
      ≤ ∫⁻ x, (2 * ENNReal.ofReal (((h x - M₁ x) (φ (J (f x)))) ^ 2) +
          2 * ENNReal.ofReal (((h x - M x) (φ (J (f x)))) ^ 2)) ∂P := by
        refine lintegral_mono fun x => ?_
        have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
        rw [h2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        show (M x (φ (J (f x))) - M₁ x (φ (J (f x)))) ^ 2 ≤
          2 * (h x (φ (J (f x))) - M₁ x (φ (J (f x)))) ^ 2 +
            2 * (h x (φ (J (f x))) - M x (φ (J (f x)))) ^ 2
        nlinarith [sq_nonneg (h x (φ (J (f x))) - M₁ x (φ (J (f x))) + (h x (φ (J (f x))) - M x (φ (J (f x)))))]
    _ = 2 * ∫⁻ x, ENNReal.ofReal (((h x - M₁ x) (φ (J (f x)))) ^ 2) ∂P +
          2 * ∫⁻ x, ENNReal.ofReal (((h x - M x) (φ (J (f x)))) ^ 2) ∂P := by
        rw [lintegral_add_left' ((hm1.pow_const 2).ennreal_ofReal.const_mul 2),
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ ≤ 2 * ENNReal.ofReal C + 2 * ENNReal.ofReal C := by gcongr
    _ = 4 * ENNReal.ofReal C := by ring

/-- **Reading of a fixed test.** -/
theorem Setup.exists_reading (H : Setup G₁ G mΩ P b h M₁ M A B f r) {K : Set ℂ} (hK : IsCompact K)
    {a c e s T : ℝ} (hac : a ≤ c) (he : 0 ≤ e) (hs : s < r) (hKR : K ⊆ bankRect a c e)
    (hR : bankRect a c e ⊆ ball 0 s) {τ : ℂ → ℝ} (hτ : smooth τ) (hτc : HasCompactSupport τ)
    (hτK : tsupport τ ⊆ interior K) (hT0 : 0 < T) (hT : ∀ w, |τ w| ≤ T) :
    ∃ Z : Ω → ℝ≥0∞, AEMeasurable Z P ∧
      ∫⁻ x, Z x ∂P ≤ 4 * ENNReal.ofReal (2 * Real.pi * e ^ 2 * ((2 * T) ^ 2 * ((c - a) * e))) ∧
      ∀ᵐ x ∂P, MapsTo (f x) (halfDisk r) (points (B x)) →
        Z x = ENNReal.ofReal ((∫ w, hvalue (M x - M₁ x) (f x w) * τ w) ^ 2) := by
  have hKr : K ⊆ halfDisk r := fun w hw =>
    ⟨(hKR hw).2.1, ball_subset_ball hs.le (hR (hKR hw))⟩
  obtain ⟨φ, hφ⟩ := exists_testList b.U
  have hε : ∀ m : ℕ, 0 < T / ((m:ℝ) + 1) := fun m => by positivity
  choose J hJm hJ using fun m : ℕ => exists_select hφ hK hKr hτ hτc hτK (hε m)
  have hεT : ∀ m : ℕ, T / ((m:ℝ) + 1) ≤ T := fun m =>
    div_le_self hT0.le (by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith)
  have hc0 : 0 ≤ c - a := sub_nonneg.2 hac
  let N : ℕ → Ω → ℝ := fun m x => (M x - M₁ x) (φ (J m (f x)))
  have hNm : ∀ m, AEMeasurable (N m) P := fun m => by
    refine aemeasurable_index (F := fun i x => (M x - M₁ x) (φ i)) (fun i => ?_)
      ((hJm m).comp_aemeasurable H.hc.1)
    exact ((measurable_distOn_apply (φ i)).comp_aemeasurable H.hm.2.1).sub
      ((measurable_distOn_apply (φ i)).comp_aemeasurable H.hm₁.2.1)
  refine ⟨fun x => liminf (fun m => ENNReal.ofReal (N m x ^ 2)) atTop, ?_, ?_, ?_⟩
  · exact aemeasurable_liminf fun m => ((hNm m).pow_const 2).ennreal_ofReal
  · refine (lintegral_liminf_le' fun m => ((hNm m).pow_const 2).ennreal_ofReal).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun m => ?_))
    refine H.moment φ (hJm m) (by positivity) ?_
    filter_upwards [H.hs, H.hf] with x h1 h2 W hW t
    obtain ⟨h3, h4⟩ := hJ m (f x) (points (A x)) h1.2 h2
    refine greenCov_le h2 hW (φ (J m (f x))) hK hac he hs hKR hR h3 (fun w hw => ?_) t
    have h5 := abs_sub_abs_le_abs_sub (pull (f x) (φ (J m (f x))) w) (τ w)
    linarith [h4 w hw, hT w, hεT m]
  · filter_upwards [H.hs, H.hf, H.hm.2.2.2.1, H.hm₁.2.2.2.1] with x h1 h2 h3 h4 h5
    obtain ⟨d, hd, hrep⟩ := exists_harmonic_sub h1.1 h3 h4
    have hfK : MapsTo (f x) K (points (B x)) := h5.mono_left hKr
    have hfc : ContinuousOn (f x) (halfDisk r) := h2.2.1.continuousOn
    have hdc : ContinuousOn (fun w => d (f x w)) K :=
      hd.continuousOn.comp (hfc.mono hKr) hfK
    have hval : ∀ w ∈ K, hvalue (M x - M₁ x) (f x w) = d (f x w) := fun w hw =>
      N26_2.hvalue_eq (B x).isOpen (h1.1.trans h1.2) hd hrep (hfK hw)
    have hlim : (∫ w, hvalue (M x - M₁ x) (f x w) * τ w) = ∫ w in K, d (f x w) * τ w := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun w hw => by
        rw [image_eq_zero_of_notMem_tsupport fun h' => hw (interior_subset (hτK h')), mul_zero]]
      exact setIntegral_congr_fun hK.isClosed.measurableSet fun w hw => by rw [hval w hw]
    have hN : ∀ m, N m x = ∫ w in K, d (f x w) * pull (f x) (φ (J m (f x))) w := fun m => by
      obtain ⟨h6, -⟩ := hJ m (f x) (points (A x)) h1.2 h2
      show (M x - M₁ x) (φ (J m (f x))) = _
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

end IGBlueprint.Lib.N25_5Fin
