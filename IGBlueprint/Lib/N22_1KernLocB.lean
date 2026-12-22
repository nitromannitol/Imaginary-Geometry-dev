import IGBlueprint.Lib.N22_1KernLoc

/-!
# Node 22.1, the conditional law of the ray: locality for the proper field (second part)

`proper_local`: a bounded function of the proper field on `U` which is unchanged (in the sense of
characters) by every direction supported off a compact set `K` is a function of the field on any
window `O` around `K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Kern

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin LQGMetric.MarkovHarm QuantumZipper QuantumZipper.K3 LQGMetric.MarkovNorm

variable {U V O : Window} {m : ℂ → ℝ} {p : Seed}

theorem anch_proper (hU : properData U m) : Anch U := anch_of_adm hU.1.2 ⟨0, hU.2.2.1⟩

theorem ne_proper (hU : properData U m) : (U : Set ℂ).Nonempty := ⟨0, hU.2.2.1⟩

theorem regular_lap (hU : properData U m) (θ : zsSub (U : Set ℂ)) :
    regular U m (cmTestOn θ) = 0 := by
  rw [N25_2.regular_apply (locallyIntegrableOn_of_proper hU)]
  exact LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic U.isOpen hU.2.2.2.2 (zsTest θ.2)
    θ.2.2.2

theorem lap_neg (θ : zsSub (U : Set ℂ)) : cmTestOn (-θ) = -cmTestOn θ := by
  have h := lapT_neg θ
  ext z
  exact DFunLike.congr_fun h z

section Law

variable {W : Measure (Fld U)} [IsFiniteMeasure W]

theorem mean_cc (hU : properData U m) (hG : GFF W id m) (φ : Test U) :
    ∫ x, cc m φ x ∂W = ((Real.exp (-(‖rz U (ex φ)‖ ^ 2 / 2)) : ℝ) : ℂ) := by
  have h1 := N26_1Fin.gff_char hU.1.2 hG φ
  simp only [cc_eq]
  rw [integral_mul_const]
  refine (congrArg (· * _) h1).trans ?_
  rw [N25_2.regular_apply (locallyIntegrableOn_of_proper hU),
    show greenCov (points U) φ φ = ‖rz U (ex φ)‖ ^ 2 from gc_self (anch_proper hU) (ex φ)]
  unfold charGaussian cis
  rw [Complex.ofReal_exp]
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

/-- Centred characters of nearby tests are close. -/
theorem norm_cv_sub_le (hU : properData U m) (hG : GFF W id m) (φ ψ : Test U) :
    ‖cv m W φ - cv m W ψ‖ ≤ ‖rz U (ex (ψ + -φ))‖ := by
  have hself : ∀ φ : Test U, ‖cv m W φ‖ ^ 2 = 1 := fun φ => by
    have h1 : inner ℂ (cv m W φ) (cv m W φ) = (1 : ℂ) := by
      rw [inner_cv, add_neg_cancel, mean_cc hU hG]
      have h0 : rz U (ex (0 : Test U)) = 0 := by
        have := rz_smul (anch_proper hU) (ne_proper hU) 0 (ex (0 : Test U))
        rw [zero_smul, zero_smul] at this
        rw [← this]; congr 1
      rw [h0]; simp
    rw [inner_self_eq_norm_sq_to_K] at h1
    exact Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans (h1.trans Complex.ofReal_one.symm))
  have h3 := @norm_sub_sq ℂ _ _ _ _ (cv m W φ) (cv m W ψ)
  rw [hself, hself, inner_cv, mean_cc hU hG] at h3
  have h4 : RCLike.re ((Real.exp (-(‖rz U (ex (ψ + -φ))‖ ^ 2 / 2)) : ℝ) : ℂ) =
      Real.exp (-(‖rz U (ex (ψ + -φ))‖ ^ 2 / 2)) := Complex.ofReal_re _
  rw [h4] at h3
  have h5 := Real.add_one_le_exp (-(‖rz U (ex (ψ + -φ))‖ ^ 2 / 2))
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h3]
  linarith

/-- the weighted characters transform under `Lθ` as those of the field -/
def Inv1 (W : Measure (Fld U)) (b : Fld U → ℂ) (θ : zsSub (U : Set ℂ)) : Prop :=
  ∀ χ : Test U, ∫ g, cis (g (χ + cmTestOn θ)) * b g ∂W =
    (Real.exp (-(gradEnergy θ.1 / 2) - ∫ z, χ z * θ.1 z) : ℂ) * ∫ g, cis (g χ) * b g ∂W

omit [IsFiniteMeasure W] in
theorem inv_cc (hU : properData U m) {b : Fld U → ℂ} {θ : zsSub (U : Set ℂ)} (h : Inv1 W b θ)
    (χ : Test U) : ∫ g, cc m (χ + cmTestOn θ) g * b g ∂W =
      ((Real.exp (-(gradEnergy θ.1 / 2) - ∫ z, χ z * θ.1 z) : ℝ) : ℂ) *
        ∫ g, cc m χ g * b g ∂W := by
  have h1 := h χ
  have e : ∀ φ : Test U, ∫ g, cc m φ g * b g ∂W =
      cis (-(regular U m φ)) * ∫ g, cis (g φ) * b g ∂W := fun φ => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    show cc m φ g * b g = _
    rw [cc_eq]; ring
  rw [e, e, h1, map_add, regular_lap hU, add_zero]
  push_cast; ring

theorem inv_one (hU : properData U m) (hG : GFF W id m) (θ : zsSub (U : Set ℂ)) (χ : Test U) :
    ∫ g, cc m (χ + cmTestOn θ) g ∂W =
      ((Real.exp (-(gradEnergy θ.1 / 2) - ∫ z, χ z * θ.1 z) : ℝ) : ℂ) * ∫ g, cc m χ g ∂W := by
  rw [mean_cc hU hG, mean_cc hU hG, ← Complex.ofReal_mul, ← Real.exp_add, ex_add, ex_lap,
    ← gc_self (anch_proper hU), ← gc_self (anch_proper hU),
    gc_add_lap (anch_proper hU) (ne_proper hU), en_eq_grad θ.2]
  have : ∫ z, θ.1 z * ex χ z = ∫ z, χ z * θ.1 z :=
    integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  rw [this]
  congr 2
  ring

/-- A centred character of a test supported in `O` is read on `O`. -/
theorem cv_mem (hOU : O ≤ U) (φ : Test U) (hs : tsupport φ ⊆ points O) :
    cv m W φ ∈ lpMeas ℂ ℂ (MeasurableSpace.comap (fun g : Fld U => restrictField O g) inferInstance)
      2 W := by
  let φ' : Test O := ⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩
  have he : ∀ g : Fld U, g φ = restrictField O g φ' := fun g => by
    rw [N2_3R.restrictField_apply hOU]
    congr 1
    exact (N26_1Fin.asTest_eq φ fun _ => rfl).symm
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  refine AEStronglyMeasurable.congr ?_ (memLp_cc (m := m) (W := W) φ).coeFn_toLp.symm
  have h1 : cc (U := U) m φ = (fun y : Fld O => cis (y φ') * cis (-(regular U m φ))) ∘
      fun g => restrictField O g := funext fun g => by
    show _ = cis (restrictField O g φ') * _
    rw [cc_eq, he]
  rw [h1]
  exact (((measurable_cisp φ').mul_const _).stronglyMeasurable.comp_measurable
    (comap_measurable _)).aestronglyMeasurable

/-- **Locality for the proper field.** -/
theorem proper_local (hU : properData U m) (hG : GFF W id m) {K : Set ℂ} (hK : IsCompact K)
    (hKO : K ⊆ points O) (hOU : O ≤ U) {b : Fld U → ℂ} (hb : MemLp b 2 W)
    (hinv : ∀ θ : zsSub (U : Set ℂ), tsupport θ.1 ⊆ Kᶜ → Inv1 W b θ) :
    AEStronglyMeasurable[MeasurableSpace.comap (fun g : Fld U => restrictField O g) inferInstance]
      b W := by
  have hA := anch_proper hU
  have hne := ne_proper hU
  choose θ χ a y hθK hχO hθa hχy hay hyo using fun φ : Test U =>
    exists_split_test hA hne hK O.isOpen hKO hOU φ
  have hya : ∀ φ ψ, inner ℝ (a φ) (y ψ) = 0 := fun φ ψ =>
    tendsto_nhds_unique ((hθa φ).inner (𝕜 := ℝ) (tendsto_const_nhds (x := y ψ)))
      (tendsto_const_nhds.congr fun n => (hyo ψ (θ φ n) (hθK φ n)).symm)
  let v : Test U → ℕ → Test U := fun φ n => χ φ n + cmTestOn (θ φ n)
  have hY : ∀ φ, ∃ Y : Lp ℂ 2 W, Tendsto (fun n => cv m W (χ φ n)) atTop (𝓝 Y) :=
    fun φ => by
      refine cauchySeq_tendsto_of_complete ?_
      have hc : CauchySeq fun n => rz U (ex (χ φ n)) := (hχy φ).cauchySeq
      rw [Metric.cauchySeq_iff] at hc ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hc ε hε
      refine ⟨N, fun n hn k hk => ?_⟩
      refine lt_of_le_of_lt ?_ (hN k hk n hn)
      rw [dist_eq_norm, dist_eq_norm]
      refine (norm_cv_sub_le hU hG _ _).trans (le_of_eq ?_)
      rw [ex_add, ex_neg, rz_add hA hne, rz_neg hA hne, sub_eq_add_neg]
  choose Y hY using hY
  have hX : ∀ φ, Tendsto (fun n => cv m W (v φ n)) atTop (𝓝 (cv m W φ)) := fun φ => by
    have h1 : ∀ n, rz U (ex (φ + -(v φ n))) =
        (a φ + y φ) - rz U (ex (χ φ n)) - gradLin U (θ φ n) := fun n => by
      rw [ex_add, ex_neg, rz_add hA hne, rz_neg hA hne, hay, ex_add, ex_lap, rz_add hA hne,
        rz_lap hA hne]
      abel
    have h2 : Tendsto (fun n => ‖(a φ + y φ) - rz U (ex (χ φ n)) - gradLin U (θ φ n)‖) atTop
        (𝓝 0) := by
      have := (((tendsto_const_nhds (x := a φ + y φ)).sub (hχy φ)).sub (hθa φ)).norm
      simpa using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h2
    rw [← h1 n]
    exact norm_cv_sub_le hU hG _ _
  have hcross : ∀ φ ψ, Tendsto (fun n => ∫ z, χ ψ n z * (θ φ n).1 z) atTop (𝓝 0) := fun φ ψ => by
    have h1 := (hθa φ).inner (𝕜 := ℝ) (hχy ψ)
    rw [hya φ ψ] at h1
    refine h1.congr fun n => ?_
    rw [real_inner_comm, inner_rz hA hne]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  have hint : ∀ (f : Test U) φ n, Integrable fun z => f z * (θ φ n).1 z := fun f φ n =>
    (f.continuous.mul (θ φ n).2.1.continuous).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_right
  have hE : ∀ φ, Tendsto (fun n => gradEnergy (θ φ n).1) atTop (𝓝 (‖a φ‖ ^ 2)) := fun φ => by
    refine ((hθa φ).norm.pow 2).congr fun n => ?_
    rw [ngl, en_eq_grad (θ φ n).2]
  -- the common limit argument
  have key : ∀ φ (B : Lp ℂ 2 W) (Bn : ℕ → Lp ℂ 2 W) (e : ℕ → ℝ),
      Tendsto Bn atTop (𝓝 B) → Tendsto e atTop (𝓝 0) →
      (∀ n, inner ℂ (cv m W (v φ n)) (Bn n) =
        ((Real.exp (-(gradEnergy (θ φ n).1 / 2) - e n) : ℝ) : ℂ) *
          inner ℂ (cv m W (χ φ n)) (Bn n)) →
      inner ℂ (cv m W φ - ((Real.exp (-(‖a φ‖ ^ 2 / 2)) : ℝ) : ℂ) • Y φ) B = 0 := by
    intro φ B Bn e hB he h
    have h1 := (hX φ).inner (𝕜 := ℂ) hB
    have h2 : Tendsto (fun n => Real.exp (-(gradEnergy (θ φ n).1 / 2) - e n)) atTop
        (𝓝 (Real.exp (-(‖a φ‖ ^ 2 / 2) - 0))) :=
      (Real.continuous_exp.tendsto _).comp ((((hE φ).div_const 2).neg).sub he)
    rw [sub_zero] at h2
    have h3 := ((Complex.continuous_ofReal.tendsto _).comp h2).mul ((hY φ).inner (𝕜 := ℂ) hB)
    have h4 := tendsto_nhds_unique (h1.congr h) h3
    rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, h4, sub_self]
  have hEneg : ∀ φ n, gradEnergy (-θ φ n).1 = gradEnergy (θ φ n).1 := fun φ n => by
    have := gradEnergy_smul (-1) (θ φ n).1
    rw [neg_one_smul] at this
    rw [show (-θ φ n).1 = -(θ φ n).1 from rfl, this]; ring
  have hsneg : ∀ φ n, tsupport (-θ φ n).1 ⊆ Kᶜ := fun φ n => by
    rw [show (-θ φ n).1 = -(θ φ n).1 from rfl, tsupport_neg]; exact hθK φ n
  set S := lpMeas ℂ ℂ (MeasurableSpace.comap (fun g : Fld U => restrictField O g) inferInstance) 2
    W with hS
  have hSc : IsClosed (S : Set (Lp ℂ 2 W)) := by
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    exact isClosed_aestronglyMeasurable (N2_3R.measurable_restrictField hOU).comap_le
  have hmem : hb.toLp b ∈ S := by
    refine mem_of_split (cv m W) Y
      (fun φ => ((Real.exp (-(‖a φ‖ ^ 2 / 2)) : ℝ) : ℂ)) S hSc (fun φ => ?_) (fun φ ψ => ?_)
      cv_total fun φ => ?_
    · exact hSc.mem_of_tendsto (hY φ) (Eventually.of_forall fun n => cv_mem hOU _ (hχO φ n))
    · refine key φ _ (fun n => cv m W (χ ψ n))
        (fun n => ∫ z, χ φ n z * (θ φ n).1 z - χ ψ n z * (θ φ n).1 z) (hY ψ) ?_ fun n => ?_
      · have := (hcross φ φ).sub (hcross φ ψ)
        rw [sub_zero] at this
        exact this.congr fun n => (integral_sub (hint _ φ n) (hint _ φ n)).symm
      · have h1 := inv_one hU hG (-θ φ n) (χ ψ n + -(χ φ n))
        rw [inner_cv, inner_cv]
        have e1 : χ ψ n + -(v φ n) = χ ψ n + -(χ φ n) + cmTestOn (-θ φ n) := by
          rw [lap_neg]
          show _ + -(χ φ n + cmTestOn (θ φ n)) = _
          abel
        rw [e1, h1, hEneg]
        congr 4
        congr 1; funext z
        show (χ ψ n z + -(χ φ n z)) * -(θ φ n).1 z = _
        ring
    · refine key φ _ (fun _ => hb.toLp b) (fun n => ∫ z, χ φ n z * (θ φ n).1 z)
        tendsto_const_nhds (hcross φ φ) fun n => ?_
      rw [inner_cv_toLp, inner_cv_toLp]
      have e1 : -(v φ n) = -(χ φ n) + cmTestOn (-θ φ n) := by
        rw [lap_neg]
        show -(χ φ n + cmTestOn (θ φ n)) = _
        abel
      rw [e1, inv_cc hU (hinv (-θ φ n) (hsneg φ n)), hEneg]
      congr 4
      congr 1; funext z
      show -(χ φ n z) * -(θ φ n).1 z = _
      ring
  rw [mem_lpMeas_iff_aestronglyMeasurable] at hmem
  exact hmem.congr hb.coeFn_toLp

end Law

end IGBlueprint.Lib.N22_1Kern
