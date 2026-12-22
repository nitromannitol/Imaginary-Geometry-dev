import IGBlueprint.Lib.N22_1UniCG

/-!
# Node 22.1, uniqueness of the lift: the conditional means are integrable

* `char_center`: the characters of the centred field given the stopped record.
* `cg_of_char`: the centred field is conditionally Gaussian under a normalized restriction.
* `integrableOn_mean`: the conditional means are integrable where the early centre value is bounded.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Uni

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N22_1Noise

variable {V : Window} {p : Seed} {Q : Measure (RayPath × Fld ⊤)}
  {Mh : ℝ → TestC → ℝ × PlaneRay → ℝ} {S₀ T₀ : ℝ}

theorem measurable_rec1 (V : Window) (t : ℝ) :
    Measurable fun y : RayPath × Fld ⊤ => recP V t y.1 := (measurable_recP V t).comp measurable_fst

theorem measurable_ev (φ : TestC) : Measurable fun y : RayPath × Fld ⊤ => y.2 φ :=
  (measurable_distOn_apply _).comp measurable_snd

theorem cis_charGaussian (x v : ℝ) :
    cis (-x) * charGaussian x v = ((Real.exp (-(v / 2)) : ℝ) : ℂ) := by
  unfold cis charGaussian
  rw [← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  push_cast; ring

theorem char_smul (h : PlaneChar p V Q Mh) (t s : ℝ) (φ : TestC) :
    ∀ᵐ y ∂Q, Mh t (s • φ) (recP V t y.1) = s * Mh t φ (recP V t y.1) := by
  filter_upwards [h.lin t s 0 φ φ] with y hy
  rwa [zero_smul, add_zero, zero_mul, add_zero] at hy

/-- **Characters of the centred field given the stopped record.** -/
theorem char_center (h : PlaneChar p V Q Mh) (t s : ℝ) (φ : TestC) {w : ℝ × PlaneRay → ℂ}
    (hw : Measurable w) (hb : ∃ C, ∀ y, ‖w y‖ ≤ C) (hi : Integrable (fun y => w (recP V t y.1)) Q) :
    ∫ y, w (recP V t y.1) * cis (s * (y.2 φ - Mh t φ (recP V t y.1))) ∂Q =
      ∫ y, w (recP V t y.1) *
        ((Real.exp (-(s ^ 2 * greenCov (outP V t y.1) φ φ / 2)) : ℝ) : ℂ) ∂Q := by
  have hc : Measurable fun r => cis (-(s * Mh t φ r)) :=
    continuous_cis'.measurable.comp ((h.meas t φ).const_mul s).neg
  obtain ⟨C, hC⟩ := hb
  have hn : ∀ r, ‖w r * cis (-(s * Mh t φ r))‖ = ‖w r‖ := fun r => by
    rw [norm_mul, norm_cis1, mul_one]
  have h1 := h.char t (s • φ) (fun r => w r * cis (-(s * Mh t φ r))) (hw.mul hc)
    ⟨C, fun r => (hn r).trans_le (hC r)⟩
    (hi.mono ((hw.mul hc).comp (measurable_rec1 V t)).aestronglyMeasurable
      (Eventually.of_forall fun y => (hn _).le))
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) (h1.trans
    (integral_congr_ae ?_))
  · show _ = _ * _ * _
    rw [show y.2 (s • φ) = s * y.2 φ from map_smul _ _ _, mul_assoc, ← N21_2.cis_add]
    ring_nf
  · filter_upwards [char_smul h t s φ, h.adm] with y h2 h3
    have h4 := gc_smul' (h3.pit (cap_le V t _)) s φ
    show w _ * cis _ * charGaussian _ (greenCov (outP V t y.1) (s • φ : TestC) (s • φ : TestC)) = _
    rw [h2, show greenCov (outP V t y.1) (s • φ : TestC) (s • φ : TestC) = _ from h4, mul_assoc,
      cis_charGaussian]
    rfl

/-- **Conditional Gaussian laws under a normalized restriction.** -/
theorem cg_of_char (h : PlaneChar p V Q Mh) (t : ℝ) (φ : TestC) {A : Set (ℝ × PlaneRay)}
    (hA : MeasurableSet A) (hfin : Q ((fun y => recP V t y.1) ⁻¹' A) ≠ ⊤)
    (h0 : Q ((fun y => recP V t y.1) ⁻¹' A) ≠ 0) :
    haveI := cond_isProbabilityMeasure_of_finite h0 hfin
    CG (ProbabilityTheory.cond Q ((fun y => recP V t y.1) ⁻¹' A))
      (MeasurableSpace.comap (fun y : RayPath × Fld ⊤ => recP V t y.1) inferInstance)
      (fun y => y.2 φ - Mh t φ (recP V t y.1)) fun y => greenCov (outP V t y.1) φ φ := by
  have := cond_isProbabilityMeasure_of_finite h0 hfin
  have hr := measurable_rec1 V t
  have hac : ProbabilityTheory.cond Q ((fun y => recP V t y.1) ⁻¹' A) ≪ Q := cond_absolutelyContinuous
  have hA' : MeasurableSet ((fun y : RayPath × Fld ⊤ => recP V t y.1) ⁻¹' A) := hr hA
  obtain ⟨Gr, hGr, hGe⟩ := exists_green p V t φ
  refine ⟨((measurable_ev φ).sub ((h.meas t φ).comp hr)).aemeasurable, ?_, ?_, fun s S hS => ?_⟩
  · refine ⟨fun y => Gr (recP V t y.1),
      (hGr.comp (comap_measurable _)).stronglyMeasurable, hac.ae_le ?_⟩
    filter_upwards [h.adm] with y hy
    exact (hGe _ hy).symm
  · refine hac.ae_le ?_
    filter_upwards [h.adm] with y hy
    exact green_nonneg hy (cap_le V t _) φ
  · obtain ⟨B, hB, rfl⟩ := hS
    have hAB := hB.inter hA
    unfold ProbabilityTheory.cond
    rw [Measure.restrict_smul, integral_smul_measure, integral_smul_measure,
      Measure.restrict_restrict (hr hB), ← preimage_inter,
      ← integral_indicator (hr hAB), ← integral_indicator (hr hAB)]
    congr 1
    have h1 := char_center h t s φ (w := (B ∩ A).indicator fun _ => 1)
      (measurable_const.indicator hAB) ⟨1, fun r => by
        refine (norm_indicator_le_norm_self _ _).trans ?_
        rw [norm_one]⟩ (by
        have e : (fun y : RayPath × Fld ⊤ => (B ∩ A).indicator (fun _ => (1 : ℂ)) (recP V t y.1)) =
          ((fun y : RayPath × Fld ⊤ => recP V t y.1) ⁻¹' (B ∩ A)).indicator fun _ => 1 := rfl
        rw [e]
        refine (integrable_indicator_iff (hr hAB)).2 (integrableOn_const (ne_of_lt ?_))
        exact (measure_mono (preimage_mono inter_subset_right)).trans_lt hfin.lt_top)
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) (h1.trans
      (integral_congr_ae (Eventually.of_forall fun y => ?_)))
    all_goals
      by_cases hy : recP V t y.1 ∈ B ∩ A
      · beta_reduce
        rw [indicator_of_mem hy, indicator_of_mem (show y ∈ (fun y => recP V t y.1) ⁻¹' (B ∩ A) from hy), one_mul]
      · beta_reduce
        rw [indicator_of_notMem hy, indicator_of_notMem (show y ∉ (fun y => recP V t y.1) ⁻¹' (B ∩ A) from hy), zero_mul]

/-- records whose centre value at the time `S` is at most `R` -/
def recA (p : Seed) (S R : ℝ) : Set (ℝ × PlaneRay) := {r | |noiseN p (min S r.1) r.2| ≤ R}

theorem measurableSet_recA (p : Seed) (S R : ℝ) : MeasurableSet (recA p S R) :=
  measurableSet_le ((measurable_noise2 p).comp
    ((measurable_const.min measurable_fst).prodMk measurable_snd)).abs measurable_const

theorem mem_recA (p : Seed) (V : Window) {S t : ℝ} (hSt : S ≤ t) (R : ℝ) {s : RayPath}
    (hs : S ≤ (rayDecode s).exitTime V) : recP V t s ∈ recA p S R ↔ |Nv p S s| ≤ R := by
  have h1 : min S (cap V t (rayDecode s)) = S := min_eq_left (le_min hSt hs)
  show |noiseN p (min S (cap V t (rayDecode s))) ((rayDecode s).absolute (cap V t (rayDecode s)))| ≤ R ↔ _
  rw [h1, noiseN_absolute p s (show S ≤ cap V t (rayDecode s) from le_min hSt hs)]

section Mom

variable (h : PlaneChar p V Q Mh) (hN : NoiseLaw p V S₀ T₀ (Q.map Prod.fst))
include h hN

omit h in
theorem ae_exit : ∀ᵐ y ∂Q, S₀ ≤ (rayDecode y.1).exitTime V ∧ (rayDecode y.1).exitTime V ≤ T₀ :=
  ae_of_ae_map measurable_fst.aemeasurable hN.exit

omit h in
theorem preimage_recA_fin {S t : ℝ} (hS : S ≤ S₀) (hSt : S ≤ t) (R : ℝ) :
    Q ((fun y => recP V t y.1) ⁻¹' recA p S R) < ⊤ := by
  have h1 := law_finite hN hS R
  have h2 : MeasurableSet {s | |Nv p S s| ≤ R} :=
    measurableSet_le (measurable_Nv p S).abs measurable_const
  rw [Measure.map_apply measurable_fst h2] at h1
  refine lt_of_le_of_lt (measure_mono_ae ?_) h1
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hN.exit] with y hy h3
  exact (mem_recA p V hSt R (hS.trans hy.1)).1 h3

/-- **The conditional means have finite second moments where the early centre value is bounded.** -/
theorem second_mean {S t : ℝ} (hS : S ≤ S₀) (hSt : S ≤ t) (R : ℝ) (φ : TestC) :
    ∫⁻ y in (fun y => recP V t y.1) ⁻¹' recA p S R,
      ENNReal.ofReal (Mh t φ (recP V t y.1) ^ 2) ∂Q < ⊤ := by
  have hA := measurableSet_recA p S R
  have hex := ae_exit hN
  -- both preimages agree
  have hAA : ((fun y : RayPath × Fld ⊤ => recP V t y.1) ⁻¹' recA p S R) =ᵐ[Q]
      ((fun y : RayPath × Fld ⊤ => recP V S y.1) ⁻¹' recA p S R) := by
    filter_upwards [hex] with y hy
    exact propext ((mem_recA p V hSt R (hS.trans hy.1)).trans
      (mem_recA p V le_rfl R (hS.trans hy.1)).symm)
  set At := (fun y : RayPath × Fld ⊤ => recP V t y.1) ⁻¹' recA p S R with hAt
  set As := (fun y : RayPath × Fld ⊤ => recP V S y.1) ⁻¹' recA p S R with hAs
  have hAtm : MeasurableSet At := measurable_rec1 V t hA
  have hAsm : MeasurableSet As := measurable_rec1 V S hA
  have hfs : Q As < ⊤ := preimage_recA_fin hN hS le_rfl R
  have hft : Q At < ⊤ := preimage_recA_fin hN hS hSt R
  by_cases h0 : Q As = 0
  · rw [Measure.restrict_eq_zero.2 ((measure_congr hAA).trans h0), lintegral_zero_measure]
    exact ENNReal.zero_lt_top
  have h0t : Q At ≠ 0 := fun hh => h0 ((measure_congr hAA).symm.trans hh)
  have := cond_isProbabilityMeasure_of_finite h0 hfs.ne
  have := cond_isProbabilityMeasure_of_finite h0t hft.ne
  have hcc : ProbabilityTheory.cond Q At = ProbabilityTheory.cond Q As := by
    unfold ProbabilityTheory.cond
    rw [measure_congr hAA, Measure.restrict_congr_set hAA]
  set μ := ProbabilityTheory.cond Q As with hμ
  have hac : μ ≪ Q := cond_absolutelyContinuous
  have hmem : ∀ᵐ y ∂μ, y ∈ As := ae_cond_mem hAsm
  obtain ⟨ψ, κ, hψ, hψr⟩ := N22_1Lev.exists_center_adm p T₀
  obtain ⟨φ₀, hφ₀, he⟩ := split_mass hψ φ
  have hcap : ∀ u, S ≤ u → ∀ᵐ y ∂μ, S ≤ cap V u (rayDecode y.1) ∧
      cap V u (rayDecode y.1) ≤ T₀ := fun u hu => hac.ae_le (by
    filter_upwards [hex] with y hy
    exact ⟨le_min hu (hS.trans hy.1), (min_le_right _ _).trans hy.2⟩)
  have hvb : ∀ χ : TestC, ∃ C, 0 ≤ C ∧ ∀ u, S ≤ u →
      ∀ᵐ y ∂μ, greenCov (outP V u y.1) χ χ ≤ C := fun χ => by
    obtain ⟨C, hC, hCb⟩ := green_bdd p χ S T₀
    refine ⟨C, hC, fun u hu => ?_⟩
    filter_upwards [hcap u hu, hac.ae_le h.adm] with y h1 h2
    exact hCb V _ h2 _ (cap_le V u _) h1.2 h1.1
  have hle : ∀ u, MeasurableSpace.comap (fun y : RayPath × Fld ⊤ => recP V u y.1) inferInstance ≤
      (inferInstance : MeasurableSpace (RayPath × Fld ⊤)) := fun u => (measurable_rec1 V u).comap_le
  -- the centre
  have hcψ := cg_of_char h S ψ hA hfs.ne h0
  have hc0 := cg_of_char h S φ₀ hA hfs.ne h0
  obtain ⟨C1, hC1, hb1⟩ := hvb ψ
  obtain ⟨C0, hC0, hb0⟩ := hvb φ₀
  have hNb : ∀ᵐ y ∂μ, |Mh S ψ (recP V S y.1)| ≤ R := by
    filter_upwards [hmem, hac.ae_le (h.off S ψ), hac.ae_le h.adm, hac.ae_le hex] with y h1 h2 h3 h4
    have h5 : cap V S (rayDecode y.1) = S := min_eq_left (hS.trans h4.1)
    have h6 := hψr V _ h3 S (hS.trans h4.1) ((hS.trans h4.1).trans h4.2)
    have h7 := h2 (by unfold outP; rw [h5]; exact h6.off)
    rw [h5, h6.mean] at h7
    rw [h7]
    exact (mem_recA p V le_rfl R (hS.trans h4.1)).1 h1
  have hflat : ∀ K, ∫⁻ y in {y : RayPath × Fld ⊤ | |y.2 ψ| ≤ K}, ENNReal.ofReal (y.2 φ₀ ^ 2) ∂μ
      < ⊤ := fun K => by
    have hK : MeasurableSet {x : Fld ⊤ | |x ψ| ≤ K} :=
      measurableSet_le (measurable_distOn_apply _).abs measurable_const
    have hf : Measurable fun x : Fld ⊤ => ENNReal.ofReal (x φ₀ ^ 2) :=
      ((measurable_distOn_apply _).pow_const 2).ennreal_ofReal
    have h1 := flat_moment hφ₀ hψ K
    rw [← h.snd, setLIntegral_map hK hf measurable_snd] at h1
    refine lt_of_le_of_lt (lintegral_mono' (Measure.restrict_mono_measure
      (show μ ≤ (Q As)⁻¹ • Q from ?_) _) le_rfl) ?_
    · exact Measure.le_iff.2 fun B _ => by
        show (Q As)⁻¹ • Q.restrict As B ≤ (Q As)⁻¹ • Q B
        exact mul_le_mul_right (Measure.restrict_apply_le _ _) _
    · rw [Measure.restrict_smul, lintegral_smul_measure]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 h0)) h1
  have h2 := cg_second (hle S) hcψ hc0 ((h.meas S φ₀).comp (comap_measurable _))
    (le_max_of_le_left hC1 : 0 ≤ max C1 C0)
    ((hb1 S le_rfl).mono fun y hy => hy.trans (le_max_left _ _))
    ((hb0 S le_rfl).mono fun y hy => hy.trans (le_max_right _ _)) hNb (measurable_ev ψ)
    ((h.meas S ψ).comp (measurable_rec1 V S)) (measurable_ev φ₀) hflat
  -- the centre has a second moment, and so has the field on every test
  have h3 : ∫⁻ y, ENNReal.ofReal (y.2 ψ ^ 2) ∂μ < ⊤ := by
    have h4 := cg_bdd (hle S) hcψ (hb1 S le_rfl)
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun y => 2 * ENNReal.ofReal (R ^ 2) +
      2 * ENNReal.ofReal ((y.2 ψ - Mh S ψ (recP V S y.1)) ^ 2)) (hNb.mono fun y hy => ?_)) ?_
    · refine (sq_split _ (Mh S ψ (recP V S y.1))).trans (add_le_add (mul_le_mul_right
        (ENNReal.ofReal_le_ofReal ?_) _) le_rfl)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofNat_lt_top (h4.trans_lt ENNReal.ofReal_lt_top)⟩
  have h5 : ∫⁻ y, ENNReal.ofReal (y.2 φ ^ 2) ∂μ < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono (g := fun y => 2 * ENNReal.ofReal (y.2 φ₀ ^ 2) +
      2 * (ENNReal.ofReal (mass φ ^ 2) * ENNReal.ofReal (y.2 ψ ^ 2))) fun y => ?_) ?_
    · have h6 : y.2 φ = y.2 φ₀ + mass φ * y.2 ψ := by
        conv_lhs => rw [he]
        rw [map_add, map_smul, smul_eq_mul]
      refine (sq_split _ (y.2 φ₀)).trans (add_le_add le_rfl (mul_le_mul_right ?_ _))
      rw [← ENNReal.ofReal_mul (sq_nonneg _), h6]
      exact le_of_eq (by congr 1; ring)
    · rw [lintegral_add_left (((measurable_ev φ₀).pow_const 2).ennreal_ofReal.const_mul 2),
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top h2,
        ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h3)⟩
  -- the conditional mean at the time `t`
  obtain ⟨C2, hC2, hb2⟩ := hvb φ
  have hct := cg_of_char h t φ hA hft.ne h0t
  have h7 := cg_bdd (hle t) hct (by rw [show ProbabilityTheory.cond Q _ = μ from hcc]; exact hb2 t hSt)
  rw [show ProbabilityTheory.cond Q _ = μ from hcc] at h7
  have h8 : ∫⁻ y, ENNReal.ofReal (Mh t φ (recP V t y.1) ^ 2) ∂μ < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono (g := fun y => 2 * ENNReal.ofReal (y.2 φ ^ 2) +
      2 * ENNReal.ofReal ((y.2 φ - Mh t φ (recP V t y.1)) ^ 2)) fun y => ?_) ?_
    · have := sq_split (Mh t φ (recP V t y.1)) (y.2 φ)
      rwa [show (Mh t φ (recP V t y.1) - y.2 φ) ^ 2 = (y.2 φ - Mh t φ (recP V t y.1)) ^ 2 by
        ring] at this
    · rw [lintegral_add_left (((measurable_ev φ).pow_const 2).ennreal_ofReal.const_mul 2),
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top h5,
        ENNReal.mul_lt_top ENNReal.ofNat_lt_top (h7.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [Measure.restrict_congr_set hAA]
  rw [hμ, ProbabilityTheory.cond, lintegral_smul_measure] at h8
  exact (ENNReal.lt_top_of_mul_ne_top_right h8.ne (ENNReal.inv_ne_zero.2 hfs.ne))

/-- **The conditional means are integrable where the early centre value is bounded.** -/
theorem integrableOn_mean {S t : ℝ} (hS : S ≤ S₀) (hSt : S ≤ t) (R : ℝ) (φ : TestC) :
    IntegrableOn (fun s => Mh t φ (recP V t s)) {s | |Nv p S s| ≤ R} (Q.map Prod.fst) := by
  have hB : MeasurableSet {s | |Nv p S s| ≤ R} :=
    measurableSet_le (measurable_Nv p S).abs measurable_const
  have hm : Measurable fun s => Mh t φ (recP V t s) := (h.meas t φ).comp (measurable_recP V t)
  unfold IntegrableOn
  rw [Measure.restrict_map measurable_fst hB, integrable_map_measure hm.aestronglyMeasurable
    measurable_fst.aemeasurable]
  have hAA : ((fun y : RayPath × Fld ⊤ => recP V t y.1) ⁻¹' recA p S R) =ᵐ[Q]
      (Prod.fst ⁻¹' {s | |Nv p S s| ≤ R}) := by
    filter_upwards [ae_exit hN] with y hy
    exact propext (mem_recA p V hSt R (hS.trans hy.1))
  rw [← Measure.restrict_congr_set hAA]
  have : IsFiniteMeasure (Q.restrict ((fun y => recP V t y.1) ⁻¹' recA p S R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact preimage_recA_fin hN hS hSt R⟩
  have hm2 : Measurable fun y : RayPath × Fld ⊤ => Mh t φ (recP V t y.1) := hm.comp measurable_fst
  have h1 : MemLp (fun y : RayPath × Fld ⊤ => Mh t φ (recP V t y.1)) 2
      (Q.restrict ((fun y => recP V t y.1) ⁻¹' recA p S R)) := by
    refine (memLp_two_iff_integrable_sq hm2.aestronglyMeasurable).2
      ⟨(hm2.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => sq_nonneg _)]
    exact second_mean h hN hS hSt R φ
  exact h1.integrable one_le_two

end Mom

end IGBlueprint.Lib.N22_1Uni
