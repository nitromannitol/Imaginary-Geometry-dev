import IGBlueprint.Lib.N22_1UniStep
import IGBlueprint.Lib.N21_2FinMod

/-!
# Node 22.1: the lifted exit law is determined by the law of the ray

* `mean_eq`: two couplings with the same law of the ray have the same conditional means at the exit
  time, on tests off the origin; such tests may meet the trace.
* `lift_unique`: two couplings of the flat field with the same law of the ray are equal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Uni

open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin
  IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N22_1Noise

variable {V : Window} {p : Seed} {Q Q' : Measure (RayPath × Fld ⊤)}
  {Mh Mh' : ℝ → TestC → ℝ × PlaneRay → ℝ} {S₀ T₀ : ℝ}

section Two

variable (h : PlaneChar p V Q Mh) (h' : PlaneChar p V Q' Mh')
  (hN : NoiseLaw p V S₀ T₀ (Q.map Prod.fst)) (hfst : Q.map Prod.fst = Q'.map Prod.fst)
include h h' hN hfst

/-- **The difference is orthogonal to the exponentials of the increments of the centre value.** -/
theorem mean_chain {ρ : ℝ} {φ : TestC} (hφ : OffZero ρ φ) {b : ℝ → ℂ} (hb : Continuous b)
    (hbc : HasCompactSupport b) {t : ℕ → ℝ} (ξ : ℕ → ℝ) (ht : Monotone t) (h0 : t 0 ≤ S₀)
    (h0ρ : 4 * Real.exp (t 0) ≤ ρ) (n : ℕ) :
    ∫ s, (Df V Mh Mh' (t n) φ s : ℂ) * wtest p b t ξ n (recP V (t n) s) ∂(Q.map Prod.fst) = 0 := by
  induction n with
  | zero =>
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [mean_early h h' hN hfst h0 h0ρ hφ] with s hs
    rw [hs, Complex.ofReal_zero, zero_mul]
  | succ n ih =>
    obtain ⟨R, hR⟩ := hbc.isCompact.isBounded.subset_closedBall (0 : ℝ)
    have hstep := mean_step h h' hN hfst h0 (ht n.zero_le) (ht n.le_succ) φ (ξ n)
      (measurable_wtest p hb t ξ n) (wtest_bdd p hb hbc ht ξ n) (R := R) (by
        filter_upwards [hN.exit] with s hs h1
        rw [show wtest p b t ξ n (recP V (t n) s) = _ from wtest_capRec p V b ht ξ n s,
          show min (t 0) (Tx V s) = t 0 from min_eq_left (h0.trans hs.1),
          image_eq_zero_of_notMem_tsupport (f := b) fun h2 => ?_, zero_mul]
        have h3 := hR h2
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h3
        exact absurd h3 (not_le.2 h1))
    rw [ih] at hstep
    rw [← hstep]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    beta_reduce
    rw [show wtest p b t ξ (n + 1) (recP V (t (n + 1)) s) = _ from wtest_capRec p V b ht ξ (n + 1) s,
      show wtest p b t ξ n (recP V (t n) s) = _ from wtest_capRec p V b ht ξ n s,
      Finset.prod_range_succ, mul_assoc (b _)]

/-- **The conditional means at the exit time agree on tests off the origin.** -/
theorem mean_eq (hp : p.good) (hV0 : (0 : ℂ) ∈ points V) (hVc : IsCompact (closure (points V)))
    {ρ : ℝ} (hρ : 0 < ρ) {φ : TestC} (hφ : OffZero ρ φ) :
    ∀ᵐ s ∂(Q.map Prod.fst), Df V Mh Mh' T₀ φ s = 0 := by
  set S₁ := min (min S₀ T₀) (Real.log (ρ / 4)) with hS₁
  have h1 : S₁ ≤ S₀ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : S₁ ≤ T₀ := (min_le_left _ _).trans (min_le_right _ _)
  refine noise_total hp hV0 hVc (fun e e' h h' hP hP' hN =>
      N22_1Ray.ray_eq_of_noise hp hV0 hVc h h' hP hP' hN) hN
    (measurable_Df h h' hN hfst T₀ φ).aemeasurable h1
    (fun S hS R => integrableOn_Df h h' hN hfst (hS.trans h1) (hS.trans h2) R φ) ?_
  intro S hS b hb hbc n t ξ ht ht0
  let t' : ℕ → ℝ := fun i => min (t i) T₀
  have ht' : Monotone t' := fun i j hij => min_le_min_right _ (ht hij)
  have h0' : t' 0 = S := by
    show min (t 0) T₀ = S
    rw [ht0, min_eq_left (hS.trans h2)]
  have hSρ : 4 * Real.exp S ≤ ρ := by
    have := (Real.le_log_iff_exp_le (by positivity : 0 < ρ / 4)).1 (hS.trans (min_le_right _ _))
    linarith
  have hSS : S ≤ S₀ := hS.trans h1
  have h3 := mean_chain h h' hN hfst hφ hb hbc ξ ht' (h0'.trans_le hSS) (by rwa [h0']) n
  obtain ⟨R, hR⟩ := hbc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have h4 := mean_step h h' hN hfst hSS (h0'.symm.trans_le (ht' n.zero_le))
    (min_le_right _ _ : t' n ≤ T₀) φ 0
    (measurable_wtest p hb t' ξ n) (wtest_bdd p hb hbc ht' ξ n) (R := R) (by
      filter_upwards [hN.exit] with s hs h1
      rw [show wtest p b t' ξ n (recP V (t' n) s) = _ from wtest_capRec p V b ht' ξ n s, h0',
        show min S (Tx V s) = S from min_eq_left (hSS.trans hs.1),
        image_eq_zero_of_notMem_tsupport (f := b) fun h2 => ?_, zero_mul]
      have h3 := hR h2
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h3
      exact absurd h3 (not_le.2 h1))
  rw [h3] at h4
  rw [← h4]
  refine integral_congr_ae ?_
  filter_upwards [hN.exit] with s hs
  have hcap : ∀ i, cap V (t' i) (rayDecode s) = cap V (t i) (rayDecode s) := fun i => by
    show min (min (t i) T₀) _ = min (t i) _
    rw [min_assoc, min_eq_right hs.2]
  have hce : ∀ i, capExp p V (ξ i) (t' i) (t' (i + 1)) (rayDecode s) =
      capExp p V (ξ i) (t i) (t (i + 1)) (rayDecode s) := fun i => by
    unfold capExp capN
    rw [hcap, hcap]
  have hc0 : capExp p V 0 (t' n) T₀ (rayDecode s) = 1 := by
    unfold capExp
    simp
  rw [hc0, mul_one, show wtest p b t' ξ n (recP V (t' n) s) = _ from wtest_capRec p V b ht' ξ n s,
    h0', show min S (Tx V s) = S from min_eq_left (hSS.trans hs.1), mul_assoc]
  simp only [hce]
  rfl

/-- **Characters against a weight of the record at the exit time agree.** -/
theorem char_eq (hp : p.good) (hV0 : (0 : ℂ) ∈ points V) (hVc : IsCompact (closure (points V)))
    {w : ℝ × PlaneRay → ℂ} (hw : Measurable w) (hb : ∃ C, ∀ y, ‖w y‖ ≤ C)
    (hi : Integrable (fun s => w (recP V T₀ s)) (Q.map Prod.fst)) (φ : TestC) :
    ∫ y, w (recP V T₀ y.1) * cis (y.2 φ) ∂Q = ∫ y, w (recP V T₀ y.1) * cis (y.2 φ) ∂Q' := by
  have hN' : NoiseLaw p V S₀ T₀ (Q'.map Prod.fst) := by rw [← hfst]; exact hN
  have hi' : Integrable (fun s => w (recP V T₀ s)) (Q'.map Prod.fst) := by rw [← hfst]; exact hi
  have hwr : Measurable fun s => w (recP V T₀ s) := hw.comp (measurable_recP V T₀)
  -- tests off the origin
  have hoff : ∀ χ : TestC, (∃ δ, 0 < δ ∧ OffZero δ χ) →
      ∫ y, w (recP V T₀ y.1) * cis (y.2 χ) ∂Q = ∫ y, w (recP V T₀ y.1) * cis (y.2 χ) ∂Q' := by
    rintro χ ⟨δ, hδ, hχ⟩
    rw [char_ray h hN T₀ χ hw hb hi, char_ray h' hN' T₀ χ hw hb hi', ← hfst]
    refine integral_congr_ae ?_
    filter_upwards [mean_eq h h' hN hfst hp hV0 hVc hδ hχ] with s hs
    rw [show Mh T₀ χ (recP V T₀ s) = Mh' T₀ χ (recP V T₀ s) from (sub_eq_zero.1 hs).symm]
  obtain ⟨χ, hχ, hlim⟩ := exists_off_seq φ
  -- the limit
  have key : ∀ {Q : Measure (RayPath × Fld ⊤)}, Q.map Prod.snd = flat →
      Integrable (fun s => w (recP V T₀ s)) (Q.map Prod.fst) →
      Tendsto (fun n => ∫ y, w (recP V T₀ y.1) * cis (y.2 (χ n)) ∂Q) atTop
        (𝓝 (∫ y, w (recP V T₀ y.1) * cis (y.2 φ) ∂Q)) := by
    intro Q hQ hi
    have hi2 : Integrable (fun y : RayPath × Fld ⊤ => w (recP V T₀ y.1)) Q :=
      (integrable_map_measure hwr.aestronglyMeasurable measurable_fst.aemeasurable).1 hi
    refine tendsto_integral_of_dominated_convergence (fun y => ‖w (recP V T₀ y.1)‖) (fun n => ?_)
      hi2.norm (fun n => Eventually.of_forall fun y => ?_) ?_
    · exact ((hwr.comp measurable_fst).mul
        (continuous_cis'.measurable.comp (measurable_ev (χ n)))).aestronglyMeasurable
    · rw [norm_mul, norm_cis1, mul_one]
    · filter_upwards [ae_of_ae_map measurable_snd.aemeasurable (hQ ▸ hlim)] with y hy
      exact ((continuous_cis'.tendsto _).comp hy).const_mul _
  have h1 := key h.snd hi
  have h2 := key h'.snd hi'
  simp only [fun n => hoff (χ n) (hχ n)] at h1
  exact tendsto_nhds_unique h1 h2

end Two

/-- the ray is read off the record at the exit time -/
theorem ray_of_rec {s : RayPath} (hA : Adm p V (rayDecode s)) (hT : (rayDecode s).exitTime V ≤ T₀) :
    rayCode (recP V T₀ s).2 = s := by
  have h1 : (recP V T₀ s).2 = rayDecode s := by
    show (rayDecode s).absolute (min T₀ ((rayDecode s).exitTime V)) = _
    rw [min_eq_right hT, hA.fixed]
  rw [h1]
  exact rayDecode_injective (rayDecode_rayCode (rayDecode_good s))

/-- **Two couplings of the flat field with the same law of the ray are equal.** -/
theorem lift_unique (hp : p.good) (hV0 : (0 : ℂ) ∈ points V) (hVc : IsCompact (closure (points V)))
    {Q Q' : Measure (RayPath × Fld ⊤)} {Mh Mh' : ℝ → TestC → ℝ × PlaneRay → ℝ}
    (h : PlaneChar p V Q Mh) (h' : PlaneChar p V Q' Mh') {S₀ T₀ : ℝ}
    (hN : NoiseLaw p V S₀ T₀ (Q.map Prod.fst)) (hfst : Q.map Prod.fst = Q'.map Prod.fst) :
    Q = Q' := by
  obtain ⟨w₀, hw₀, hw1, hfin⟩ := h.fin T₀
  have hwt : ∀ y, w₀ y ≠ ⊤ := fun y => ((hw1 y).2.trans_lt ENNReal.one_lt_top).ne
  let W : RayPath × Fld ⊤ → ℝ≥0∞ := fun y => w₀ (recP V T₀ y.1)
  have hWm : Measurable W := hw₀.comp (measurable_rec1 V T₀)
  have hWr : Measurable fun s => w₀ (recP V T₀ s) := hw₀.comp (measurable_recP V T₀)
  have hfin1 : ∫⁻ s, w₀ (recP V T₀ s) ∂(Q.map Prod.fst) < ⊤ := by
    rwa [lintegral_map hWr measurable_fst]
  have hfin' : ∫⁻ y, W y ∂Q' < ⊤ := by
    rw [hfst, lintegral_map hWr measurable_fst] at hfin1
    exact hfin1
  have hμ : IsFiniteMeasure (Q.withDensity W) := isFiniteMeasure_withDensity hfin.ne
  have hμ' : IsFiniteMeasure (Q'.withDensity W) := isFiniteMeasure_withDensity hfin'.ne
  have hex := ae_exit hN
  have hex' : ∀ᵐ y ∂Q', S₀ ≤ (rayDecode y.1).exitTime V ∧ (rayDecode y.1).exitTime V ≤ T₀ :=
    ae_exit (by rw [← hfst]; exact hN)
  have key : Q.withDensity W = Q'.withDensity W := by
    refine N21_2Fin.joint_law_fld fun A hA φ => ?_
    let w : ℝ × PlaneRay → ℂ := fun r =>
      A.indicator (fun _ => (1 : ℂ)) (rayCode r.2) * ((w₀ r).toReal : ℂ)
    have hw : Measurable w := ((measurable_const.indicator hA).comp
      (measurable_rayCode.comp measurable_snd)).mul
        (Complex.measurable_ofReal.comp hw₀.ennreal_toReal)
    have hwn : ∀ r, ‖w r‖ ≤ (w₀ r).toReal := fun r => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      refine mul_le_of_le_one_left ENNReal.toReal_nonneg ((norm_indicator_le_norm_self _ _).trans ?_)
      rw [norm_one]
    have hwb : ∀ r, ‖w r‖ ≤ 1 := fun r => (hwn r).trans
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact (hw1 r).2))
    have hi : Integrable (fun s => w (recP V T₀ s)) (Q.map Prod.fst) :=
      (integrable_toReal_of_lintegral_ne_top hWr.aemeasurable hfin1.ne).mono'
        (hw.comp (measurable_recP V T₀)).aestronglyMeasurable (Eventually.of_forall fun s => hwn _)
    have hread : ∀ {R : Measure (RayPath × Fld ⊤)}, (∀ᵐ y ∂R, Adm p V (rayDecode y.1)) →
        (∀ᵐ y ∂R, S₀ ≤ (rayDecode y.1).exitTime V ∧ (rayDecode y.1).exitTime V ≤ T₀) →
        ∫ x in Prod.fst ⁻¹' A, cis (x.2 φ) ∂(R.withDensity W) =
          ∫ y, w (recP V T₀ y.1) * cis (y.2 φ) ∂R := by
      intro R h1 h2
      have hAm : MeasurableSet (Prod.fst ⁻¹' A : Set (RayPath × Fld ⊤)) := measurable_fst hA
      rw [← integral_indicator hAm, integral_withDensity_eq_integral_toReal_smul hWm
        (Eventually.of_forall fun y => (hwt _).lt_top)]
      refine integral_congr_ae ?_
      filter_upwards [h1, h2] with y h3 h4
      show (w₀ (recP V T₀ y.1)).toReal • _ =
        A.indicator (fun _ => (1 : ℂ)) (rayCode (recP V T₀ y.1).2) * _ * _
      rw [ray_of_rec h3 h4.2]
      by_cases hy : y.1 ∈ A
      · rw [indicator_of_mem (show y ∈ Prod.fst ⁻¹' A from hy), indicator_of_mem hy, one_mul,
          Complex.real_smul]
      · rw [indicator_of_notMem (show y ∉ Prod.fst ⁻¹' A from hy), indicator_of_notMem hy, smul_zero,
          zero_mul, zero_mul]
    rw [hread h.adm hex, hread h'.adm hex']
    exact char_eq h h' hN hfst hp hV0 hVc hw ⟨1, hwb⟩ hi φ
  have h0 : ∀ y, W y ≠ 0 := fun y => (hw1 _).1.ne'
  rw [← withDensity_inv_same (μ := Q) hWm (Eventually.of_forall h0)
      (Eventually.of_forall fun y => hwt _), key,
    withDensity_inv_same (μ := Q') hWm (Eventually.of_forall h0)
      (Eventually.of_forall fun y => hwt _)]

end IGBlueprint.Lib.N22_1Uni
