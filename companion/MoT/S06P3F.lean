import MoT.S06P3E
import MoT.S06P3D

/-!
# 6.P3, part F: the inverse first moment of the mass of one disk for the mixed field

`one_disk`: `E A(B_δ(c))⁻¹ ≤ C δ^{-8}`; the true exponent is `2 + 3k/2 < 8`. By Cauchy-Schwarz in the disk (`inv_mass`) only the exponential moment
of the harmonic remainder at each point is needed, not that of its supremum.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P3

open Anc6 Anc S03S2 S03S2A

/-- The zero boundary field of the unit disk on the space of fields. -/
theorem exists_canon : ∃ μ : Measure (Fld uW), IsProbabilityMeasure μ ∧ LQGMetric.IsZeroBoundaryGFF uW id μ :=
  ⟨_, gff_iff_zb.1 (Lib.N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) (zero_loc uW))⟩

theorem harm_cont {W : Window} {g : ℂ → ℝ} (hg : InnerProductSpace.HarmonicOnNhd g (points W)) : ContinuousOn g (points W) :=
  fun z hz => (hg z hz).1.continuousAt.continuousWithinAt

/-- The mixed field lies in the class. -/
theorem loc_mix : LocGFF rightStrip mixField := by
  obtain ⟨μ, hP, hZ⟩ := exists_canon
  have hl := law_mixed hZ
  refine locGFF_of fun z hz => ?_
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (rightStrip.isOpen.mem_nhds hz)
  have hb : ballW z r ≤ rightStrip := Metric.ball_subset_closedBall.trans h
  refine ⟨r, hr, h, ?_⟩
  obtain ⟨Z', S, H⟩ := exists_cut hZ hb
  have m1 := Lib.N2_3R.measurable_restrictField hb
  have m2 : Measurable fun ω : Fld uW => mixed (id ω) := measurable_mixed
  rw [← hl, Measure.map_map m1 m2]
  refine dom_sum H.zb (m1.comp m2).aemeasurable ?_
  filter_upwards [H.sum, H.harm] with ω h1 ⟨g, hg, h2⟩
  exact ⟨g, harm_cont hg, by rw [← h2]; exact h1⟩

/-- The mass of the disk, for the sum of the Dirichlet field and the remainder: integration over the remainder. -/
theorem inner_bound {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {W : Window} {B : Set ℂ} (hB : MeasurableSet B) (hBW : B ⊆ points W) {T : Fld W} (hT : Sk03.AreaGood γ T)
    (h0 : qArea γ T B ≠ 0) (h1 : qArea γ T B ≠ ⊤) {ν : Measure (Fld W)} [SFinite ν] {G₀ : Fld W × ℂ → ℝ} (mG : Measurable G₀)
    (hG : ∀ᵐ s ∂ν, ∃ g : ℂ → ℝ, ContinuousOn g (points W) ∧ s = regular W g ∧ ∀ z ∈ points W, G₀ (s, z) = g z) {M : ℝ≥0∞}
    (hM : ∀ z ∈ B, ∫⁻ s, ENNReal.ofReal (Real.exp (-(γ * G₀ (s, z)))) ∂ν ≤ M) :
    ∫⁻ s, (qArea γ (T + s) B)⁻¹ ∂ν ≤ M * (qArea γ T B)⁻¹ := by
  set m := (qArea γ T).restrict B
  have hm : m univ = qArea γ T B := by simp [m]
  have fm : IsFiniteMeasure m := ⟨by rw [hm]; exact lt_top_iff_ne_top.2 h1⟩
  have mE : Measurable fun p : Fld W × ℂ => ENNReal.ofReal (Real.exp (-(γ * G₀ p))) := (mG.const_mul γ).neg.exp.ennreal_ofReal
  calc ∫⁻ s, (qArea γ (T + s) B)⁻¹ ∂ν
      ≤ ∫⁻ s, (qArea γ T B)⁻¹ * ((qArea γ T B)⁻¹ * ∫⁻ z, ENNReal.ofReal (Real.exp (-(γ * G₀ (s, z)))) ∂m) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hG] with s ⟨g, hg, hs, hgz⟩
        have e1 : qArea γ (T + s) B = ∫⁻ z, ENNReal.ofReal (Real.exp (γ * G₀ (s, z))) ∂m := by
          rw [hs, (S03A2M.area_add hγ hT hg).2, withDensity_apply _ hB]
          exact setLIntegral_congr_fun hB fun z hz => by simp only [← hs, hgz z (hBW hz)]
        rw [e1, ← hm]
        exact inv_mass (by rwa [hm]) (by rwa [hm]) ((mG.comp measurable_prodMk_left).const_mul γ).aemeasurable
    _ = (qArea γ T B)⁻¹ * ((qArea γ T B)⁻¹ * ∫⁻ z, ∫⁻ s, ENNReal.ofReal (Real.exp (-(γ * G₀ (s, z)))) ∂ν ∂m) := by
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 h0), lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 h0),
          lintegral_lintegral_swap mE.aemeasurable]
    _ ≤ (qArea γ T B)⁻¹ * ((qArea γ T B)⁻¹ * (M * qArea γ T B)) := by
        gcongr
        calc ∫⁻ z, ∫⁻ s, ENNReal.ofReal (Real.exp (-(γ * G₀ (s, z)))) ∂ν ∂m ≤ ∫⁻ _, M ∂m := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem hB] with z hz using hM z hz
          _ = M * qArea γ T B := by rw [lintegral_const, hm]
    _ = M * (qArea γ T B)⁻¹ := by
        rw [mul_comm M, ← mul_assoc (qArea γ T B)⁻¹ (qArea γ T B), ENNReal.inv_mul_cancel h0 h1, one_mul, mul_comm]

/-- `γ Q = 2 + γ²/2`. -/
theorem gammaQ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : γ * Q γ = 2 + γ ^ 2 / 2 := by
  have : γ ≠ 0 := hγ.1.ne'
  show γ * (2 / γ + γ / 2) = _
  field_simp

/-- The two factors: `δ^{-γ²}` and `δ^{-γQ}`, together `δ^{-2-3γ²/2}`. -/
theorem size_le {γ δ : ℝ} (hγ : γ ∈ Ioo 0 2) (hp : 0 < δ) (h1 : δ ≤ 1) :
    Real.exp ((-γ) ^ 2 * (14 - 2 * Real.log δ) / 2) * Real.exp (-(γ * (Q γ * Real.log (2 * δ)))) ≤ Real.exp (7 * γ ^ 2) * (δ ^ 8)⁻¹ := by
  have e8 : (δ ^ 8)⁻¹ = Real.exp (-(8 * Real.log δ)) := by
    rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log hp]; norm_cast
  rw [e8, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hl0 : Real.log δ ≤ 0 := Real.log_nonpos hp.le h1
  have hg2 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  rw [← mul_assoc, gammaQ hγ, Real.log_mul two_ne_zero hp.ne']
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith [mul_nonneg (sq_nonneg γ) hl2.le, mul_nonneg (by linarith : 0 ≤ 4 - γ ^ 2) (by linarith : 0 ≤ -Real.log δ)]

/-- **The inverse first moment of the mass of one disk.** -/
theorem one_disk {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (c : ℂ) (δ : ℝ), Mid c δ →
    ∫⁻ G, (qArea γ G (Metric.ball c δ))⁻¹ ∂mixField ≤ C * ENNReal.ofReal ((δ ^ 8)⁻¹) := by
  obtain ⟨C, hC, hD⟩ := inv_disk hγ
  refine ⟨ENNReal.ofReal (Real.exp (7 * γ ^ 2)) * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, fun c δ h => ?_⟩
  have hp := h.pos
  set W := ballW c (2 * δ)
  set B := Metric.ball c δ
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBW : B ⊆ points W := Metric.ball_subset_ball (by linarith)
  have hle : W ≤ rightStrip := Metric.ball_subset_closedBall.trans h.sub
  have mA : ∀ U : Window, Measurable fun T : Fld U => (qArea γ T B)⁻¹ := fun U =>
    ((Measure.measurable_coe hB).comp ((S03A2M.choice_borel γ).1 U).1).inv
  obtain ⟨μ, hP, hZ⟩ := exists_canon
  have hl := law_mixed hZ
  have mm : Measurable fun ω : Fld uW => mixed (id ω) := measurable_mixed
  obtain ⟨Z', S, H⟩ := exists_cut hZ hle
  -- a jointly measurable version of the remainder
  have : StandardBorelSpace (Fld uW) := LQGMetric.standardBorelSpace_distOn _
  have : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn _
  have hrep : ∀ {T : Fld W} {g : ℂ → ℝ}, InnerProductSpace.HarmonicOnNhd g (points W) → T = regular W g →
      InteractingSLE.GFF.IsHarmRep W (InteractingSLE.GFF.restrictDist W T) g := fun {T g} hg hT => by
    refine ⟨hg, fun φ => ?_⟩
    rw [← Lib.N25_2.restrictField_eq le_rfl, hT, rest_reg le_rfl (loc_cont (harm_cont hg)), reg_apply (loc_cont (harm_cont hg))]
  have hae : ∀ᵐ s ∂(μ.map S), ∃ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (points W) ∧ s = regular W g := S03F2.ae_law H.mS H.harm
  obtain ⟨S₀, G₀, mS₀, hS₀, mG, -, hG⟩ := InteractingSLE.GFF.exists_measurable_harmonic_version (le_refl W) (P := μ.map S) (Y := id) measurable_id
    (hae.mono fun s ⟨g, hg, hs⟩ => ⟨g, hrep hg hs⟩)
  have hS₁ : ∀ᵐ s ∂(μ.map S), s ∈ S₀ := ae_iff.2 hS₀
  have hver : ∀ᵐ s ∂(μ.map S), ∃ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (points W) ∧ s = regular W g ∧ ∀ z ∈ points W, G₀ (s, z) = g z := by
    filter_upwards [hae, hS₁] with s ⟨g, hg, hs⟩ h1
    exact ⟨g, hg, hs, hG s h1 g (hrep hg hs)⟩
  set M := ENNReal.ofReal (Real.exp ((-γ) ^ 2 * (14 - 2 * Real.log δ) / 2))
  have hM : ∀ z ∈ B, ∫⁻ s, ENNReal.ofReal (Real.exp (-(γ * G₀ (s, z)))) ∂(μ.map S) ≤ M := fun z hz => by
    have mE : Measurable fun s : Fld W => ENNReal.ofReal (Real.exp (-(γ * G₀ (s, z)))) :=
      ((mG.comp measurable_prodMk_right).const_mul γ).neg.exp.ennreal_ofReal
    rw [lintegral_map mE H.mS]
    have := harm_exp (gauss_mixed hZ) h hle H (f := fun ω => G₀ (S ω, z)) (y := z) (mem_ball_iff_norm.1 hz).le
      ((ae_of_ae_map H.mS.aemeasurable hver).mono fun ω ⟨g, hg, hs, hz'⟩ => ⟨g, hg, hs, hz' z (hBW hz)⟩) (-γ)
    simpa only [neg_mul] using this
  -- the area of the field on the disk
  have hgood : ∀ᵐ ω ∂μ, S03A2.AreaWeyl γ (mixed (id ω)) := by
    have := S03A2.area_class hγ _ _ loc_mix
    rw [← hl] at this
    exact ae_of_ae_map mm.aemeasurable this
  have hprod : μ.map (fun ω => (Z' ω, S ω)) = (μ.map Z').prod (μ.map S) :=
    (indepFun_iff_map_prod_eq_prod_map_map H.zb.measurable.aemeasurable H.mS.aemeasurable).1 H.ind
  have mF : Measurable fun p : Fld W × Fld W => (qArea γ (p.1 + p.2) B)⁻¹ := (mA W).comp (meas_add measurable_fst measurable_snd)
  have hfin : ∫⁻ T, (qArea γ T B)⁻¹ ∂(μ.map Z') ≤ ENNReal.ofReal (Real.exp (-(γ * (Q γ * Real.log (2 * δ))))) * C := by
    rw [lintegral_map (mA W) H.zb.measurable]
    exact hD c δ hp _ _ μ hP Z' H.zb
  have hne : ∀ᵐ T ∂(μ.map Z'), qArea γ T B ≠ 0 := by
    have := ae_lt_top (mA W) (hfin.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hC))).ne
    filter_upwards [this] with T hT using ENNReal.inv_ne_top.1 hT.ne
  have hgT : ∀ᵐ T ∂(μ.map Z'), Sk03.AreaGood γ T := S03F2.ae_law H.zb.measurable (zb_good hγ H.zb)
  calc ∫⁻ G, (qArea γ G B)⁻¹ ∂mixField = ∫⁻ ω, (qArea γ (mixed (id ω)) B)⁻¹ ∂μ := by rw [← hl, lintegral_map (mA _) mm]
    _ = ∫⁻ ω, (qArea γ (Z' ω + S ω) B)⁻¹ ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hgood, H.sum] with ω h1 h2
        rw [← h2, (S03A2.area_local hle h1.self).2, Measure.restrict_apply hB, inter_eq_left.2 hBW]
    _ = ∫⁻ p, (qArea γ (p.1 + p.2) B)⁻¹ ∂((μ.map Z').prod (μ.map S)) := by
        rw [← hprod, lintegral_map mF (H.zb.measurable.prodMk H.mS)]
    _ = ∫⁻ T, ∫⁻ s, (qArea γ (T + s) B)⁻¹ ∂(μ.map S) ∂(μ.map Z') := lintegral_prod _ mF.aemeasurable
    _ ≤ ∫⁻ T, M * (qArea γ T B)⁻¹ ∂(μ.map Z') := by
        refine lintegral_mono_ae ?_
        filter_upwards [hne, hgT] with T h0 hT
        have h1 : qArea γ T B ≠ ⊤ := ne_top_of_le_ne_top (hT.lim.2.1 (Metric.closedBall c δ) (isCompact_closedBall _ _)
          (Metric.closedBall_subset_ball (by linarith))).ne (measure_mono Metric.ball_subset_closedBall)
        exact inner_bound hγ hB hBW hT h0 h1 mG (hver.mono fun s ⟨g, hg, hs, hz⟩ => ⟨g, harm_cont hg, hs, hz⟩) hM
    _ = M * ∫⁻ T, (qArea γ T B)⁻¹ ∂(μ.map Z') := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ M * (ENNReal.ofReal (Real.exp (-(γ * (Q γ * Real.log (2 * δ))))) * C) := by gcongr
    _ ≤ ENNReal.ofReal (Real.exp (7 * γ ^ 2)) * C * ENNReal.ofReal ((δ ^ 8)⁻¹) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_right_comm (ENNReal.ofReal (Real.exp (7 * γ ^ 2))),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (size_le hγ hp (by linarith [h.small]))) C

end MoT.S06P3
