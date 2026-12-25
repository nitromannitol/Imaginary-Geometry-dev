import QuantumZipper.Proofs.Section5.TVLocal
import Mathlib.Probability.Distributions.Uniform

/-! # S11U, part A: the uniform law under a shift -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology QuantumZipper.TV
open scoped ENNReal

namespace MoT.S11U

/-- An interval of length `N` without its translate by `c` has measure at most `|c|`. -/
lemma volume_Icc_diff_shift (a b c : ℝ) :
    volume (Icc a b \ Icc (a + c) (b + c)) ≤ ENNReal.ofReal |c| := by
  rcases le_total 0 c with hc | hc
  · refine (measure_mono (t := Ico a (a + c)) ?_).trans (by simp [abs_of_nonneg hc])
    rintro x ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, lt_of_not_ge fun h => h3 ⟨h, by linarith⟩⟩
  · refine (measure_mono (t := Ioc (b + c) b) ?_).trans (by simp [abs_of_nonpos hc])
    rintro x ⟨⟨h1, h2⟩, h3⟩
    refine ⟨lt_of_not_ge fun h => h3 ⟨by linarith, h⟩, h2⟩

lemma uniform_apply {N : ℝ} (t : Set ℝ) :
    (volume[|Icc N (2 * N)]) t = (ENNReal.ofReal N)⁻¹ * volume (Icc N (2 * N) ∩ t) := by
  rw [cond_apply measurableSet_Icc, Real.volume_Icc]
  congr 3; ring

lemma isProb_uniform {N : ℝ} (hN : 0 < N) : IsProbabilityMeasure (volume[|Icc N (2 * N)]) := by
  refine cond_isProbabilityMeasure_of_finite ?_ ?_ <;> rw [Real.volume_Icc]
  · simpa using by linarith
  · exact ENNReal.ofReal_ne_top

lemma uniform_shift_apply {N : ℝ} (c : ℝ) (t : Set ℝ) :
    (volume[|Icc N (2 * N)]) ((fun x => x + c) ⁻¹' t) =
      (ENNReal.ofReal N)⁻¹ * volume (Icc (N + c) (2 * N + c) ∩ t) := by
  rw [uniform_apply, ← measure_preimage_add_right volume c (Icc (N + c) (2 * N + c) ∩ t)]
  congr 2
  ext x; simp

lemma interval_compare {N : ℝ} (hN : 0 < N) {I J : Set ℝ} {c : ℝ} (t : Set ℝ)
    (h : volume (I \ J) ≤ ENNReal.ofReal |c|) :
    (ENNReal.ofReal N)⁻¹ * volume (I ∩ t) ≤
      (ENNReal.ofReal N)⁻¹ * volume (J ∩ t) + ENNReal.ofReal (|c| / N) := by
  rw [ENNReal.ofReal_div_of_pos hN, div_eq_mul_inv, mul_comm (ENNReal.ofReal |c|), ← mul_add]
  gcongr
  calc volume (I ∩ t) ≤ volume ((J ∩ t) ∪ (I \ J)) := measure_mono fun x hx => by
        by_cases hJ : x ∈ J
        · exact Or.inl ⟨hJ, hx.2⟩
        · exact Or.inr ⟨hx.1, hJ⟩
    _ ≤ _ := (measure_union_le _ _).trans (by gcongr)

/-- One fibre: the uniform law and its translate by `c`, both directions. -/
lemma uniform_fibre {N : ℝ} (hN : 0 < N) (c : ℝ) (t : Set ℝ) :
    (volume[|Icc N (2 * N)]) t ≤ (volume[|Icc N (2 * N)]) ((fun x => x + c) ⁻¹' t) +
        min 1 (ENNReal.ofReal (|c| / N)) ∧
      (volume[|Icc N (2 * N)]) ((fun x => x + c) ⁻¹' t) ≤ (volume[|Icc N (2 * N)]) t +
        min 1 (ENNReal.ofReal (|c| / N)) := by
  have := isProb_uniform hN
  constructor <;> rw [← min_add_add_left] <;> refine le_min (prob_le_one.trans le_add_self) ?_ <;>
    rw [uniform_shift_apply, uniform_apply]
  · exact interval_compare hN t (volume_Icc_diff_shift _ _ _)
  · refine interval_compare hN t ?_
    simpa using volume_Icc_diff_shift (N + c) (2 * N + c) (-c)

lemma measurable_bound {E : Type*} [MeasurableSpace E] {δ : E → ℝ} (hδ : Measurable δ) (N : ℝ) :
    Measurable fun e => min 1 (ENNReal.ofReal (|δ e| / N)) :=
  measurable_const.min ((continuous_abs.measurable.comp hδ).div_const N).ennreal_ofReal

/-- 9a for every s-finite `Λ`. -/
theorem uniform_shift_prod' {E : Type*} [MeasurableSpace E] {Λ : Measure E} [SFinite Λ]
    {δ : E → ℝ} (hδ : Measurable δ) {N : ℝ} (hN : 0 < N) :
    tvDist (Λ.prod (volume[|Icc N (2 * N)]))
        ((Λ.prod (volume[|Icc N (2 * N)])).map fun p => (p.1, p.2 + δ p.1)) ≤
      ∫⁻ e, min 1 (ENNReal.ofReal (|δ e| / N)) ∂Λ := by
  have := isProb_uniform hN
  have hm : Measurable fun p : E × ℝ => (p.1, p.2 + δ p.1) :=
    measurable_fst.prodMk (measurable_snd.add (hδ.comp measurable_fst))
  refine iSup_le fun s => iSup_le fun hs => ?_
  rw [Measure.map_apply hm hs, Measure.prod_apply hs, Measure.prod_apply (hm hs)]
  refine sup_le ?_ ?_ <;> rw [tsub_le_iff_left, ← lintegral_add_right _ (measurable_bound hδ N)] <;>
    refine lintegral_mono fun e => ?_
  · exact (uniform_fibre hN (δ e) (Prod.mk e ⁻¹' s)).1
  · exact (uniform_fibre hN (δ e) (Prod.mk e ⁻¹' s)).2

theorem uniform_shift' {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → E} {C U : Ω → ℝ} {N : ℝ} (hN : 0 < N)
    (hZ : AEMeasurable Z P) (hC : AEMeasurable C P)
    (hU : pdf.IsUniform U (Icc N (2 * N)) P volume)
    (hind : IndepFun (fun ω => (Z ω, C ω)) U P) :
    tvDist (P.map fun ω => (Z ω, U ω)) (P.map fun ω => (Z ω, U ω + C ω)) ≤
      ∫⁻ ω, min 1 (ENNReal.ofReal (|C ω| / N)) ∂P := by
  have hUm : AEMeasurable U P := hU.aemeasurable
  have hZC : AEMeasurable (fun ω => (Z ω, C ω)) P := hZ.prodMk hC
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hZC hUm).1 hind
  rw [hU.map_eq] at hlaw
  have h := uniform_shift_prod' (Λ := P.map fun ω => (Z ω, C ω)) measurable_snd hN
  have hf : Measurable fun p : (E × ℝ) × ℝ => (p.1.1, p.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hm : Measurable fun p : (E × ℝ) × ℝ => (p.1, p.2 + p.1.2) :=
    measurable_fst.prodMk (measurable_snd.add (measurable_snd.comp measurable_fst))
  rw [lintegral_map' (measurable_bound measurable_snd N).aemeasurable hZC, ← hlaw] at h
  refine le_trans (le_of_eq ?_) ((tvDist_map_le hf).trans h)
  rw [Measure.map_map hf hm, AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (hZC.prodMk hUm),
    AEMeasurable.map_map_of_aemeasurable (hf.comp hm).aemeasurable (hZC.prodMk hUm)]
  rfl

theorem tendsto_uniform_bound' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {C : Ω → ℝ} (hC : AEMeasurable C P) :
    Tendsto (fun N : ℝ => ∫⁻ ω, min 1 (ENNReal.ofReal (|C ω| / N)) ∂P) atTop (𝓝 0) := by
  have he : ∀ N : ℝ, ∫⁻ ω, min 1 (ENNReal.ofReal (|C ω| / N)) ∂P =
      ∫⁻ x, min 1 (ENNReal.ofReal (|x| / N)) ∂(P.map C) := fun N =>
    (lintegral_map' (measurable_bound measurable_id N).aemeasurable hC).symm
  simp_rw [he]
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := P.map C) (l := (atTop : Filter ℝ))
    (F := fun N x => min 1 (ENNReal.ofReal (|x| / N))) (f := fun _ => 0) (fun _ => 1)
    (Eventually.of_forall fun N => measurable_bound measurable_id N)
    (Eventually.of_forall fun N => Eventually.of_forall fun ω => min_le_left _ _)
    (by simp) (Eventually.of_forall fun ω => by
      have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun N : ℝ => |ω| / N) atTop (𝓝 0))
      simpa using (tendsto_const_nhds (x := (1 : ℝ≥0∞))).min h1)
  simpa using h

end MoT.S11U
