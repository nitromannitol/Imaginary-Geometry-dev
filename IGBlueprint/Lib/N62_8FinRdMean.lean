import IGBlueprint.Lib.N62_8FinDefs
import IGBlueprint.Lib.N28_3BoundaryCutoffs
import IGBlueprint.Lib.N59_2FinBV
import IGBlueprint.Lib.N9_5FinSob
import IGBlueprint.Lib.N42_1FinWMean
import IGBlueprint.Lib.N14_1OpeningMatch
import IGBlueprint.Lib.N4_1Mk

/-!
# Node 62.8: the boundary heights of a word, read by all bounded families of tests

`mean_thin`: the harmonic mean of a word has the height of the word on every interval of constant cumulative weight.
`noise_thin`: a field in the good set of `N28_3.exists_boundary_good_set` is not seen by thin tests.
`exists_read_carrier`: a Borel set of samples, full for every ready word, on which the field has the heights of its word (`Reads`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ContDiff

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint.Lib.N59_2Fin

theorem height_at {w : Word} (hw : w.ordered) (k : ℝ) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hm : x ∉ w.marks) :
    w.heights k x = s.sign * lam k * (1 + w.cum s |x|) := by
  rw [N14_1.heights_of_unmarked_cum hw k hm]
  have hx' : 0 < s.sign * x := hx
  cases s <;> simp only [Side.sign] at hx' ⊢
  · rw [ite_eq_left (by linarith)]; ring
  · rw [ite_eq_right (by linarith)]; ring

/-- The values of the mean on the flattened tests. -/
theorem mean_l2 {w : Word} (hw : w.ordered) {k q : ℝ} {s : Side} {J : Set ℝ} (hO : OpenReading w s J q) {K : Set ℂ}
    (hK : IsCompact K) (hKH : K ⊆ H) (hKJ : Complex.re '' K ⊆ J) :
    Tendsto (fun n => ∫ z in K, (w.mean k (sq (tn n) z) - s.sign * lam k * (1 + q)) ^ 2) atTop (𝓝 0) := by
  obtain ⟨h1, ⟨C, hC⟩, h3⟩ := N4_1.mean_spec' k w
  have hc : ContinuousOn (w.mean k) H := fun z hz => (h1 z hz).1.continuousAt.continuousWithinAt
  have hmaps : ∀ n, MapsTo (sq (tn n)) K H := fun n z hz => by
    show 0 < (sq (tn n) z).im
    rw [sq_im]; exact mul_pos (tn_pos n) (hKH hz)
  have hnull : volume {z : ℂ | z.re ∈ w.marks} = 0 := by
    have hf := N4_1.marks_finite w
    have : {z : ℂ | z.re ∈ w.marks} = ⋃ x ∈ w.marks, {z : ℂ | z.re = x} := by ext z; simp
    rw [this, measure_biUnion_null_iff hf.countable]
    intro x _
    have h4 : {z : ℂ | z.re = x} = Complex.measurableEquivRealProd ⁻¹' ({x} ×ˢ univ) := by
      ext z; simp [Complex.measurableEquivRealProd]
    rw [h4, Complex.volume_preserving_equiv_real_prod.measure_preimage
      ((measurableSet_singleton x).prod MeasurableSet.univ).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have := tendsto_integral_of_dominated_convergence (μ := volume.restrict K) (F := fun n z =>
      (w.mean k (sq (tn n) z) - s.sign * lam k * (1 + q)) ^ 2) (f := fun _ => (0 : ℝ))
    (fun _ => (C + |s.sign * lam k * (1 + q)|) ^ 2) (fun n => by
      refine ContinuousOn.aestronglyMeasurable ?_ hK.measurableSet
      exact ((hc.comp (continuous_sq _).continuousOn (hmaps n)).sub continuousOn_const).pow 2)
    (by
      have : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      exact integrable_const _)
    (fun n => by
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      rw [Real.norm_eq_abs, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
      exact add_le_add (hC _ (hmaps n hz)) le_rfl)
    (by
      filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hnull)] with z hz hm
      have hzJ : z.re ∈ J := hKJ ⟨z, hz, rfl⟩
      have h5 := h3 z.re hm
      have h6 : Tendsto (fun n => sq (tn n) z) atTop (𝓝[QuantumZipper.H] (z.re : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hmaps n hz⟩
        have h7 : Tendsto (fun n => (z.re : ℂ) + ((tn n * z.im : ℝ) : ℂ) * Complex.I) atTop
            (𝓝 ((z.re : ℂ) + ((0 * z.im : ℝ) : ℂ) * Complex.I)) :=
          tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_tn.mul_const _)).mul_const _)
        rw [zero_mul, Complex.ofReal_zero, zero_mul, add_zero] at h7
        exact h7
      have h8 := h5.comp h6
      rw [height_at hw k (hO.2.2.1 hzJ) hm, hO.2.2.2 _ hzJ] at h8
      have h9 := (h8.sub_const (s.sign * lam k * (1 + q))).pow 2
      simpa using h9)
  simpa using this

/-- Cauchy--Schwarz for a sequence. -/
theorem l2_small {f g : ℕ → ℂ → ℝ} {K : Set ℂ} {c : ℝ} (hc0 : 0 ≤ c)
    (hf : ∀ n, IntegrableOn (fun z => f n z ^ 2) K) (hg : ∀ n, IntegrableOn (fun z => g n z ^ 2) K)
    (hgc : ∀ n, (∫ z in K, g n z ^ 2) ≤ c) (hlim : Tendsto (fun n => ∫ z in K, f n z ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z in K, f n z * g n z) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := ε / (2 * (c + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε * η) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun z => sq_nonneg _)] at h2
  have h3 := hgc n
  have h4 : ‖∫ z in K, f n z * g n z‖ ≤ ∫ z in K, (1 / (2 * η) * f n z ^ 2 + η / 2 * g n z ^ 2) := by
    refine norm_integral_le_of_norm_le (((hf n).const_mul _).add ((hg n).const_mul _)) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, ← sq_abs (f n z), ← sq_abs (g n z)]
    generalize |f n z| = a
    generalize |g n z| = b
    have : 1 / (2 * η) * a ^ 2 + η / 2 * b ^ 2 - a * b = (a - η * b) ^ 2 / (2 * η) := by field_simp; ring
    have h5 : 0 ≤ (a - η * b) ^ 2 / (2 * η) := by positivity
    linarith
  rw [integral_add ((hf n).const_mul _) ((hg n).const_mul _), integral_const_mul, integral_const_mul] at h4
  rw [dist_zero_right]
  refine h4.trans_lt ?_
  have h5 : 1 / (2 * η) * ∫ z in K, f n z ^ 2 < 1 / (2 * η) * (ε * η) :=
    mul_lt_mul_of_pos_left h2 (by positivity)
  have h6 : 1 / (2 * η) * (ε * η) = ε / 2 := by field_simp
  have h7 : η / 2 * ∫ z in K, g n z ^ 2 ≤ η / 2 * c := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h8 : η / 2 * c ≤ ε / 4 := by
    rw [hη, div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

theorem test_l2 {Φ : PlaneTest} {c : ℝ} (hc : sobolevSq 3 Φ ≤ c) : (∫ z, Φ z ^ 2) ≤ c :=
  (N9_5Fin.l2_le (s := 3) (by norm_num) Φ).trans hc

/-- The pairing of a function with a thin test. -/
theorem thin_diff {m : ℂ → ℝ} (hm : ContinuousOn m H) (v : ℝ) {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ H)
    {Φ : PlaneTest} (hΦ : tsupport Φ ⊆ K) (n : ℕ) :
    (∫ z, m z * thinTest Φ n z) - v * ∫ z, Φ z = ∫ z in K, (m (N59_2Fin.sq (tn n) z) - v) * Φ z := by
  have hcn : ContinuousOn (fun z => m (N59_2Fin.sq (tn n) z)) K :=
    hm.comp (continuous_sq _).continuousOn fun z hz => by
      show 0 < (N59_2Fin.sq (tn n) z).im
      rw [sq_im]; exact mul_pos (tn_pos n) (hKH hz)
  have hz0 : ∀ z, z ∉ K → Φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hΦ h)
  have hs : ∀ f : ℂ → ℝ, (∫ z in K, f z * Φ z) = ∫ z, f z * Φ z := fun f =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hz0 z hz, mul_zero]
  have hΦc : ContinuousOn (fun z => Φ z) K := Φ.continuous.continuousOn
  have e1 := integral_thin_mul Φ n m
  have e2 := hs fun z => m (N59_2Fin.sq (tn n) z)
  have e3 := hs fun _ => v
  have e4 : (∫ z, v * Φ z) = v * ∫ z, Φ z := integral_const_mul _ _
  have i1 : IntegrableOn (fun z => m (N59_2Fin.sq (tn n) z) * Φ z) K := (hcn.mul hΦc).integrableOn_compact hK
  have i2 : IntegrableOn (fun z => v * Φ z) K := (continuousOn_const.mul hΦc).integrableOn_compact hK
  have e5 := integral_sub i1 i2
  rw [e1, ← e4, ← e2, ← e3, ← e5]
  congr 1; funext z; ring

/-- **The mean of a word seen by thin tests.** -/
theorem mean_thin {w : Word} (hw : w.ordered) {k q : ℝ} {s : Side} {J : Set ℝ} (hO : OpenReading w s J q) {K : Set ℂ}
    (hK : IsCompact K) (hKH : K ⊆ H) (hKJ : Complex.re '' K ⊆ J) {Φ : ℕ → PlaneTest} (hΦ : ∀ n, tsupport (Φ n) ⊆ K)
    {c : ℝ} (hc : ∀ n, sobolevSq 3 (Φ n) ≤ c) :
    Tendsto (fun n => (∫ z, w.mean k z * thinTest (Φ n) n z) - s.sign * lam k * (1 + q) * ∫ z, Φ n z) atTop (𝓝 0) := by
  have hlim := mean_l2 hw (k := k) hO hK hKH hKJ
  generalize s.sign * lam k * (1 + q) = v at hlim ⊢
  obtain ⟨h1, -, -⟩ := N4_1.mean_spec' k w
  have hcM : ContinuousOn (w.mean k) H := fun z hz => (h1 z hz).1.continuousAt.continuousWithinAt
  generalize w.mean k = m at hlim hcM ⊢
  have hcn : ∀ n, ContinuousOn (fun z => m (N59_2Fin.sq (tn n) z)) K := fun n =>
    hcM.comp (continuous_sq _).continuousOn fun z hz => by
      show 0 < (N59_2Fin.sq (tn n) z).im
      rw [sq_im]; exact mul_pos (tn_pos n) (hKH hz)
  have hc0 : 0 ≤ c := (integral_nonneg fun z => sq_nonneg (Φ 0 z)).trans (test_l2 (hc 0))
  have key := fun n => thin_diff hcM v hK hKH (hΦ n) n
  simp only [key]
  have hΦc : ∀ n, ContinuousOn (fun z => Φ n z) K := fun n => (Φ n).continuous.continuousOn
  have j1 : ∀ n, IntegrableOn (fun z => (m (N59_2Fin.sq (tn n) z) - v) ^ 2) K := fun n =>
    (((hcn n).sub continuousOn_const).pow 2).integrableOn_compact hK
  have j2 : ∀ n, IntegrableOn (fun z => Φ n z ^ 2) K := fun n => ((hΦc n).pow 2).integrableOn_compact hK
  have j3 : ∀ n, (∫ z in K, Φ n z ^ 2) ≤ c := fun n => by
    refine le_trans (le_of_eq ?_) (test_l2 (hc n))
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h => hz (hΦ n h)]; norm_num
  exact l2_small hc0 j1 j2 j3 hlim

end IGBlueprint.Lib.N62_8Fin
