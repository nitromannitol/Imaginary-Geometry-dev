import IGBlueprint.Lib.N72_7FinAbvDefs
import IGBlueprint.Lib.N72_5FinLoc
import IGBlueprint.Lib.N64_1FinBdv
import IGBlueprint.Lib.N59_2FinRead
import IGBlueprint.Lib.N27_1Q3

/-!
# Node 72.7, `AbvField`: one null set for all constants

`exists_null`: for a full set `A` of the constant data `b` there is a Borel set of fields on `cap` which is a null set for EVERY constant, and each field on `cap`
which has the boundary value `b` and is not in this set extends to a field in `A`. `miss`: a fibre lemma.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_7Fin.Abf

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (tn tn_pos sq sq_re sq_im thin_tsupport asTest_thin)

/-- **A set which is null in the fibre is missed.** -/
theorem miss {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (h : Given ν F G K) {E : Set Y} (hE : MeasurableSet E) : ∀ᵐ x ∂ν, K (F x) E = 0 → G x ∉ E := by
  have hq : AEMeasurable (fun z => K z E) (ν.map F) := (Measure.measurable_coe hE).comp_aemeasurable h.2.2.1
  set A : Set X := {z | hq.mk _ z = 0} with hA
  have hAm : MeasurableSet A := hq.measurable_mk (measurableSet_singleton 0)
  have e := ae_of_ae_map h.1 hq.ae_eq_mk
  have h1 : ν {x | F x ∈ A ∧ G x ∈ E} = 0 := by
    rw [h.2.2.2.2 A E hAm hE]
    refine (lintegral_congr_ae (g := fun _ => 0) ((ae_restrict_iff'₀ (h.1.nullMeasurableSet_preimage hAm)).2 ?_)).trans lintegral_zero
    filter_upwards [e] with x hx hxA
    exact hx.trans hxA
  have h2 : ∀ᵐ x ∂ν, ¬(F x ∈ A ∧ G x ∈ E) := by rw [ae_iff]; simpa only [not_not] using h1
  filter_upwards [e, h2] with x hx h3 h0 hG
  exact h3 ⟨hx.symm.trans h0, hG⟩

/-! ### The test -/

def ctr : ℂ := ((1/16 : ℝ) : ℂ) * Complex.I

theorem ball_im {z : ℂ} (hz : z ∈ closedBall ctr (1/32)) : |z.re| ≤ 1/32 ∧ |z.im - 1/16| ≤ 1/32 := by
  rw [mem_closedBall, Complex.dist_eq] at hz
  have h1 := (Complex.abs_re_le_norm (z - ctr)).trans hz
  have h2 := (Complex.abs_im_le_norm (z - ctr)).trans hz
  rw [Complex.sub_re, ctr, Complex.re_ofReal_mul, Complex.I_re, mul_zero, sub_zero] at h1
  rw [Complex.sub_im, ctr, Complex.im_ofReal_mul, Complex.I_im, mul_one] at h2
  exact ⟨h1, h2⟩

theorem exists_test : ∃ Φ : PlaneTest, tsupport Φ ⊆ closedBall ctr (1/32) ∧ 0 < ∫ z : ℂ, Φ z := by
  let f : ContDiffBump ctr := ⟨1/64, 1/32, by norm_num, by norm_num⟩
  exact ⟨⟨f, f.contDiff, f.hasCompactSupport, subset_univ _⟩, f.tsupport_eq.subset, f.integral_pos⟩

theorem ball_H : closedBall ctr (1/32) ⊆ H := fun z hz => by
  have h := (abs_le.1 (ball_im hz).2).1
  show 0 < z.im
  linarith

theorem ball_re : Complex.re '' closedBall ctr (1/32) ⊆ Ioo (-(1/2)) (1/2) := by
  rintro _ ⟨z, hz, rfl⟩
  have h := abs_le.1 (ball_im hz).1
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem pts_cap : points cap = halfDisk (1/4) := N27_1Q3.points_hCap _

theorem cap_le : cap ≤ hWin := fun z hz => ((show z ∈ halfDisk (1/4) from pts_cap ▸ hz).1 : z ∈ H)

/-- The thin tests are tests of `cap`. -/
theorem thin_cap {Φ : PlaneTest} (h : tsupport Φ ⊆ closedBall ctr (1/32)) (n : ℕ) : tsupport (thinTest Φ n) ⊆ points cap := by
  refine (thin_tsupport (isCompact_closedBall _ _) h).trans ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h1, h2⟩ := ball_im hz
  have h2 := abs_le.1 h2
  have ht : tn n ≤ 1 := by
    unfold tn
    exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have h0 := tn_pos n
  have h3 : 0 < z.im := ball_H hz
  rw [pts_cap]
  refine ⟨show 0 < (sq (tn n) z).im by rw [sq_im]; exact mul_pos h0 h3, ?_⟩
  rw [mem_ball_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [sq_re, sq_im, abs_of_pos (mul_pos h0 h3)]
  nlinarith

/-- The limit along the thin tests. -/
theorem lim_of_bv {U : Window} {k : Fld U} {b : ℝ} (hk : boundaryValue k (Ioo (-(1/2)) (1/2)) b) {Φ : PlaneTest} (h : tsupport Φ ⊆ closedBall ctr (1/32)) :
    Tendsto (fun n => k (asTest U (thinTest Φ n))) atTop (𝓝 (b * ∫ z : ℂ, Φ z)) := by
  have h1 := (hk _ (isCompact_closedBall _ _) ball_H ball_re (fun _ => Φ) (fun _ => h) ⟨_, fun _ => le_rfl⟩).2
  have h2 := h1.add_const (b * ∫ z : ℂ, Φ z)
  simpa using h2

theorem bv_mono {U : Window} {k : Fld U} {b : ℝ} {I J : Set ℝ} (h : boundaryValue k I b) (hJ : J ⊆ I) : boundaryValue k J b :=
  fun K a1 a2 a3 => h K a1 a2 (a3.trans hJ)

theorem res_thin {Φ : PlaneTest} (h : tsupport Φ ⊆ closedBall ctr (1/32)) (n : ℕ) (G : HField) :
    restrictField cap G (asTest cap (thinTest Φ n)) = G (asTest hWin (thinTest Φ n)) := by
  have hn := thin_cap h n
  rw [N2_3R.restrictField_apply cap_le]
  congr 1
  ext z
  rw [N21_2.asTest_apply_of_le cap_le, asTest_thin (hn.trans cap_le), asTest_thin hn]

/-- **One null set for all constants.** -/
theorem exists_null {b : ℝ} {A : Set HField} (hA : ∀ᵐ G ∂gffLaw hWin (fun _ => b), G ∈ A) :
    ∃ N : Set (Fld cap), MeasurableSet N ∧ (∀ c₀ : ℝ, (gffLaw hWin fun _ => c₀).map (restrictField cap) N = 0) ∧
      ∀ T : HField, boundaryValue T (Ioo (-(1/2)) (1/2)) b → restrictField cap T ∉ N → ∃ G ∈ A, restrictField cap G = restrictField cap T := by
  have hr : Measurable (restrictField cap : HField → Fld cap) := N2_3R.measurable_restrictField cap_le
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Fld cap) := LQGMetric.standardBorelSpace_distOn _
  have : IsProbabilityMeasure (gffLaw hWin fun _ => b) := by
    rw [← N27_1Q3.flat_field one_pos b]; exact N7_1F.isProb_word _ _
  obtain ⟨Φ, h1, h2⟩ := exists_test
  have h3 := N72_5Fin.ae_image (ν := (gffLaw hWin fun _ => b).map (restrictField cap)) (F := id) hr measurable_id (by rw [Measure.map_id]) hA
  have h4 := ae_iff.1 h3
  refine ⟨toMeasurable ((gffLaw hWin fun _ => b).map (restrictField cap)) {k | ¬∃ G, G ∈ A ∧ restrictField cap G = id k} ∩
    {k | Tendsto (fun n => k (asTest cap (thinTest Φ n))) atTop (𝓝 (b * ∫ z : ℂ, Φ z))},
    (measurableSet_toMeasurable _ _).inter (measurableSet_tendsto _ fun n => N25_2.measurable_eval _), fun c₀ => ?_, fun T hT hN => ?_⟩
  · by_cases hc : c₀ = b
    · subst hc
      exact measure_mono_null inter_subset_left (by rw [measure_toMeasurable]; exact h4)
    · refine measure_mono_null inter_subset_right ?_
      rw [Measure.map_apply hr (measurableSet_tendsto _ fun n => N25_2.measurable_eval _), measure_eq_zero_iff_ae_notMem]
      filter_upwards [N64_1Fin.bv_const c₀] with G hG hm
      have h5 : Tendsto (fun n => G (asTest hWin (thinTest Φ n))) atTop (𝓝 (b * ∫ z : ℂ, Φ z)) :=
        (show Tendsto (fun n => restrictField cap G (asTest cap (thinTest Φ n))) atTop _ from hm).congr fun n => res_thin h1 n G
      exact hc (mul_right_cancel₀ h2.ne' (tendsto_nhds_unique (lim_of_bv (bv_mono hG (subset_univ _)) h1) h5))
  · by_contra hno
    refine hN ⟨subset_toMeasurable _ _ fun ⟨G, g1, g2⟩ => hno ⟨G, g1, g2⟩, ?_⟩
    exact (lim_of_bv hT h1).congr fun n => (res_thin h1 n T).symm

end IGBlueprint.Lib.N72_7Fin.Abf
