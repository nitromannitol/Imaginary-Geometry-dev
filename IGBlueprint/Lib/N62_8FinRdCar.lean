import IGBlueprint.Lib.N62_8FinRdMean

/-!
# Node 62.8: one Borel set of samples on which the field has its boundary heights

`noise_thin`: a field in the good set of `N28_3.exists_boundary_good_set` is not seen by thin tests.
`exists_read_carrier`: a Borel set of samples, full for every ready word, on which the field has the heights of its word (`Reads`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ContDiff

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint.Lib.N59_2Fin

theorem sob_two {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) {c : ℝ} (h : sobolevSq 3 φ ≤ c) :
    InteractingSLE.Sobolev.sobolevSq 2 φ ≤ ENNReal.ofReal c := by
  refine le_trans (lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_) (sob_le_ofReal hφ hφc h)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  unfold InteractingSLE.Sobolev.sobWeight
  exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖ξ‖]) (by norm_num)

/-- The test of the half-plane given by a plane test with support in it. -/
theorem thin_eq_rescale {g : HField} {Φ : PlaneTest} (h : tsupport Φ ⊆ points hWin) (n : ℕ) :
    N28_3.transverseRescale ((2 : ℝ) ^ n) (by positivity) g ⟨Φ, Φ.contDiff, Φ.hasCompactSupport, h⟩ =
      g (asTest hWin (thinTest Φ n)) := by
  have hs : tsupport (thinTest Φ n) ⊆ points hWin := by
    refine (thin_tsupport Φ.hasCompactSupport subset_rfl).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    show 0 < (N59_2Fin.sq (tn n) z).im
    rw [sq_im]; exact mul_pos (tn_pos n) (h hz)
  rw [N28_3.transverseRescale_apply, ← smul_eq_mul, ← map_smul]
  congr 1
  ext z
  rw [asTest_thin hs]
  show (2 : ℝ) ^ n * Φ (N28_3.verticalScale _ _ z) = (2 : ℝ) ^ n * Φ _
  congr 2
  show (z.re : ℂ) + (((2 : ℝ) ^ n : ℝ) * z.im : ℂ) * Complex.I = _
  push_cast; rfl

/-- **One Borel set of samples on which the field has its boundary heights.** -/
theorem exists_read_carrier {k : ℝ} (hk : 0 < k) :
    ∃ S : Set Sample, Carrier k S ∧ ∀ p ∈ S, Reads k p.1 p.2.2 := by
  obtain ⟨E, hE, hae, hgood⟩ := N28_3.exists_boundary_good_set
  have hloc := fun w => N37_3.locInt_mean k w
  have hr : Measurable fun w : Word => regular hWin (w.mean k) := by
    refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    simp only [N25_2.regular_apply (hloc _)]
    exact N42_1Fin.measurable_mean_int k φ
  have hf : Measurable fun p : Sample => p.2.2 - regular hWin (p.1.mean k) := by
    refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    exact ((LQGMetric.measurable_distOn_apply φ).comp (measurable_snd.comp measurable_snd)).sub
      ((LQGMetric.measurable_distOn_apply φ).comp (hr.comp measurable_fst))
  refine ⟨{p | p.1.ready} ∩ {p | p.2.2 - regular hWin (p.1.mean k) ∈ E},
    ⟨(N42_1Fin.measurableSet_ready measurable_fst).inter (hf hE), fun p hp => hp.1, fun w hw => ?_⟩, fun p hp => ?_⟩
  · have h1 := N4_1.paired_snd' hk hw.1
    have hG : ∀ᵐ g ∂w.field k, g - regular hWin (w.mean k) ∈ E := by
      have : IsProbabilityMeasure (gffLaw hWin fun _ => (0 : ℝ)) :=
        N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm ((locallyIntegrable_const _).locallyIntegrableOn _)
      unfold Word.field
      have hmeas : MeasurableSet {g : HField | g - regular hWin (w.mean k) ∈ E} :=
        (hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)) :
          Measurable fun g : HField => ((w, ((default : Curve), g)) : Sample).2.2 - regular hWin (w.mean k)) hE
      rw [N37_3.gffLaw_eq_map_add (hloc w), ae_map_iff (N25_2.measurable_add_fld _).aemeasurable hmeas]
      have h2 := hae (N25_2.isZeroBoundaryGFF_gffLaw_zero N37_3.hWin_adm)
      filter_upwards [h2] with g hg
      simpa using hg
    rw [← h1] at hG
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hG] with z hz
    exact ⟨hw, hz⟩
  · obtain ⟨hw, hp⟩ := hp
    intro s J q hO K hK hKH hKJ Φ hΦ ⟨c, hc⟩
    have hs : ∀ n, tsupport (thinTest (Φ n) n) ⊆ points hWin := fun n => by
      refine (thin_tsupport hK (hΦ n)).trans ?_
      rintro _ ⟨z, hz, rfl⟩
      show 0 < (N59_2Fin.sq (tn n) z).im
      rw [sq_im]; exact mul_pos (tn_pos n) (hKH hz)
    refine ⟨Eventually.of_forall hs, ?_⟩
    have h1 := hgood _ hp (fun n => Φ n) (fun n => (Φ n).contDiff) K hK hKH hΦ (ENNReal.ofReal c) ENNReal.ofReal_ne_top
      fun n => sob_two (Φ n).contDiff (Φ n).hasCompactSupport (hc n)
    have h2 := mean_thin hw.1 (k := k) hO hK hKH hKJ hΦ hc
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr fun n => ?_
    have h4 := thin_eq_rescale (g := p.2.2 - regular hWin (p.1.mean k)) ((hΦ n).trans hKH) n
    have h5 : regular hWin (p.1.mean k) (asTest hWin (thinTest (Φ n) n)) =
        ∫ z, p.1.mean k z * thinTest (Φ n) n z := by
      rw [N25_2.regular_apply (hloc _)]
      congr 1; funext z; rw [asTest_thin (hs n)]
    refine (congrArg₂ (· + ·) h4 rfl).trans ?_
    rw [show (p.2.2 - regular hWin (p.1.mean k)) (asTest hWin (thinTest (Φ n) n)) =
      p.2.2 (asTest hWin (thinTest (Φ n) n)) - regular hWin (p.1.mean k) (asTest hWin (thinTest (Φ n) n)) from rfl, h5]
    ring

end IGBlueprint.Lib.N62_8Fin
