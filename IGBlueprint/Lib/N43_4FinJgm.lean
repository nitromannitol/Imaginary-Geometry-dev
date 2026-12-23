import IGBlueprint.Lib.N43_1FinPre
import IGBlueprint.Lib.N43_4FinNul
import IGBlueprint.Lib.N43_4FinJmp
import IGBlueprint.Lib.N4_1PartsCurve

/-!
# Node 43.4: the geometry of a cut at a fixed time

For a stage `a` cut at the time `T` (`Rst a b T`): the chart fixes the pole, its image is the complement of the hull, it is a uniformization,
and a closed null set of real contacts has a null preimage on the real line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint InteractingSLE
open QuantumZipper (fwdMapInv fwdHull)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N4_6Zip

variable {a b : Stage} {T : ℝ≥0}

theorem cut_pole (R : Rst a b T) : a.zipChart T pole = pole := by
  obtain ⟨r, V, γ, hr, hV, hV0, hγ, hVE, -⟩ := exists_global_prefix R.ga R.Wa R.a0 R.lt
  have h1 := zipChart_of_global R.pos hγ hV hV0 hr hVE
  exact h1.2 (N17_2Chart.pole_mem)

theorem segment_trace_of (hg : a.generated) (hT0 : 0 < T) : (a.segment T).trace = pt '' (a.η '' Icc 0 T) := by
  have hc := N4_3Start.eta_continuous hg
  rw [N4_1Parts.segment_eq_raw a hc, N19_2.trace_ofRaw]
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨_, ⟨((T : ℝ) * u).toNNReal, ⟨zero_le, ?_⟩, rfl⟩, rfl⟩
    rw [Real.toNNReal_le_iff_le_coe]
    nlinarith [u.2.2, T.coe_nonneg]
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have hT : (0 : ℝ) < T := hT0
    refine ⟨⟨s / T, by positivity, (div_le_one hT).2 (NNReal.coe_le_coe.2 hs.2)⟩, ?_⟩
    show pt (a.η ((T : ℝ) * (s / T)).toNNReal) = _
    rw [mul_div_cancel₀ _ hT.ne', Real.toNNReal_coe]

theorem segment_trace (R : Rst a b T) : (a.segment T).trace = pt '' (a.η '' Icc 0 T) := segment_trace_of R.ga R.pos

theorem cut_half (R : Rst a b T) : a.zipChart T '' half = pt '' (H \ fwdHull a.toDrive.realDriver T) := by
  show a.zipChart T '' (pt '' H) = _
  rw [← R.unzip_image, image_image, image_image]
  exact image_congr R.unzip_spec.2

/-- The complement of the hull is a component of the complement of the trace. -/
theorem cut_conn_of (hg : a.generated) (hT : (T : ℝ≥0∞) < a.life) {Q : Set ℂ} (hQ : IsPreconnected Q) (h1 : Q ⊆ H \ a.η '' Icc 0 T) {v : ℂ} (hv : v ∈ Q)
    (hv' : v ∈ H \ fwdHull a.toDrive.realDriver T) : Q ⊆ H \ fwdHull a.toDrive.realDriver T := by
  obtain ⟨⟨z₀, hz₀, hcomp⟩, -⟩ := hg.1.2.2 T hT
  have hcomp' : connectedComponentIn (H \ a.η '' Icc 0 T) z₀ = H \ fwdHull a.toDrive.realDriver T := hcomp
  rw [← hcomp'] at hv' ⊢
  rw [connectedComponentIn_eq hv']
  exact hQ.subset_connectedComponentIn hv h1

/-- A point joined to a far point off the trace is not in the hull. -/
theorem cut_free_of (hg : a.generated) (hW : Continuous a.W) (hT : (T : ℝ≥0∞) < a.life) {O : Set ℂ} (hO : IsPreconnected O) (h1 : O ⊆ H \ a.η '' Icc 0 T) {v y : ℂ} (hv : v ∈ O) (hy : y ∈ O)
    {n : ℝ} (hn : a.η '' Icc 0 T ⊆ closedBall 0 n) (hyn : n < ‖y‖) : v ∈ H \ fwdHull a.toDrive.realDriver T := by
  obtain ⟨M, hM⟩ := (isBounded_fwdHull (hW.comp continuous_real_toNNReal : Continuous a.toDrive.realDriver) (T : ℝ)).subset_closedBall 0
  have hy0 : 0 < y.im := (h1 hy).1
  let L : Set ℂ := (fun t : ℝ => y + (t : ℂ) * Complex.I) '' Ici 0
  have hLc : IsPreconnected L := (convex_Ici (0 : ℝ)).isPreconnected.image _ (by fun_prop)
  have hyL : y ∈ L := ⟨0, self_mem_Ici, by simp⟩
  have hnorm : ∀ t : ℝ, 0 ≤ t → ‖y‖ ≤ ‖y + (t : ℂ) * Complex.I‖ := fun t ht => by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith
  have hLs : L ⊆ H \ a.η '' Icc 0 T := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' : (0 : ℝ) ≤ t := ht
    refine ⟨?_, fun h => ?_⟩
    · show 0 < (y + (t : ℂ) * Complex.I).im
      simp; linarith
    · have h2 := hn h
      rw [mem_closedBall_zero_iff] at h2
      exact absurd (hyn.trans_le ((hnorm t ht').trans h2)) (lt_irrefl _)
  have hU : IsPreconnected (O ∪ L) := hO.union y hy hyL hLc
  -- a far point of the ray
  have hf : y + ((|M| + 1 : ℝ) : ℂ) * Complex.I ∈ H \ fwdHull a.toDrive.realDriver T := by
    have h3 : y + ((|M| + 1 : ℝ) : ℂ) * Complex.I ∈ L := ⟨|M| + 1, show (0 : ℝ) ≤ _ by positivity, rfl⟩
    refine ⟨(hLs h3).1, fun h => ?_⟩
    have h2 := hM h
    rw [mem_closedBall_zero_iff] at h2
    have h4 := Complex.abs_im_le_norm (y + ((|M| + 1 : ℝ) : ℂ) * Complex.I)
    have h5 : (y + ((|M| + 1 : ℝ) : ℂ) * Complex.I).im = y.im + (|M| + 1) := by simp
    rw [h5, abs_of_pos (by positivity)] at h4
    linarith [le_abs_self M]
  exact cut_conn_of hg hT hU (union_subset h1 hLs) (Or.inr ⟨|M| + 1, show (0 : ℝ) ≤ _ by positivity, rfl⟩) hf (Or.inl hv)

theorem cut_conn (R : Rst a b T) {Q : Set ℂ} (hQ : IsPreconnected Q) (h1 : Q ⊆ H \ a.η '' Icc 0 T) {v : ℂ} (hv : v ∈ Q)
    (hv' : v ∈ H \ fwdHull a.toDrive.realDriver T) : Q ⊆ H \ fwdHull a.toDrive.realDriver T := cut_conn_of R.ga R.lt hQ h1 hv hv'

theorem cut_free (R : Rst a b T) {O : Set ℂ} (hO : IsPreconnected O) (h1 : O ⊆ H \ a.η '' Icc 0 T) {v y : ℂ} (hv : v ∈ O) (hy : y ∈ O)
    {n : ℝ} (hn : a.η '' Icc 0 T ⊆ closedBall 0 n) (hyn : n < ‖y‖) : v ∈ H \ fwdHull a.toDrive.realDriver T :=
  cut_free_of R.ga R.Wa R.lt hO h1 hv hy hn hyn

theorem cut_uni (R : Rst a b T) : IsUniformization (a.zipChart T) half (a.zipChart T '' half) := by
  have hz := R.unzip_spec.2
  have hinj : InjOn (a.zipChart T) half := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [hz x hx, hz y hy] at h
    exact congrArg pt (R.unzip_inj hx hy (OnePoint.coe_injective h))
  have hco : ContinuousOn (a.zipChart T) half := R.unzip_spec.1.mono subset_closure
  refine ⟨N1_2.isRegion_half, ?_, ⟨mapsTo_image _ _, hinj, surjOn_image _ _⟩, hco, ?_⟩
  · refine ⟨?_, N1_2.isRegion_half.2.image _ hco⟩
    rw [cut_half R, ← R.unzip_image]
    exact OnePoint.isOpenMap_coe _ (SmallGammaGeodesics.CC.isOpen_image_conf N1_2.isOpen_H R.unzip_diff R.unzip_inj)
  · rintro z ⟨x, hx, e⟩ -
    obtain rfl := OnePoint.coe_injective e
    refine ((R.unzip_diff x hx).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hx] with y hy
    show value (a.zipChart T (pt y)) = _
    rw [hz y hy]; rfl

/-- The limit of the inverse chart at a real point. -/
theorem cut_lim (R : Rst a b T) {x c : ℝ} (h : a.zipChart T (realPt x) = realPt c) : Tendsto (a.unzip T) (𝓝[H] (x : ℂ)) (𝓝 (c : ℂ)) := by
  obtain ⟨h1, h2⟩ := R.unzip_spec
  have hx : realPt x ∈ closure half := N1_1.pt_mem_cl (show (0 : ℝ) ≤ ((x : ℝ) : ℂ).im by simp)
  have h3 := h1 _ hx
  unfold ContinuousWithinAt at h3
  rw [h] at h3
  have h4 : Tendsto pt (𝓝[H] (x : ℂ)) (𝓝[closure half] (realPt x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz using subset_closure ⟨z, hz, rfl⟩
  have h5 : Tendsto (fun z => pt (a.unzip T z)) (𝓝[H] (x : ℂ)) (𝓝 (realPt c)) := by
    refine (h3.comp h4).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using h2 z hz
  exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.tendsto_nhds_iff.2 h5

/-- **Null sets of contacts have null preimages.** -/
theorem cut_null (R : Rst a b T) {C : Set ℝ} (hC : IsClosed C) (h0 : volume C = 0) :
    volume {x : ℝ | ∃ c ∈ C, a.zipChart T (realPt x) = realPt c} = 0 := by
  obtain ⟨r, V, γ, hr, hV, hV0, hγ, hVE, -⟩ := exists_global_prefix R.ga R.Wa R.a0 R.lt
  have hinv : fwdMapInv V T = a.unzip T := fwdMapInv_eq_of_eqOn T.coe_nonneg hr hVE
  have hB := hγ.hasBdryLimits hV hV0 T.coe_nonneg
  rw [hinv] at hB
  have hcl : ∀ y : ℝ, ((y : ℝ) : ℂ) ∈ closure H := fun y => by
    show _ ∈ closure QuantumZipper.H
    rw [closure_H]; show (0 : ℝ) ≤ ((y : ℝ) : ℂ).im; simp
  have he : EqOn (extendFrom H (a.unzip T)) (a.unzip T) H := fun z hz =>
    extendFrom_eq (subset_closure hz) ((R.unzip_diff.continuousOn z hz))
  have h1 := null_values (F := extendFrom H (a.unzip T)) (continuousOn_extendFrom (by show QuantumZipper.Hbar ⊆ closure QuantumZipper.H; rw [closure_H]) hB) (R.unzip_diff.congr he) (fun z hz => by
    rw [he hz]
    have : a.unzip T z ∈ a.unzip T '' H := ⟨z, hz, rfl⟩
    rw [R.unzip_image] at this; exact this.1) hC h0
  refine measure_mono_null (fun x hx => ?_) h1
  obtain ⟨c, hc, e⟩ := hx
  exact ⟨c, hc, extendFrom_eq (hcl x) (cut_lim R e)⟩

end IGBlueprint.Lib.N43_4Fin
