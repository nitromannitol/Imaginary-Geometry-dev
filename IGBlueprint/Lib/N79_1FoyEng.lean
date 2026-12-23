import IGBlueprint.Lib.N79_1FoyTst
import IGBlueprint.Lib.N30_2FinFPlane
import IGBlueprint.Lib.N31_1FinN2Ch

/-!
# Node 79.1, `LayerStep`: the energies of the tests converge

A test on the disc has at most the energy `(2 π) ^ 3 * ∫ (φ w * ‖w - 2‖) ^ 2`, since each circle about `2` which meets the disc leaves it. The tests `tst` are
bounded and constant from some index on at each point, so they are a Cauchy sequence for the Green energy (`tst_cauchy`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N79_1Foy

open IGBlueprint LQGMetric
open N22_1Fin (Anch anch_of_adm gc_eq gc_self rz rz_sub)

theorem dWin_D : (dWin : Set ℂ) = D := isOpen_ball.interior_eq

/-- A test on the disc as a test on the plane. -/
def pl (φ : DiskTest) : TestC := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩

theorem dist_two {z : ℂ} (hz : z ∈ D) : ‖z - 2‖ ∈ Ioo 1 3 := by
  rw [D, mem_ball_zero_iff] at hz
  have h1 := norm_sub_norm_le (2 : ℂ) z
  have h2 := norm_sub_le z 2
  rw [norm_sub_rev] at h1
  have h3 : ‖(2 : ℂ)‖ = 2 := by simp
  constructor <;> linarith

theorem disk_anch : Anch dWin := anch_of_adm N31_1Fin.dwin_adm ⟨0, by rw [dWin_D]; simp [D]⟩

theorem disk_ne : (dWin : Set ℂ).Nonempty := ⟨0, by rw [dWin_D]; simp [D]⟩

theorem disk_energy (φ : TestC) (hφ : tsupport φ ⊆ D) :
    greenCov dWin φ φ ≤ (2 * π) ^ 3 * ∫ w, (φ w * ‖w - 2‖) ^ 2 := by
  refine N30_2FinF.cov_le disk_anch disk_ne φ (a := 1) (b := 3) one_pos (fun z hz => dist_two (hφ hz)) fun r hr => ⟨2 + r, ?_, ?_⟩
  · rw [mem_sphere, dist_eq, add_sub_cancel_left, norm_real, Real.norm_eq_abs, abs_of_pos (one_pos.trans hr.1)]
  · rw [dWin_D, D, mem_ball_zero_iff, not_lt]
    have h : (2 : ℂ) + r = ((2 + r : ℝ) : ℂ) := by push_cast; ring
    rw [h, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hr.1])]
    linarith [hr.1]

/-- Tests which are bounded and constant from some index on at each point have converging energies. -/
theorem cauchy_of_bounded (φ : ℕ → DiskTest) {M : ℝ} (hM : ∀ n z, |φ n z| ≤ M) (hev : ∀ z, ∃ a, ∀ᶠ n in atTop, φ n z = a) :
    ∃ c : ℝ, Tendsto (fun p : ℕ × ℕ => greenCov D (φ p.1) (φ p.2)) atTop (𝓝 c) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have hs : ∀ n, tsupport (φ n) ⊆ D := fun n => (φ n).tsupport_subset.trans_eq dWin_D
  have hz0 : ∀ n, ∀ z ∉ D, φ n z = 0 := fun n z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hs n h)
  have h1 : Tendsto (fun p : ℕ × ℕ => ∫ w, ((φ p.1 w - φ p.2 w) * ‖w - 2‖) ^ 2) atTop (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (D.indicator fun _ => (2 * M * 3) ^ 2) (.of_forall fun p => ?_) (.of_forall fun p => .of_forall fun z => ?_) ?_
      (.of_forall fun z => ?_)
    · have a := (φ p.1).continuous
      have b := (φ p.2).continuous
      exact (((a.sub b).mul (continuous_id.sub continuous_const).norm).pow 2).aestronglyMeasurable
    · by_cases hz : z ∈ D
      · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_pow, abs_mul, abs_of_nonneg (norm_nonneg _)]
        have a : |φ p.1 z - φ p.2 z| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hM p.1 z, hM p.2 z])
        have := (dist_two hz).2.le
        gcongr
      · rw [indicator_of_notMem hz, hz0 _ z hz, hz0 _ z hz]; simp
    · exact (integrable_indicator_iff isOpen_ball.measurableSet).2 (integrableOn_const (by exact measure_ball_lt_top.ne))
    · obtain ⟨a, ha⟩ := hev z
      refine tendsto_const_nhds.congr' ?_
      rw [← prod_atTop_atTop_eq]
      filter_upwards [ha.prod_mk ha] with p hp
      rw [hp.1, hp.2]; simp
  set v : ℕ → N22_1Fin.HE dWin := fun n => rz dWin (pl (φ n)) with hv
  have h2 : Tendsto (fun p : ℕ × ℕ => ‖v p.1 - v p.2‖ ^ 2) atTop (𝓝 0) := by
    rw [integral_zero] at h1
    have h3 := h1.const_mul ((2 * π) ^ 3)
    rw [mul_zero] at h3
    refine squeeze_zero (fun p => sq_nonneg _) (fun p => ?_) h3
    rw [hv]
    simp only
    rw [← rz_sub disk_anch disk_ne, ← gc_self disk_anch]
    refine disk_energy _ ((closure_minimal (fun z hz => ?_) ((isClosed_tsupport (φ p.1)).union (isClosed_tsupport (φ p.2)))).trans
      (union_subset (hs p.1) (hs p.2)))
    by_contra h
    rw [mem_union, not_or] at h
    refine hz ?_
    change φ p.1 z - φ p.2 z = 0
    rw [image_eq_zero_of_notMem_tsupport h.1, image_eq_zero_of_notMem_tsupport h.2, sub_zero]
  have h4 : CauchySeq v := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h5 := (Real.continuous_sqrt.tendsto 0).comp h2
    rw [Real.sqrt_zero] at h5
    refine h5.congr fun p => ?_
    rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete h4
  refine ⟨inner ℝ u u, ?_⟩
  have h6 : Tendsto (fun p : ℕ × ℕ => inner ℝ (v p.1) (v p.2)) atTop (𝓝 (inner ℝ u u)) := by
    rw [← prod_atTop_atTop_eq]
    exact (hu.comp tendsto_fst).inner (hu.comp tendsto_snd)
  refine h6.congr fun p => ?_
  rw [← dWin_D]
  exact (gc_eq disk_anch (pl (φ p.1)) (pl (φ p.2))).symm

/-- The energies of the tests of the layer converge. -/
theorem Good.tst_cauchy {r R w w' ε : ℝ} (H : Good r R w w' ε) (c : ℝ) :
    ∃ a : ℝ, Tendsto (fun p : ℕ × ℕ => greenCov D (H.tst c p.1) (H.tst c p.2)) atTop (𝓝 a) := by
  have hk : Continuous fun z : ℂ => Real.exp z.im ^ 2 * (c * lay r w w' z) := by
    have := (lay_smooth (w := w) (w' := w') H.pos).continuous
    fun_prop
  obtain ⟨M, hM⟩ := (seg_compact r w w').exists_bound_of_continuousOn hk.continuousOn
  refine cauchy_of_bounded (M := max M 0) _ (fun n z => ?_) fun z => ?_
  · by_cases hz : z ∈ E '' strip w
    · obtain ⟨y, hy, rfl⟩ := hz
      rw [H.tst_val c n hy]
      by_cases hs : y ∈ seg r w w'
      · have h1 : Real.exp y.im ^ 2 * lcut r w w' c n y = cutH n y * (Real.exp y.im ^ 2 * (c * lay r w w' y)) := by rw [lcut]; ring
        rw [h1, abs_mul]
        exact ((mul_le_of_le_one_left (abs_nonneg _) (cutH_abs n y)).trans (hM y hs)).trans (le_max_left _ _)
      · rw [lcut, lay_zero H.pos hs, mul_zero, mul_zero, abs_zero]; exact le_max_right _ _
    · rw [H.tst_out c n hz, abs_zero]; exact le_max_right _ _
  · by_cases hz : z ∈ E '' strip w
    · obtain ⟨y, hy, rfl⟩ := hz
      refine ⟨Real.exp y.im ^ 2 * (c * lay r w w' y), ?_⟩
      filter_upwards [cutH_ev (mem_strip.1 hy).1] with n hn
      rw [H.tst_val c n hy, lcut, hn, mul_one]
    · exact ⟨0, .of_forall fun n => H.tst_out c n hz⟩

end IGBlueprint.Lib.N79_1Foy
