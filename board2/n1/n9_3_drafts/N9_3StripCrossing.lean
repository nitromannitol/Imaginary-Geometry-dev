import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N17_2Chart
import QuantumZipper.Proofs.Analysis.Pushforward

/-!
# Node 9.3, Module 1: Conformal Strip Crossing Bound (`N9_3StripCrossing`)

Proves the universal strip-crossing bound (`IG.tex` lines 3696–3724):
for any `ordinary k`, upper bound `0 ≤ B`, ready word `w` with protected inner side
`s_in` (`avoid k ≤ w.cum s_in z`) and opposite side bounded above (`w.cum s_in.opp z ≤ B`),
any Jordan strip chart `StripChart f (onSphere U) a b` with `points U ⊆ H`, and any point
`x ∉ points U` whose radius-`r` disk misses the closed opposite bank `f '' closure s_in.opp.physicalRay`,
for every `0 < v < r / 4`:
`(chordal k w).real {c | ((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty} ≤ K₀ * (v / r) ^ c₀`.

Imports ONLY `S09`-free strict modules (`N10_1MarkedTail`, `N10_2Ext`, `N15_3Mirror`, `N17_2Chart`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3StripCrossing

open IGBlueprint

/-! ### 1. Explicit `C¹` Cubic Hermite Cutoff -/

/-- Explicit `C¹` transition function: `1` on `(-∞, 0]`, `0` on `[1, ∞)`, cubic Hermite on `[0, 1]`. -/
def hermiteCut (u : ℝ) : ℝ :=
  if u ≤ 0 then 1 else if 1 ≤ u then 0 else 1 - 3 * u ^ 2 + 2 * u ^ 3

/-- Exact derivative of `hermiteCut`. -/
def hermiteCutDeriv (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 0 else -6 * u * (1 - u)

theorem hermiteCut_eq_one {u : ℝ} (hu : u ≤ 0) : hermiteCut u = 1 := if_pos hu

theorem hermiteCut_eq_zero {u : ℝ} (hu : 1 ≤ u) : hermiteCut u = 0 := by
  unfold hermiteCut; rw [if_neg (by linarith), if_pos hu]

theorem hermiteCut_nonneg (u : ℝ) : 0 ≤ hermiteCut u := by
  unfold hermiteCut; split_ifs with h1 h2
  · norm_num
  · norm_num
  · push_neg at h1 h2
    have : 1 - 3 * u ^ 2 + 2 * u ^ 3 = (1 - u) ^ 2 * (1 + 2 * u) := by ring
    rw [this]; positivity

theorem hermiteCut_le_one (u : ℝ) : hermiteCut u ≤ 1 := by
  unfold hermiteCut; split_ifs with h1 h2
  · norm_num
  · norm_num
  · push_neg at h1 h2
    have : 1 - (1 - 3 * u ^ 2 + 2 * u ^ 3) = u ^ 2 * (3 - 2 * u) := by ring
    nlinarith [sq_nonneg u]

theorem abs_hermiteCutDeriv_le (u : ℝ) : |hermiteCutDeriv u| ≤ 3 / 2 := by
  unfold hermiteCutDeriv; split_ifs with h1 h2
  · norm_num
  · norm_num
  · push_neg at h1 h2
    rw [abs_of_nonpos (by nlinarith)]
    nlinarith [sq_nonneg (u - 1 / 2)]

theorem continuous_hermiteCutDeriv : Continuous hermiteCutDeriv := by
  have h1 : Continuous fun u : ℝ => if 1 ≤ u then (0 : ℝ) else -6 * u * (1 - u) := by
    refine Continuous.if (fun a ha => ?_) continuous_const
      ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))
    have ha1 : a = 1 := le_antisymm (by simpa [frontier_Ici] using ha |>.ge) (by simpa [frontier_Ici] using ha |>.le)
    simp [ha1]
  refine Continuous.if (fun a ha => ?_) continuous_const h1
  have ha0 : a = 0 := by
    have hfr : frontier {x : ℝ | x ≤ 0} = {0} := by
      change frontier (Iic (0 : ℝ)) = {0}; exact frontier_Iic
    simpa [hfr] using ha
  simp [ha0]

theorem hasDerivAt_hermiteCut (u : ℝ) : HasDerivAt hermiteCut (hermiteCutDeriv u) u := by
  have hpoly : ∀ x : ℝ, HasDerivAt (fun t : ℝ => 1 - 3 * t ^ 2 + 2 * t ^ 3) (-6 * x * (1 - x)) x := fun x => by
    have h1 := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul 3)).add
      ((hasDerivAt_pow 3 x).const_mul 2)
    convert h1 using 1; ring
  rcases lt_trichotomy u 0 with hu | rfl | hu0
  · have hev : hermiteCut =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hu] with t ht; exact hermiteCut_eq_one ht.le
    simpa [hermiteCutDeriv, hu.le] using (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_hasDerivWithinAt]
    have hL : HasDerivWithinAt hermiteCut 0 (Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (1 : ℝ)).congr (fun t ht => hermiteCut_eq_one ht)
        (hermiteCut_eq_one le_rfl)
    have hR : HasDerivWithinAt hermiteCut 0 (Ici 0) 0 := by
      have hp : HasDerivWithinAt (fun t : ℝ => 1 - 3 * t ^ 2 + 2 * t ^ 3) 0 (Ici 0) 0 := by
        simpa using (hpoly 0).hasDerivWithinAt
      refine hp.congr_of_eventuallyEq_of_mem ?_ left_mem_Ici
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin] with t ht1 ht0
      unfold hermiteCut
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · norm_num
      · rw [if_neg (not_le.2 ht0'), if_neg (not_le.2 ht1)]
    simpa [hermiteCutDeriv] using ⟨hL, hR⟩
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · have hev : hermiteCut =ᶠ[𝓝 u] fun t => 1 - 3 * t ^ 2 + 2 * t ^ 3 := by
        filter_upwards [Ioo_mem_nhds hu0 hu1] with t ht
        unfold hermiteCut; rw [if_neg (not_le.2 ht.1), if_neg (not_le.2 ht.2)]
      have hderiv : hermiteCutDeriv u = -6 * u * (1 - u) := by
        unfold hermiteCutDeriv; rw [if_neg (not_le.2 hu0), if_neg (not_le.2 hu1)]
      rw [hderiv]; exact (hpoly u).congr_of_eventuallyEq hev
    · rw [hasDerivAt_iff_hasDerivWithinAt]
      have hR : HasDerivWithinAt hermiteCut 0 (Ici 1) 1 := by
        refine (hasDerivWithinAt_const (1 : ℝ) (Ici (1 : ℝ)) (0 : ℝ)).congr
          (fun t ht => hermiteCut_eq_zero ht) (hermiteCut_eq_zero le_rfl)
      have hL : HasDerivWithinAt hermiteCut 0 (Iic 1) 1 := by
        have hp : HasDerivWithinAt (fun t : ℝ => 1 - 3 * t ^ 2 + 2 * t ^ 3) 0 (Iic 1) 1 := by
          simpa using (hpoly 1).hasDerivWithinAt
        refine hp.congr_of_eventuallyEq_of_mem ?_ right_mem_Iic
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with t ht0 ht1
        unfold hermiteCut
        rcases eq_or_lt_of_le ht1 with rfl | ht1'
        · norm_num
        · rw [if_neg (not_le.2 ht0), if_neg (not_le.2 ht1')]
      simpa [hermiteCutDeriv] using ⟨hL, hR⟩
    · have hev : hermiteCut =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hu1] with t ht; exact hermiteCut_eq_zero ht.le
      have hderiv : hermiteCutDeriv u = 0 := by
        unfold hermiteCutDeriv; rw [if_neg (by linarith), if_pos hu1.le]
      rw [hderiv]; exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

theorem contDiff_hermiteCut : ContDiff ℝ 1 hermiteCut := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u => (hasDerivAt_hermiteCut u).differentiableAt, ?_⟩
  have hEq : deriv hermiteCut = hermiteCutDeriv := funext fun u => (hasDerivAt_hermiteCut u).deriv
  rw [hEq]; exact continuous_hermiteCutDeriv

/-! ### 2. Radial `C¹` Logarithmic Cutoff and Exact Annulus Energy -/

/-- Radial `C¹` logarithmic cutoff: `1` on `closedBall x (2*v)`, `0` outside `ball x (3*r/4)`. -/
def logCutoff (x : ℂ) (v r : ℝ) (w : ℂ) : ℝ :=
  if w = x then 1
  else hermiteCut ((Real.log ‖w - x‖ - Real.log (2 * v)) / Real.log (3 * r / (8 * v)))

theorem logRatio_pos {v r : ℝ} (hv : 0 < v) (hvr : 4 * v < r) :
    0 < Real.log (3 * r / (8 * v)) := by
  refine Real.log_pos ?_
  rw [one_lt_div (by positivity)]
  linarith

theorem logCutoff_eq_one_of_le {x : ℂ} {v r : ℝ} (hv : 0 < v) (hvr : 4 * v < r)
    {w : ℂ} (hw : ‖w - x‖ ≤ 2 * v) : logCutoff x v r w = 1 := by
  unfold logCutoff
  split_ifs with hwx
  · rfl
  · refine hermiteCut_eq_one ?_
    refine div_nonpos_of_nonpos_of_nonneg ?_ (logRatio_pos hv hvr).le
    have hn : 0 < ‖w - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hwx)
    linarith [Real.log_le_log hn hw]

theorem logCutoff_eq_zero_of_ge {x : ℂ} {v r : ℝ} (hv : 0 < v) (hvr : 4 * v < r)
    {w : ℂ} (hw : 3 * r / 4 ≤ ‖w - x‖) : logCutoff x v r w = 0 := by
  have hwx : w ≠ x := by
    intro h; rw [h, sub_self, norm_zero] at hw; linarith
  unfold logCutoff; rw [if_neg hwx]
  refine hermiteCut_eq_zero ?_
  rw [one_le_div (logRatio_pos hv hvr)]
  have h1 : Real.log (3 * r / (8 * v)) = Real.log (3 * r / 4) - Real.log (2 * v) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp; ring
  rw [h1]
  linarith [Real.log_le_log (by positivity : 0 < 3 * r / 4) hw]

/-- `fderiv ℝ (fun w => Real.log ‖w - x‖) w u = inner ℝ (w - x) u / ‖w - x‖ ^ 2` for `w ≠ x`. -/
theorem hasFDerivAt_log_norm_sub {x w : ℂ} (hwx : w ≠ x) :
    HasFDerivAt (fun z : ℂ => Real.log ‖z - x‖)
      ((‖w - x‖ ^ 2)⁻¹ • (innerSL ℝ (w - x))) w := by
  have hne : w - x ≠ 0 := sub_ne_zero.2 hwx
  have hpos : 0 < ‖w - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne)
  have hsq : HasFDerivAt (fun z : ℂ => ‖z - x‖ ^ 2) ((2 : ℝ) • innerSL ℝ (w - x)) w := by
    have h1 := ((hasFDerivAt_id w).sub_const x).norm_sq
    simpa [ContinuousLinearMap.smul_apply] using h1
  have hlog : HasFDerivAt (fun z : ℂ => (1 / 2 : ℝ) * Real.log (‖z - x‖ ^ 2))
      ((1 / 2 : ℝ) • ((‖w - x‖ ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ (w - x)))) w :=
    (hsq.log hpos.ne').const_mul (1 / 2 : ℝ)
  have hcongr : (fun z : ℂ => Real.log ‖z - x‖) =ᶠ[𝓝 w]
      fun z : ℂ => (1 / 2 : ℝ) * Real.log (‖z - x‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hwx] with z hz
    rw [Real.log_pow]; ring
  refine (hlog.congr_of_eventuallyEq hcongr).congr_fderiv ?_
  ext u; simp [smul_smul]; ring

theorem contDiff_logCutoff {x : ℂ} {v r : ℝ} (hv : 0 < v) (hvr : 4 * v < r) :
    ContDiff ℝ 1 (logCutoff x v r) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : ‖w - x‖ < 2 * v
  · have hev : logCutoff x v r =ᶠ[𝓝 w] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show w ∈ Metric.ball x (2 * v) by
        rwa [Metric.mem_ball, dist_eq_norm])] with z hz
      exact logCutoff_eq_one_of_le hv hvr (le_of_lt (by rwa [Metric.mem_ball, dist_eq_norm] at hz))
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hwx : w ≠ x := by intro h; apply hw; rw [h, sub_self, norm_zero]; positivity
    have hev : logCutoff x v r =ᶠ[𝓝 w]
        fun z => hermiteCut ((Real.log ‖z - x‖ - Real.log (2 * v)) / Real.log (3 * r / (8 * v))) := by
      filter_upwards [isOpen_ne.mem_nhds hwx] with z hz
      unfold logCutoff; rw [if_neg hz]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hlog_cd : ContDiffAt ℝ 1 (fun z : ℂ => Real.log ‖z - x‖) w := by
      have hcongr : (fun z : ℂ => Real.log ‖z - x‖) =ᶠ[𝓝 w]
          fun z : ℂ => (1 / 2 : ℝ) * Real.log (‖z - x‖ ^ 2) := by
        filter_upwards [isOpen_ne.mem_nhds hwx] with z hz
        rw [Real.log_pow]; ring
      refine ContDiffAt.congr_of_eventuallyEq ?_ hcongr
      have hns : ContDiffAt ℝ 1 (fun z : ℂ => ‖z - x‖ ^ 2) w :=
        (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
      exact contDiffAt_const.mul (hns.log (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hwx))).ne')
    exact (contDiff_hermiteCut.contDiffAt).comp w
      ((hlog_cd.sub contDiffAt_const).div_const _)

/-- Exact energy density bound for `logCutoff x v r`. -/
theorem grad_sq_logCutoff_le {x : ℂ} {v r : ℝ} (hv : 0 < v) (hvr : 4 * v < r) (w : ℂ) :
    (fderiv ℝ (logCutoff x v r) w 1) ^ 2 + (fderiv ℝ (logCutoff x v r) w Complex.I) ^ 2 ≤
      if 2 * v < ‖w - x‖ ∧ ‖w - x‖ < 3 * r / 4 then
        (9 / 4) / (Real.log (3 * r / (8 * v)) ^ 2 * ‖w - x‖ ^ 2)
      else 0 := by
  by_cases h1 : ‖w - x‖ < 2 * v
  · have hzero : fderiv ℝ (logCutoff x v r) w = 0 := by
      have hev : logCutoff x v r =ᶠ[𝓝 w] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (show w ∈ Metric.ball x (2 * v) by
          rwa [Metric.mem_ball, dist_eq_norm])] with z hz
        exact logCutoff_eq_one_of_le hv hvr (le_of_lt (by rwa [Metric.mem_ball, dist_eq_norm] at hz))
      rw [hev.fderiv_eq, fderiv_const]; rfl
    rw [hzero, if_neg (fun h => not_lt.2 h1.le h.1)]; simp
  · by_cases h2 : 3 * r / 4 < ‖w - x‖
    · have hzero : fderiv ℝ (logCutoff x v r) w = 0 := by
        have hev : logCutoff x v r =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
          filter_upwards [(Metric.isClosed_closedBall (x := x) (ε := 3 * r / 4)).isOpen_compl.mem_nhds
            (show w ∉ Metric.closedBall x (3 * r / 4) by
              rw [Metric.mem_closedBall, dist_eq_norm]; linarith)] with z hz
          exact logCutoff_eq_zero_of_ge hv hvr (le_of_lt (by rw [Metric.mem_closedBall, dist_eq_norm] at hz; linarith))
        rw [hev.fderiv_eq, fderiv_const]; rfl
      rw [hzero, if_neg (fun h => not_lt.2 h2.le h.2)]; simp
    · push_neg at h1 h2
      have hwx : w ≠ x := by intro h; rw [h, sub_self, norm_zero] at h1; linarith
      let L₀ := Real.log (3 * r / (8 * v))
      have hL₀ : 0 < L₀ := logRatio_pos hv hvr
      let u := (Real.log ‖w - x‖ - Real.log (2 * v)) / L₀
      have hinner_f : HasFDerivAt (fun z : ℂ => (Real.log ‖z - x‖ - Real.log (2 * v)) / L₀)
          ((L₀⁻¹ * (‖w - x‖ ^ 2)⁻¹) • innerSL ℝ (w - x)) w := by
        have h := ((hasFDerivAt_log_norm_sub hwx).sub_const (Real.log (2 * v))).div_const L₀
        refine h.congr_fderiv ?_
        ext z; simp [smul_smul]; ring
      have hev : logCutoff x v r =ᶠ[𝓝 w]
          fun z => hermiteCut ((Real.log ‖z - x‖ - Real.log (2 * v)) / L₀) := by
        filter_upwards [isOpen_ne.mem_nhds hwx] with z hz
        unfold logCutoff; rw [if_neg hz]
      have hfd := ((hasDerivAt_hermiteCut u).comp_hasFDerivAt w hinner_f).congr_of_eventuallyEq hev
      rw [hfd.fderiv]
      have hcalc : ∀ c : ℝ,
          (c * inner ℝ (w - x) 1) ^ 2 + (c * inner ℝ (w - x) Complex.I) ^ 2 = c ^ 2 * ‖w - x‖ ^ 2 := fun c => by
        have hre : inner ℝ (w - x) (1 : ℂ) = (w - x).re := by simp [Complex.inner]
        have him : inner ℝ (w - x) Complex.I = (w - x).im := by simp [Complex.inner]
        rw [hre, him]
        have hn : ‖w - x‖ ^ 2 = (w - x).re ^ 2 + (w - x).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [hn]; ring
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, innerSL_apply, smul_eq_mul]
      have hrew : (hermiteCutDeriv u * (L₀⁻¹ * (‖w - x‖ ^ 2)⁻¹ * inner ℝ (w - x) 1)) ^ 2 +
          (hermiteCutDeriv u * (L₀⁻¹ * (‖w - x‖ ^ 2)⁻¹ * inner ℝ (w - x) Complex.I)) ^ 2 =
          (hermiteCutDeriv u * (L₀⁻¹ * (‖w - x‖ ^ 2)⁻¹)) ^ 2 * ‖w - x‖ ^ 2 := by
        have := hcalc (hermiteCutDeriv u * (L₀⁻¹ * (‖w - x‖ ^ 2)⁻¹))
        simpa [mul_assoc] using this
      rw [hrew]
      by_cases hbd : 2 * v < ‖w - x‖ ∧ ‖w - x‖ < 3 * r / 4
      · rw [if_pos hbd]
        have hn_pos : 0 < ‖w - x‖ := by linarith
        have hhd : hermiteCutDeriv u ^ 2 ≤ 9 / 4 := by
          have := sq_le_sq.2 (show |hermiteCutDeriv u| ≤ |((3 / 2 : ℝ))| by
            rw [abs_of_pos (by norm_num)]; exact abs_hermiteCutDeriv_le u)
          linarith
        have heq : (hermiteCutDeriv u * (L₀⁻¹ * (‖w - x‖ ^ 2)⁻¹)) ^ 2 * ‖w - x‖ ^ 2 =
            hermiteCutDeriv u ^ 2 / (L₀ ^ 2 * ‖w - x‖ ^ 2) := by
          field_simp [hL₀.ne', hn_pos.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right hhd (by positivity)
      · rw [if_neg hbd]
        -- Boundary case `‖w - x‖ = 2*v` or `‖w - x‖ = 3*r/4`: `u = 0` or `u = 1`, so `hermiteCutDeriv u = 0`!
        have hu01 : u ≤ 0 ∨ 1 ≤ u := by
          rcases eq_or_lt_of_le h1 with heq | hlt
          · left; simp [u, ← heq]
          · right
            have heq : ‖w - x‖ = 3 * r / 4 := le_antisymm h2 (by by_contra hlt2; exact hbd ⟨hlt, lt_of_le_of_ne h2 hlt2⟩)
            have h1' : Real.log (3 * r / 4) - Real.log (2 * v) = L₀ := by
              dsimp only [L₀]; rw [← Real.log_div (by positivity) (by positivity)]
              congr 1; field_simp; ring
            simp [u, heq, h1', div_self hL₀.ne']
        have hdz : hermiteCutDeriv u = 0 := by
          unfold hermiteCutDeriv
          rcases hu01 with hle | hge
          · rw [if_pos hle]
          · split_ifs <;> rfl
        rw [hdz]; simp

/-- Total Dirichlet energy of `logCutoff x v r` on `ℂ` is at most `(9 * π / 2) / log(3*r/(8*v))`. -/
theorem integral_energy_logCutoff_le {x : ℂ} {v r : ℝ} (hv : 0 < v) (hvr : 4 * v < r) :
    Integrable (fun w => (fderiv ℝ (logCutoff x v r) w 1) ^ 2 +
        (fderiv ℝ (logCutoff x v r) w Complex.I) ^ 2) ∧
    (∫ w, ((fderiv ℝ (logCutoff x v r) w 1) ^ 2 +
        (fderiv ℝ (logCutoff x v r) w Complex.I) ^ 2)) ≤
      (9 * π / 2) / Real.log (3 * r / (8 * v)) := by
  let E := fun w : ℂ => (fderiv ℝ (logCutoff x v r) w 1) ^ 2 +
    (fderiv ℝ (logCutoff x v r) w Complex.I) ^ 2
  have hEc : Continuous E := by
    have hfd := (contDiff_logCutoff (x := x) hv hvr).continuous_fderiv one_ne_zero
    exact ((hfd.clm_apply continuous_const).pow 2).add ((hfd.clm_apply continuous_const).pow 2)
  have hEsupp : HasCompactSupport E := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (3 * r / 4)) ?_
    intro w hw
    by_contra hnot
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
    have hbd := grad_sq_logCutoff_le hv hvr w
    rw [if_neg (fun h => not_lt.2 hnot.le h.2)] at hbd
    have h0 : E w = 0 := le_antisymm hbd (add_nonneg (sq_nonneg _) (sq_nonneg _))
    exact hw h0
  have hEint : Integrable E := hEc.integrable_of_hasCompactSupport hEsupp
  refine ⟨hEint, ?_⟩
  let A : Set ℂ := {w : ℂ | 2 * v < ‖w - x‖ ∧ ‖w - x‖ < 3 * r / 4}
  let L₀ := Real.log (3 * r / (8 * v))
  have hL₀ : 0 < L₀ := logRatio_pos hv hvr
  let G : ℂ → ℝ := A.indicator (fun w => (9 / 4) / (L₀ ^ 2 * ‖w - x‖ ^ 2))
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_const (continuous_id.sub continuous_const).norm.measurable).inter
      (measurableSet_lt (continuous_id.sub continuous_const).norm.measurable measurable_const)
  have hG_int_eval : Integrable G ∧ ∫ w, G w = (9 * π / 2) / L₀ := by
    -- Compute via translation + polar coordinates `Complex.integral_comp_polarCoord_symm`
    let A₀ : Set ℂ := {w : ℂ | 2 * v < ‖w‖ ∧ ‖w‖ < 3 * r / 4}
    let G₀ : ℂ → ℝ := A₀.indicator (fun w => (9 / 4) / (L₀ ^ 2 * ‖w‖ ^ 2))
    have hG_shift : ∀ w : ℂ, G (x + w) = G₀ w := fun w => by
      simp [G, G₀, A, A₀, Set.indicator]
    have hG₀_int : Integrable G₀ := by
      have hA₀m : MeasurableSet A₀ :=
        (measurableSet_lt measurable_const continuous_norm.measurable).inter
          (measurableSet_lt continuous_norm.measurable measurable_const)
      have hbdd : ∀ w ∈ A₀, ‖(9 / 4) / (L₀ ^ 2 * ‖w‖ ^ 2)‖ ≤ (9 / 4) / (L₀ ^ 2 * (2 * v) ^ 2) := fun w hw => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hw.1, norm_nonneg w]) hw.1.le) (sq_nonneg _))
      have hmeas : AEStronglyMeasurable G₀ volume :=
        ((continuous_const.div (continuous_const.mul (continuous_norm.pow 2)) (fun _ => by positivity)).aestronglyMeasurable
          |>.indicator hA₀m)
      -- Simpler: bound `G₀` by a constant on bounded `closedBall 0 (3*r/4)`
      have hsub : A₀ ⊆ Metric.closedBall (0 : ℂ) (3 * r / 4) := fun w hw => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hw.2.le
      refine Integrable.mono' (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet |>.2
        (integrableOn_const (C := (9 / 4) / (L₀ ^ 2 * (2 * v) ^ 2)) (hs := measure_closedBall_lt_top.ne)))
        (((Measurable.div measurable_const (measurable_const.mul (continuous_norm.measurable.pow_const 2))).indicator hA₀m).aestronglyMeasurable)
        (Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ A₀
      · simp only [G₀, Set.indicator_of_mem hw, Set.indicator_of_mem (hsub hw)]
        exact hbdd w hw
      · simp only [G₀, Set.indicator_of_notMem hw, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by positivity) w
    have hG_int : Integrable G := by
      have := hG₀_int.comp_add_left (-x)
      exact this.congr (Eventually.of_forall fun w => by rw [← hG_shift (w + -x)]; simp [add_comm])
    refine ⟨hG_int, ?_⟩
    have htr : ∫ w, G w = ∫ w, G₀ w := by
      rw [← integral_add_left_eq_self G x]
      exact integral_congr_ae (Eventually.of_forall hG_shift)
    rw [htr, ← Complex.integral_comp_polarCoord_symm G₀, Complex.polarCoord_target,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    -- Evaluate `∫ p in Ioi 0 ×ˢ Ioo (-π) π, p.1 • G₀ (polarCoord.symm p)`
    let f_rad : ℝ → ℝ := (Ioo (2 * v) (3 * r / 4)).indicator (fun ρ => (9 / 4) / (L₀ ^ 2 * ρ))
    have hprod_eq : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        p.1 • G₀ (Complex.polarCoord.symm p) = f_rad p.1 * (1 : ℝ) := fun ⟨ρ, θ⟩ ⟨hρ, _⟩ => by
      have hnorm : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hρ]
      simp only [smul_eq_mul, mul_one, G₀, A₀, f_rad, Set.indicator, mem_setOf_eq, mem_Ioo, hnorm]
      split_ifs with h
      · field_simp [hρ.ne', hL₀.ne']
      · ring
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hprod_eq,
      setIntegral_prod_mul (f := f_rad) (g := fun _ : ℝ => (1 : ℝ))]
    have hθ : ∫ _ in Ioo (-π) π, (1 : ℝ) = 2 * π := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
    have hρ : ∫ ρ in Ioi (0 : ℝ), f_rad ρ = (9 / 4) / L₀ := by
      have hsub : Ioo (2 * v) (3 * r / 4) ⊆ Ioi (0 : ℝ) := fun ρ hρ => lt_trans (by positivity) hρ.1
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 hsub,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : 2 * v ≤ 3 * r / 4)]
      have hrew : (fun ρ : ℝ => (9 / 4) / (L₀ ^ 2 * ρ)) = fun ρ => ((9 / 4) / L₀ ^ 2) * ρ⁻¹ := by
        funext ρ; ring
      rw [hrew, intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by positivity : 0 < 2 * v) (by positivity : 0 < 3 * r / 4)]
      have hlog_eq : Real.log ((3 * r / 4) / (2 * v)) = L₀ := by
        dsimp only [L₀]; congr 1; field_simp; ring
      rw [hlog_eq]; field_simp [hL₀.ne']
    rw [hρ, hθ]; ring
  calc ∫ w, E w ≤ ∫ w, G w := by
        refine integral_mono hEint hG_int_eval.1 fun w => ?_
        have h := grad_sq_logCutoff_le hv hvr w
        simpa only [E, G, A, Set.indicator, mem_setOf_eq] using h
    _ = (9 * π / 2) / L₀ := hG_int_eval.2

/-! ### 3. `WeakPartial` on `SWin` for `C¹` Functions on `Sopen` -/

/-- Any `F : ℂ → ℝ` that is `C¹` on `Sopen` with `L²` partial derivative along `v` has that
partial derivative as its `WeakPartial` on `SWin`. -/
theorem weakPartial_of_contDiffOn_Sopen {F : ℂ → ℝ} (hF : ContDiffOn ℝ 1 F Sopen)
    {v : ℂ} (hL2 : IntegrableOn (fun z => (fderiv ℝ F z v) ^ 2) Sopen) :
    WeakPartial SWin F (fun z => fderiv ℝ F z v) v := by
  refine ⟨hL2, fun ψ => ?_⟩
  -- `tsupport ψ` is compact inside `Sopen = {z | 0 < z.im ∧ z.im < π}`
  have hK_comp : IsCompact (tsupport (ψ : ℂ → ℝ)) := ψ.hasCompactSupport
  have hK_sub : tsupport (ψ : ℂ → ℝ) ⊆ Sopen := ψ.tsupport_subset
  by_cases hne : (tsupport (ψ : ℂ → ℝ)).Nonempty
  · -- Find `M ≥ 1` and `δ ∈ (0, π / 4)` so `tsupport ψ ⊆ [-M, M] × [δ, π - δ]`
    obtain ⟨z_min, hz_min, hmin⟩ := hK_comp.exists_isMinOn hne continuous_im.continuousOn
    obtain ⟨z_max, hz_max, hmax⟩ := hK_comp.exists_isMaxOn hne continuous_im.continuousOn
    obtain ⟨z_re, hz_re, hre⟩ := hK_comp.exists_isMaxOn hne (continuous_abs.comp continuous_re).continuousOn
    let δ : ℝ := min (min z_min.im (π - z_max.im)) (π / 4)
    have hδ : 0 < δ := lt_min (lt_min (hK_sub hz_min).1 (sub_pos.2 (hK_sub hz_max).2)) (by linarith [Real.pi_pos])
    let M : ℝ := max |z_re.re| 1
    have hM : 1 ≤ M := le_max_right _ _
    -- Build explicit `C¹` product cutoff `η`:
    -- `η = 1` on `[-(M+1/2), M+1/2] × [δ/2, π - δ/2]` (an open neighborhood of `tsupport ψ ⊆ [-M, M] × [δ, π - δ]`),
    -- `η = 0` outside `[-(M+1), M+1] × [δ/4, π - δ/4] ⊂ Sopen`!
    let η : ℂ → ℝ := fun z =>
      hermiteCut ((δ / 2 - z.im) / (δ / 4)) *
      hermiteCut ((z.im - (π - δ / 2)) / (δ / 4)) *
      hermiteCut ((z.re - (M + 1 / 2)) / (1 / 2)) *
      hermiteCut ((-z.re - (M + 1 / 2)) / (1 / 2))
    have hη_cd : ContDiff ℝ 1 η := by
      have h1 : ContDiff ℝ 1 (fun z : ℂ => hermiteCut ((δ / 2 - z.im) / (δ / 4))) :=
        contDiff_hermiteCut.comp ((contDiff_const.sub Complex.imCLM.contDiff).div_const _)
      have h2 : ContDiff ℝ 1 (fun z : ℂ => hermiteCut ((z.im - (π - δ / 2)) / (δ / 4))) :=
        contDiff_hermiteCut.comp ((Complex.imCLM.contDiff.sub contDiff_const).div_const _)
      have h3 : ContDiff ℝ 1 (fun z : ℂ => hermiteCut ((z.re - (M + 1 / 2)) / (1 / 2))) :=
        contDiff_hermiteCut.comp ((Complex.reCLM.contDiff.sub contDiff_const).div_const _)
      have h4 : ContDiff ℝ 1 (fun z : ℂ => hermiteCut ((-z.re - (M + 1 / 2)) / (1 / 2))) :=
        contDiff_hermiteCut.comp ((Complex.reCLM.contDiff.neg.sub contDiff_const).div_const _)
      exact ((h1.mul h2).mul h3).mul h4
    have hη_one : ∀ z : ℂ, |z.re| ≤ M + 1 / 2 → δ / 2 ≤ z.im → z.im ≤ π - δ / 2 → η z = 1 :=
      fun z hzre hlo hhi => by
        have hre' := abs_le.1 hzre
        simp only [η,
          hermiteCut_eq_one (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),
          mul_one]
    have hη_zero : ∀ z : ℂ, (z.im ≤ δ / 4 ∨ π - δ / 4 ≤ z.im ∨ M + 1 ≤ |z.re|) → η z = 0 :=
      fun z hz => by
        simp only [η]
        rcases hz with h1 | h2 | h3
        · rw [hermiteCut_eq_zero (by rw [one_le_div (by positivity)]; linarith)]; ring
        · rw [hermiteCut_eq_zero (by rw [one_le_div (by positivity)]; linarith)]; ring
        · rcases le_abs.1 h3 with h3a | h3b
          · rw [hermiteCut_eq_zero (by rw [one_le_div (by norm_num)]; linarith)]; ring
          · rw [hermiteCut_eq_zero (by rw [one_le_div (by norm_num)]; linarith)]; ring
    -- Global `C¹` compactly supported function `G z := if z ∈ Sopen then η z * F z else 0`
    let G : ℂ → ℝ := fun z => if z ∈ Sopen then η z * F z else 0
    have hSopen : IsOpen Sopen :=
      (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
    have hG_cd : ContDiff ℝ 1 G := by
      rw [contDiff_iff_contDiffAt]; intro z
      by_cases hz : z ∈ Sopen
      · have hev : G =ᶠ[𝓝 z] fun w => η w * F w := by
          filter_upwards [hSopen.mem_nhds hz] with w hw; exact if_pos hw
        exact (hη_cd.contDiffAt.mul (hF.contDiffAt (hSopen.mem_nhds hz))).congr_of_eventuallyEq hev
      · have hnot : z.im ≤ 0 ∨ π ≤ z.im := by
          simp only [Sopen, mem_setOf_eq, not_and_or, not_lt] at hz; exact hz
        let U_out : Set ℂ := {w : ℂ | w.im < δ / 4} ∪ {w : ℂ | π - δ / 4 < w.im}
        have hUo : IsOpen U_out := (isOpen_lt continuous_im continuous_const).union
          (isOpen_lt continuous_const continuous_im)
        have hzU : z ∈ U_out := by
          rcases hnot with h1 | h2
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        have hev : G =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [hUo.mem_nhds hzU] with w hw
          dsimp only [G]; split_ifs
          · rcases hw with h1 | h2
            · rw [hη_zero w (Or.inl h1.le), zero_mul]
            · rw [hη_zero w (Or.inr (Or.inl h2.le)), zero_mul]
          · rfl
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hG_supp : HasCompactSupport G := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (M + 1 + π)) ?_
      intro z hz; by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      by_cases hzs : z ∈ Sopen
      · have hre_gt : M + 1 < |z.re| := by
          have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
          have h2 : |z.im| ≤ π := by rw [abs_of_pos hzs.1]; exact hzs.2.le
          linarith
        exact hz (by simp [G, hzs, hη_zero z (Or.inr (Or.inr hre_gt.le))])
      · exact hz (by simp [G, hzs])
    -- Apply `PlaneCover.weak_of_smooth` to `G` and `ψ` lifted to `Test (⊤ : Window)`
    let ψ_top : Test (⊤ : Window) :=
      ⟨⇑ψ, ψ.contDiff, ψ.hasCompactSupport, by rw [TopologicalSpace.Opens.coe_top]; exact subset_univ _⟩
    have hweak := (PlaneCover.weak_of_smooth hG_cd hG_supp v).2 ψ_top
    -- Open neighborhood `U_in := (-M - 1/2, M + 1/2) × (δ/2, π - δ/2)` of `tsupport ψ` where `G = F`
    let U_in : Set ℂ := {w : ℂ | |w.re| < M + 1 / 2 ∧ δ / 2 < w.im ∧ w.im < π - δ / 2}
    have hUin_open : IsOpen U_in :=
      (isOpen_lt (continuous_abs.comp continuous_re) continuous_const).inter
        ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))
    have hG_eq_Uin : ∀ w ∈ U_in, G w = F w := fun w hw => by
      have hwS : w ∈ Sopen := ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩
      simp [G, hwS, hη_one w hw.1.le hw.2.1.le hw.2.2.le]
    have hK_Uin : tsupport (ψ : ℂ → ℝ) ⊆ U_in := fun z hz => by
      have hre_z : |z.re| ≤ M := (hre hz).trans (le_max_left _ _)
      have hlo_z : δ ≤ z.im := (min_le_left _ _).trans ((min_le_left _ _).trans (hmin hz))
      have hhi_z : z.im ≤ π - δ := by
        have h1 : δ ≤ π - z_max.im := (min_le_left _ _).trans (min_le_right _ _)
        have h2 : z.im ≤ z_max.im := hmax hz
        linarith
      exact ⟨by linarith, by linarith, by linarith⟩
    have hG_eq_near : ∀ z ∈ tsupport (ψ : ℂ → ℝ), G =ᶠ[𝓝 z] F := fun z hz => by
      filter_upwards [hUin_open.mem_nhds (hK_Uin hz)] with w hw; exact hG_eq_Uin w hw
    have hLHS : ∀ z : ℂ, F z * fderiv ℝ (⇑ψ) z v = G z * fderiv ℝ (⇑ψ_top) z v := fun z => by
      by_cases hz : z ∈ tsupport (ψ : ℂ → ℝ)
      · rw [(hG_eq_near z hz).eq_of_nhds]; rfl
      · have hψ0 : (⇑ψ : ℂ → ℝ) =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with w hw
          exact image_eq_zero_of_notMem_tsupport hw
        have hfd0 : fderiv ℝ (⇑ψ) z = 0 := by rw [hψ0.fderiv_eq, fderiv_const]; rfl
        change F z * fderiv ℝ (⇑ψ) z v = G z * fderiv ℝ (⇑ψ) z v
        rw [hfd0]; simp
    have hRHS : ∀ z : ℂ, fderiv ℝ F z v * ψ z = fderiv ℝ G z v * ψ_top z := fun z => by
      by_cases hz : z ∈ tsupport (ψ : ℂ → ℝ)
      · rw [(hG_eq_near z hz).fderiv_eq]; rfl
      · have h0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
        change fderiv ℝ F z v * ψ z = fderiv ℝ G z v * ψ z
        rw [h0, mul_zero, mul_zero]
    simp_rw [hLHS, hRHS]; exact hweak
  · -- `tsupport ψ = ∅` -> `ψ = 0` everywhere -> both integrals are `0`
    have hψ0 : (ψ : ℂ → ℝ) = 0 := by
      ext z; by_contra hne0
      exact hne ⟨z, subset_tsupport _ hne0⟩
    simp [hψ0]

/-! ### 4. Conformal Energy Invariance for Pullbacks into `Sopen` -/

/-- Complex multiplication preserves the Dirichlet energy density up to `‖c‖^2`. -/
theorem grad_sq_comp_mul (L : ℂ →L[ℝ] ℝ) (c : ℂ) :
    (L (c * 1)) ^ 2 + (L (c * Complex.I)) ^ 2 = ‖c‖ ^ 2 * ((L 1) ^ 2 + (L Complex.I) ^ 2) := by
  have h1 : c * 1 = c.re • (1 : ℂ) + c.im • Complex.I := by
    rw [mul_one]; exact Complex.ext (by simp) (by simp)
  have h2 : c * Complex.I = (-c.im) • (1 : ℂ) + c.re • Complex.I :=
    Complex.ext (by simp) (by simp)
  rw [h1, h2, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]
  have hn : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hn]; ring

/-- A relaxed strip map: continuous on `closure half`, agreeing with `localCoord f` on `H`,
and mapping `H` conformally onto `points U ⊆ H` (NO boundary injectivity required, so it
applies directly to pinched slit charts `q.chart ∘ c_j.chart` as well as `StripChart`!). -/
structure OpenStripMap (f : SphereMap) (U : Window) : Prop where
  sub_H : points U ⊆ QuantumZipper.H
  cont : ContinuousOn f (closure half)
  pt_eq : ∀ z ∈ QuantumZipper.H, f (pt z) = pt (localCoord f z)
  conf : SupercriticalConformalCovariance.IsConformalBijection (localCoord f) QuantumZipper.H (points U)

theorem openStripMap_of_stripChart {f : SphereMap} {U : Window} {a b : Sph}
    (hUH : points U ⊆ QuantumZipper.H) (hf : StripChart f (onSphere U) a b) :
    OpenStripMap f U := by
  have hU_np : pole ∉ onSphere U := fun hm => by
    obtain ⟨w, -, hw⟩ := hm; exact OnePoint.coe_ne_infty w hw
  have hconf := N17_2Chart.conformal hU_np hf
  refine ⟨hUH, hf.1.1.2, fun z hz => N17_2Chart.chart_pt hU_np hf hz, ?_⟩
  have heq : {w | pt w ∈ onSphere U} = points U := by
    ext w; constructor
    · rintro ⟨u, hu, huw⟩; rwa [← OnePoint.coe_injective huw] at hu
    · intro hw; exact ⟨w, hw, rfl⟩
  simpa only [heq] using hconf

/-- Pullback of a `C¹` function `φ : ℂ → ℝ` with finite Dirichlet energy by an `OpenStripMap`
`f : closure half → closure (onSphere U)` satisfies `CutoffEnergy SWin (φ ∘ localCoord f ∘ exp) E`. -/
theorem cutoffEnergy_pullback_strip {U : Window} {f : SphereMap}
    (hf : OpenStripMap f U)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφE_int : Integrable fun w => (fderiv ℝ φ w 1) ^ 2 + (fderiv ℝ φ w Complex.I) ^ 2)
    {E : ℝ} (hφE : (∫ w, ((fderiv ℝ φ w 1) ^ 2 + (fderiv ℝ φ w Complex.I) ^ 2)) ≤ E) :
    CutoffEnergy SWin (fun z => φ (value (f (pt (Complex.exp z))))) E := by
  have hconf := hf.conf
  have hSopen : IsOpen Sopen :=
    (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  let Φ : ℂ → ℂ := fun z => localCoord f (Complex.exp z)
  have hexp_H : MapsTo Complex.exp Sopen QuantumZipper.H := fun z hz => by
    show 0 < (Complex.exp z).im
    rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)
  have hexp_inj : InjOn Complex.exp Sopen := fun z₁ h₁ z₂ h₂ heq => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq
    have him : z₁.im = z₂.im + (n : ℝ) * (2 * π) := by
      have := congrArg Complex.im hn; simpa [mul_comm, mul_assoc] using this
    have hn0 : n = 0 := by
      by_contra hne
      rcases Int.lt_or_gt_of_ne hne with hlt | hgt
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        linarith [h₁.1, h₂.2, Real.pi_pos]
      · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
        linarith [h₁.2, h₂.1, Real.pi_pos]
    subst hn0; simpa using hn
  have hΦ_diff : DifferentiableOn ℂ Φ Sopen := fun z hz =>
    (hconf.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hexp_H hz))).comp z
      (Complex.differentiableAt_exp) |>.differentiableWithinAt
  have hΦ_inj : InjOn Φ Sopen := fun z₁ h₁ z₂ h₂ heq =>
    hexp_inj h₁ h₂ (hconf.2.2.1 (hexp_H h₁) (hexp_H h₂) heq)
  have hΦ_maps : MapsTo Φ Sopen (points U) := fun z hz => hconf.2.1 (hexp_H hz)
  let F : ℂ → ℝ := fun z => φ (value (f (pt (Complex.exp z))))
  have hF_eq_Sopen : EqOn F (φ ∘ Φ) Sopen := fun z _ => rfl
  have hF_cd : ContDiffOn ℝ 1 F Sopen := by
    have hΦ_cd : ContDiffOn ℝ 1 Φ Sopen :=
      (hΦ_diff.contDiffOn hSopen).restrict_scalars ℝ |>.of_le (by exact_mod_cast le_top)
    exact (hφ.comp_contDiffOn hΦ_cd).congr hF_eq_Sopen
  -- Pointwise chain rule for `(fderiv F z 1)^2 + (fderiv F z I)^2` on `Sopen`
  have hgrad_pt : ∀ z ∈ Sopen,
      (fderiv ℝ F z 1) ^ 2 + (fderiv ℝ F z Complex.I) ^ 2 =
        |(fderiv ℝ Φ z).det| •
          ((fderiv ℝ φ (Φ z) 1) ^ 2 + (fderiv ℝ φ (Φ z) Complex.I) ^ 2) := fun z hz => by
    have hΦ_da : DifferentiableAt ℂ Φ z := hΦ_diff.differentiableAt (hSopen.mem_nhds hz)
    have hF_fd : HasFDerivAt F ((fderiv ℝ φ (Φ z)).comp (fderiv ℝ Φ z)) z := by
      have h1 : HasFDerivAt (φ ∘ Φ) ((fderiv ℝ φ (Φ z)).comp (fderiv ℝ Φ z)) z :=
        ((hφ.differentiable one_ne_zero (Φ z)).hasFDerivAt).comp z (hΦ_da.restrictScalars ℝ).hasFDerivAt
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hSopen.mem_nhds hz] with w hw; exact hF_eq_Sopen hw
    have hΦ_apply : ∀ u : ℂ, fderiv ℝ Φ z u = deriv Φ z * u := fun u => by
      have h := (hΦ_da.hasDerivAt.hasFDerivAt).restrictScalars ℝ
      rw [h.fderiv]; simp [ContinuousLinearMap.smulRight_apply]
    rw [hF_fd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hΦ_apply 1, hΦ_apply Complex.I, grad_sq_comp_mul,
      QuantumZipper.abs_det_fderiv_eq_normSq hΦ_da, smul_eq_mul]
  let Eφ : ℂ → ℝ := fun w => (fderiv ℝ φ w 1) ^ 2 + (fderiv ℝ φ w Complex.I) ^ 2
  have hΦ_hf : ∀ z ∈ Sopen, HasFDerivWithinAt Φ (fderiv ℝ Φ z) Sopen z := fun z hz =>
    ((hΦ_diff.differentiableAt (hSopen.mem_nhds hz)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have hE_int_img : IntegrableOn Eφ (Φ '' Sopen) := hφE_int.integrableOn
  have hE_int_S : IntegrableOn (fun z => |(fderiv ℝ Φ z).det| • Eφ (Φ z)) Sopen :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hSopen.measurableSet hΦ_hf hΦ_inj Eφ).1
      hE_int_img
  have hF_sum_int : IntegrableOn (fun z => (fderiv ℝ F z 1) ^ 2 + (fderiv ℝ F z Complex.I) ^ 2) Sopen :=
    hE_int_S.congr_fun (fun z hz => (hgrad_pt z hz).symm) hSopen.measurableSet
  have hF_fd_cont : ContinuousOn (fderiv ℝ F) Sopen := hF_cd.continuousOn_fderiv_of_isOpen hSopen one_ne_zero
  have hL2_1 : IntegrableOn (fun z => (fderiv ℝ F z 1) ^ 2) Sopen :=
    hF_sum_int.mono' (((hF_fd_cont.clm_apply continuousOn_const).pow 2).aestronglyMeasurable hSopen.measurableSet)
      (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg (fderiv ℝ F z Complex.I)])
  have hL2_I : IntegrableOn (fun z => (fderiv ℝ F z Complex.I) ^ 2) Sopen :=
    hF_sum_int.mono' (((hF_fd_cont.clm_apply continuousOn_const).pow 2).aestronglyMeasurable hSopen.measurableSet)
      (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg (fderiv ℝ F z 1)])
  refine ⟨fun z => fderiv ℝ F z 1, fun z => fderiv ℝ F z Complex.I,
    weakPartial_of_contDiffOn_Sopen hF_cd hL2_1,
    weakPartial_of_contDiffOn_Sopen hF_cd hL2_I, ?_⟩
  change (∫ z in Sopen, ((fderiv ℝ F z 1) ^ 2 + (fderiv ℝ F z Complex.I) ^ 2)) ≤ E
  rw [setIntegral_congr_fun hSopen.measurableSet hgrad_pt,
    ← integral_image_eq_integral_abs_det_fderiv_smul volume hSopen.measurableSet hΦ_hf hΦ_inj Eφ]
  exact (setIntegral_le_integral hφE_int (Eventually.of_forall fun w =>
    add_nonneg (sq_nonneg _) (sq_nonneg _))).trans hφE

/-! ### 5. Radial-Segment Bank Join for an `OpenStripMap` (No Boundary Injectivity Required!) -/

/-- Every point `z ∈ A := {z ∈ Sclosed | f (pt (exp z)) ∈ pt '' closedBall x v}` connects inside
`A` to a point `y ∈ A` on the inner bank `y.im = bankCoord s_in`. Works for ANY `OpenStripMap f U`
without boundary injectivity, by taking the closure `K := closure (β '' Ico 0 t₀)` of the lifted
open segment inside compact `A`! -/
theorem bank_join_of_openStripMap {U : Window} {f : SphereMap} {s_in : Side}
    (hf : OpenStripMap f U)
    {x : ℂ} {v r : ℝ} (hxU : x ∉ points U) (hv : 0 < v) (hvr : v < r)
    (hdisj : Disjoint (pt '' Metric.ball x r) (f '' closure s_in.opp.physicalRay)) :
    let A : Set ℂ := {z ∈ Sclosed | f (pt (Complex.exp z)) ∈ pt '' Metric.closedBall x v}
    ∀ z ∈ A, ∃ y ∈ A, y.im = bankCoord s_in ∧ y ∈ connectedComponentIn A z := by
  intro A z hz
  have hdisj_cl : Disjoint (pt '' Metric.closedBall x v) (f '' closure s_in.opp.physicalRay) :=
    hdisj.mono_left (image_mono (Metric.closedBall_subset_ball hvr))
  -- Helper: `pt 0, pole ∈ closure s_in.opp.physicalRay`
  have h0_mem_opp : pt 0 ∈ closure s_in.opp.physicalRay := by
    refine mem_closure_iff_seq_limit.2 ⟨fun n => realPt (s_in.opp.sign / ((n : ℝ) + 1)), fun n => ?_, ?_⟩
    · refine ⟨s_in.opp.sign / ((n : ℝ) + 1), ?_, rfl⟩
      show 0 < s_in.opp.sign * (s_in.opp.sign / ((n : ℝ) + 1))
      rw [← mul_div_assoc, Side.sign_sq]; positivity
    · have h1 : Tendsto (fun n : ℕ => s_in.opp.sign / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
      exact (OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto 0 |>.comp h1
  have hpole_mem_opp : pole ∈ closure s_in.opp.physicalRay := by
    refine mem_closure_iff_seq_limit.2 ⟨fun n => realPt (s_in.opp.sign * ((n : ℝ) + 1)), fun n => ?_, ?_⟩
    · refine ⟨s_in.opp.sign * ((n : ℝ) + 1), ?_, rfl⟩
      show 0 < s_in.opp.sign * (s_in.opp.sign * ((n : ℝ) + 1))
      rw [← mul_assoc, Side.sign_sq, one_mul]; positivity
    · rw [← tendsto_comap_iff, OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact,
        ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, Side.abs_sign, one_mul, abs_of_pos (by positivity)]
  have hexp_cl : ∀ u ∈ Sclosed, pt (Complex.exp u) ∈ closure half := fun u hu => by
    have him : 0 ≤ (Complex.exp u).im := by
      rw [Complex.exp_im]; exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_mem_Icc hu)
    rcases eq_or_lt_of_le him with h0 | hpos
    · exact N1_2.onAxis_mem_closure_half fun ζ hζ => by rw [OnePoint.coe_injective hζ]; exact h0.symm
    · exact subset_closure (N17_2Chart.mem_half.2 hpos)
  have hfexp_cont : ContinuousOn (fun u : ℂ => f (pt (Complex.exp u))) Sclosed :=
    hf.cont.comp (OnePoint.continuous_coe.comp Complex.continuous_exp).continuousOn hexp_cl
  have hScl_closed : IsClosed Sclosed :=
    (isClosed_le continuous_const continuous_im).inter (isClosed_le continuous_im continuous_const)
  have hA_closed : IsClosed A :=
    hfexp_cont.preimage_isClosed_of_isClosed hScl_closed
      ((isCompact_closedBall x v).image OnePoint.continuous_coe).isClosed
  -- No point of `A` lies on the opposite bank `im = bankCoord s_in.opp`
  have hnot_opp_bank : ∀ u ∈ A, u.im ≠ bankCoord s_in.opp := fun u hu huim => by
    have hray : pt (Complex.exp u) ∈ closure s_in.opp.physicalRay := by
      apply subset_closure
      cases s_in
      · simp only [Side.opp, bankCoord, Side.select] at huim
        refine ⟨Real.exp u.re, by show 0 < 1 * Real.exp u.re; simp [Real.exp_pos], ?_⟩
        have he : Complex.exp u = (Real.exp u.re : ℂ) := by
          rw [show u = (u.re : ℂ) by exact Complex.ext rfl (by simpa using huim), Complex.ofReal_exp]
        rw [he]; rfl
      · simp only [Side.opp, bankCoord, Side.select] at huim
        refine ⟨-Real.exp u.re, by show 0 < (-1) * (-Real.exp u.re); simp [Real.exp_pos], ?_⟩
        have he : Complex.exp u = ((-Real.exp u.re : ℝ) : ℂ) := by
          rw [show u = (u.re : ℂ) + (π : ℂ) * Complex.I by exact Complex.ext (by simp) (by simpa using huim),
            Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]; push_cast; ring
        rw [he]; rfl
    exact Set.disjoint_left.1 hdisj_cl hu.2 ⟨pt (Complex.exp u), hray, rfl⟩
  -- If `z ∉ Sopen`, then `z.im ∈ {0, π}`, so `z.im = bankCoord s_in` immediately!
  by_cases hz_open : z ∈ Sopen
  swap
  · have hzim : z.im = 0 ∨ z.im = π := by
      rcases eq_or_lt_of_le hz.1.1 with h0 | hpos
      · exact Or.inl h0.symm
      · rcases eq_or_lt_of_le hz.1.2 with hpi | hlt
        · exact Or.inr hpi
        · exact absurd ⟨hpos, hlt⟩ hz_open
    have hbank : z.im = bankCoord s_in := by
      cases s_in
      · rcases hzim with h0 | hpi
        · exact absurd h0 (hnot_opp_bank z hz)
        · simpa [bankCoord, Side.select] using hpi
      · rcases hzim with h0 | hpi
        · simpa [bankCoord, Side.select] using h0
        · exact absurd hpi (hnot_opp_bank z hz)
    exact ⟨z, hz, hbank, mem_connectedComponentIn hz⟩
  -- `A` is bounded (hence compact!) since `f (pt 0), f pole ∉ pt '' closedBall x v`
  have hA_compact : IsCompact A := by
    have hcl_ball : IsClosed (pt '' Metric.closedBall x v) :=
      ((isCompact_closedBall x v).image OnePoint.continuous_coe).isClosed
    have hf0_not : f (pt 0) ∉ pt '' Metric.closedBall x v := fun hm =>
      Set.disjoint_left.1 hdisj_cl hm ⟨pt 0, h0_mem_opp, rfl⟩
    have hfp_not : f pole ∉ pt '' Metric.closedBall x v := fun hm =>
      Set.disjoint_left.1 hdisj_cl hm ⟨pole, hpole_mem_opp, rfl⟩
    have h0_nbhd : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ u : ℂ, pt u ∈ closure half → ‖u‖ < δ₀ →
        f (pt u) ∉ pt '' Metric.closedBall x v := by
      have hpre := (hf.cont (pt 0) N17_2Chart.pt_zero_mem).preimage_mem_nhdsWithin
        (hcl_ball.isOpen_compl.mem_nhds hf0_not)
      obtain ⟨V, hV_open, h0V, hVsub⟩ := mem_nhdsWithin.1 hpre
      obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1
        ((OnePoint.continuous_coe.continuousAt).preimage_mem_nhds (hV_open.mem_nhds h0V))
      exact ⟨δ₀, hδ₀, fun u hu hnu => hVsub ⟨hball (by simpa [Metric.mem_ball, dist_zero_right] using hnu), hu⟩⟩
    have hp_nbhd : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ u : ℂ, pt u ∈ closure half → M₀ < ‖u‖ →
        f (pt u) ∉ pt '' Metric.closedBall x v := by
      have hpre := (hf.cont pole N17_2Chart.pole_mem).preimage_mem_nhdsWithin
        (hcl_ball.isOpen_compl.mem_nhds hfp_not)
      obtain ⟨V, hV_open, hpV, hVsub⟩ := mem_nhdsWithin.1 hpre
      have hpre_c : pt ⁻¹' V ∈ Filter.cocompact ℂ := by
        rw [← Filter.coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
        exact Filter.preimage_mem_comap (hV_open.mem_nhds hpV)
      rw [← Metric.cobounded_eq_cocompact, Metric.mem_cobounded_iff] at hpre_c
      obtain ⟨M₀, hM₀⟩ := hpre_c
      refine ⟨max M₀ 1, by positivity, fun u hu hnu => ?_⟩
      exact hVsub ⟨hM₀ (by rw [Metric.mem_closedBall, dist_zero_right, not_le]; exact lt_of_le_of_lt (le_max_left _ _) hnu), hu⟩
    obtain ⟨δ₀, hδ₀, h0b⟩ := h0_nbhd
    obtain ⟨M₀, hM₀, hpb⟩ := hp_nbhd
    let R_bd : ℝ := max |Real.log δ₀| |Real.log M₀| + 1 + π
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) R_bd) hA_closed fun u hu => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre_le : |u.re| ≤ max |Real.log δ₀| |Real.log M₀| + 1 := by
      by_contra hgt; push_neg at hgt
      rcases le_or_gt 0 u.re with hnn | hneg
      · have hre_gt : Real.log M₀ < u.re := by
          rw [abs_of_nonneg hnn] at hgt
          linarith [le_abs_self (Real.log M₀), le_max_right |Real.log δ₀| |Real.log M₀|]
        exact hpb (Complex.exp u) (hexp_cl u hu.1) (by
          rw [Complex.norm_exp]; calc M₀ = Real.exp (Real.log M₀) := (Real.exp_log hM₀).symm
            _ < Real.exp u.re := Real.exp_lt_exp.2 hre_gt) hu.2
      · have hre_lt : u.re < Real.log δ₀ := by
          rw [abs_of_neg hneg] at hgt
          linarith [neg_abs_le (Real.log δ₀), le_max_left |Real.log δ₀| |Real.log M₀|]
        exact h0b (Complex.exp u) (hexp_cl u hu.1) (by
          rw [Complex.norm_exp]; calc Real.exp u.re < Real.exp (Real.log δ₀) := Real.exp_lt_exp.2 hre_lt
            _ = δ₀ := Real.exp_log hδ₀) hu.2
    have him_le : |u.im| ≤ π := by rw [abs_of_nonneg hu.1.1]; exact hu.1.2
    calc ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
      _ ≤ R_bd := by dsimp only [R_bd]; linarith
  -- Since `z ∈ Sopen`, `w := localCoord f (exp z) ∈ points U ∩ closedBall x v`!
  have hexpz_H : Complex.exp z ∈ QuantumZipper.H := by
    show 0 < (Complex.exp z).im
    rw [Complex.exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz_open.1 hz_open.2)
  let w : ℂ := localCoord f (Complex.exp z)
  have hw_U : w ∈ points U := hf.conf.2.1 hexpz_H
  have hw_ball : w ∈ Metric.closedBall x v := by
    obtain ⟨w', hw', hfw'⟩ := hz.2
    have hpt : pt w = pt w' := (hf.pt_eq _ hexpz_H).symm.trans hfw'
    rwa [OnePoint.coe_injective hpt]
  -- Straight segment `γ(t) = (1 - t) w + t x` from `w ∈ points U` to `x ∉ points U`
  let γ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * w + (t : ℂ) * x
  have hγ_cont : Continuous γ :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)
  have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall x v := fun t ht => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have heq : γ t - x = ((1 - t : ℝ) : ℂ) * (w - x) := by dsimp only [γ]; push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
    have hwv : ‖w - x‖ ≤ v := by rwa [Metric.mem_closedBall, dist_eq_norm] at hw_ball
    nlinarith [ht.1, ht.2]
  let S_out : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ points U}
  have hS_ne : S_out.Nonempty := ⟨1, right_mem_Icc.2 zero_le_one, by simpa [γ] using hxU⟩
  have hS_cl : IsClosed S_out := isClosed_Icc.inter (U.isOpen.isClosed_compl.preimage hγ_cont)
  let t₀ : ℝ := sInf S_out
  have ht₀_mem : t₀ ∈ S_out := hS_cl.csInf_mem hS_ne ⟨0, fun t ht => ht.1.1⟩
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀_mem.1.1 with h0 | hpos
    · exfalso; have h0' : γ 0 = w := by simp [γ]
      exact ht₀_mem.2 (by rw [← h0, h0']; exact hw_U)
    · exact hpos
  have hγ_in_U : ∀ t ∈ Ico (0 : ℝ) t₀, γ t ∈ points U := fun t ht => by
    by_contra hnot
    have hle := csInf_le ⟨0, fun s hs => hs.1.1⟩ ⟨⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩, hnot⟩
    linarith [ht.2]
  -- Inverse conformal map `g : points U → H` of `localCoord f` is continuous on `points U`!
  let g : ℂ → ℂ := Function.invFunOn (localCoord f) QuantumZipper.H
  have hg_spec : ∀ u ∈ points U, g u ∈ QuantumZipper.H ∧ localCoord f (g u) = u := fun u hu => by
    obtain ⟨ζ, hζ, hζu⟩ := hf.conf.2.2.2 hu
    exact ⟨Function.invFunOn_mem ⟨ζ, hζ, hζu⟩, Function.invFunOn_eq ⟨ζ, hζ, hζu⟩⟩
  have hg_cont : ContinuousOn g (points U) := by
    intro u hu
    have h1 := hg_spec u hu
    have hderiv_ne : deriv (localCoord f) (g u) ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hf.conf.1 hf.conf.2.2.1 h1.1
    have hstrict : HasStrictDerivAt (localCoord f) (deriv (localCoord f) (g u)) (g u) :=
      (hf.conf.1.analyticAt (QuantumZipper.isOpen_H.mem_nhds h1.1)).hasStrictDerivAt
    let loc := hstrict.localInverse (localCoord f) _ (g u) hderiv_ne
    have hloc_eq : g =ᶠ[𝓝 u] loc := by
      have hopen_tgt : loc.target ∈ 𝓝 u := by
        have := loc.open_target.mem_nhds (by
          show u ∈ loc.target; rw [← h1.2]; exact hstrict.localInverse_apply_image _ ▸ loc.map_source (by exact hstrict.mem_toOpenPartialHomeomorph_source _))
        exact this
      -- Even simpler: `loc` is an `OpenPartialHomeomorph` with `loc.target ∈ 𝓝 (localCoord f (g u)) = 𝓝 u`,
      -- `loc.source ⊆ H` near `g u`, and `localCoord f (loc w') = w'`, so by `InjOn (localCoord f) H`, `g w' = loc w'`!
      have hnhds_src : loc.symm ⁻¹' QuantumZipper.H ∈ 𝓝 u := by
        have hloc_at : loc u = g u := by
          have := hstrict.localInverse_apply_image hderiv_ne; rwa [h1.2] at this
        have hcont_loc : ContinuousAt loc u := hstrict.localInverse_continuousAt hderiv_ne |> fun hc => by rwa [h1.2] at hc
        exact hcont_loc.preimage_mem_nhds (QuantumZipper.isOpen_H.mem_nhds (hloc_at.symm ▸ h1.1))
      filter_upwards [U.isOpen.mem_nhds hu,
        (by rw [← h1.2]; exact hstrict.eventually_right_inverse hderiv_ne),
        (by
          have hloc_at : loc u = g u := by have := hstrict.localInverse_apply_image hderiv_ne; rwa [h1.2] at this
          have hcont_loc : ContinuousAt loc u := by
            have := hstrict.to_localInverse hderiv_ne
            rw [h1.2] at this
            exact this.continuousAt
          exact hcont_loc.preimage_mem_nhds (QuantumZipper.isOpen_H.mem_nhds (hloc_at.symm ▸ h1.1)))] with w' hw'U hright hlocH
      exact hf.conf.2.2.1 (hg_spec w' hw'U).1 hlocH ((hg_spec w' hw'U).2.trans hright.symm)
    have hcont_loc : ContinuousAt loc u := by
      have := hstrict.to_localInverse hderiv_ne; rw [h1.2] at this; exact this.continuousAt
    exact (hcont_loc.congr hloc_eq.symm).continuousWithinAt
  -- Lift `t ↦ g (γ t)` to `Sopen` by `β t := Complex.log (g (γ t))` (since `g (γ t) ∈ H ⊆ Complex.slitPlane`!)
  let β : ℝ → ℂ := fun t => Complex.log (g (γ t))
  have hβ_open : ∀ t ∈ Ico (0 : ℝ) t₀, β t ∈ Sopen := fun t ht => by
    have hH : 0 < (g (γ t)).im := (hg_spec _ (hγ_in_U t ht)).1
    exact ⟨by rw [Complex.log_im]; exact Complex.arg_pos_iff.2 (Or.inr hH),
      by rw [Complex.log_im]
         rcases (Complex.arg_le_pi _).lt_or_eq with hlt | heq
         · exact hlt
         · exfalso; linarith [(Complex.arg_eq_pi_iff.1 heq).2]⟩
  have hβ_A : ∀ t ∈ Ico (0 : ℝ) t₀, β t ∈ A := fun t ht => by
    have ho := hβ_open t ht
    have hH : g (γ t) ∈ QuantumZipper.H := (hg_spec _ (hγ_in_U t ht)).1
    have hne0 : g (γ t) ≠ 0 := fun h0 => by rw [h0] at hH; exact lt_irrefl 0 hH
    refine ⟨⟨ho.1.le, ho.2.le⟩, ?_⟩
    rw [show Complex.exp (β t) = g (γ t) from Complex.exp_log hne0, hf.pt_eq _ hH,
      (hg_spec _ (hγ_in_U t ht)).2]
    exact ⟨γ t, hγ_ball t ⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩, rfl⟩
  have hβ_cont : ContinuousOn β (Ico 0 t₀) := fun t ht => by
    have hH : 0 < (g (γ t)).im := (hg_spec _ (hγ_in_U t ht)).1
    have hslit : g (γ t) ∈ Complex.slitPlane := Or.inr hH.ne'
    exact (Complex.continuousAt_clog hslit).comp_continuousWithinAt
      ((hg_cont.comp hγ_cont.continuousOn hγ_in_U) t ht)
  have hβ0 : β 0 = z := by
    have h0 : g (γ 0) = Complex.exp z := by
      have hγ0 : γ 0 = w := by simp [γ]
      rw [hγ0]
      exact hf.conf.2.2.1 (hg_spec w hw_U).1 hexpz_H (hg_spec w hw_U).2
    have hexp : Complex.exp (β 0) = Complex.exp z := by
      rw [show β 0 = Complex.log (Complex.exp z) by simp [β, h0]]
      exact Complex.exp_log (Complex.exp_ne_zero z)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
    have him : (β 0).im = z.im + (n : ℝ) * (2 * π) := by
      have := congrArg Complex.im hn; simpa [mul_comm, mul_assoc] using this
    have hβ0_o := hβ_open 0 ⟨le_rfl, ht₀_pos⟩
    have hn0 : n = 0 := by
      by_contra hne
      rcases Int.lt_or_gt_of_ne hne with hlt | hgt
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        linarith [hβ0_o.1, hz_open.2, Real.pi_pos]
      · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
        linarith [hβ0_o.2, hz_open.1, Real.pi_pos]
    subst hn0; simpa using hn
  -- `K := closure (β '' Ico 0 t₀)` is connected, `⊆ A`, contains `z = β 0`, and meets `y.im = bankCoord s_in`!
  let K : Set ℂ := closure (β '' Ico 0 t₀)
  have hK_conn : IsConnected K :=
    ((isConnected_Ico ht₀_pos).image β hβ_cont).closure
  have hK_sub_A : K ⊆ A := closure_minimal (by rintro _ ⟨t, ht, rfl⟩; exact hβ_A t ht) hA_closed
  have hz_K : z ∈ K := subset_closure ⟨0, ⟨le_rfl, ht₀_pos⟩, hβ0⟩
  -- Sequence `t_n := t₀ * (1 - 1 / (n + 2)) ∈ Ico 0 t₀` converges to `t₀`; extract limit `y ∈ K ⊆ A`!
  let seq_t : ℕ → ℝ := fun n => t₀ * (1 - 1 / ((n : ℝ) + 2))
  have hseq_mem : ∀ n : ℕ, seq_t n ∈ Ico (0 : ℝ) t₀ := fun n => by
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact ⟨by dsimp only [seq_t]; nlinarith, by dsimp only [seq_t]; nlinarith⟩
  have hseq_tendsto : Tendsto seq_t atTop (𝓝 t₀) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    simpa [seq_t] using tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)
  obtain ⟨y, hyK, φ_sub, hφ_mono, hy_lim⟩ :=
    (hA_compact.of_isClosed_subset isClosed_closure hK_sub_A).tendsto_subseq
      (fun n => subset_closure ⟨seq_t n, hseq_mem n, rfl⟩)
  have hyA : y ∈ A := hK_sub_A hyK
  -- By continuity of `f (pt (exp ·))` on `Sclosed`, `f (pt (exp y)) = pt (γ t₀)`!
  have hf_y : f (pt (Complex.exp y)) = pt (γ t₀) := by
    have h1 : Tendsto (fun n => f (pt (Complex.exp (β (seq_t (φ_sub n)))))) atTop
        (𝓝 (f (pt (Complex.exp y)))) :=
      (hfexp_cont y hyA.1).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hy_lim (Eventually.of_forall fun n => (hβ_A _ (hseq_mem (φ_sub n))).1))
    have h2 : Tendsto (fun n => f (pt (Complex.exp (β (seq_t (φ_sub n)))))) atTop
        (𝓝 (pt (γ t₀))) := by
      have heq : (fun n => f (pt (Complex.exp (β (seq_t (φ_sub n)))))) =
          fun n => pt (γ (seq_t (φ_sub n))) := funext fun n => by
        have hH : g (γ (seq_t (φ_sub n))) ∈ QuantumZipper.H :=
          (hg_spec _ (hγ_in_U _ (hseq_mem (φ_sub n)))).1
        have hne0 : g (γ (seq_t (φ_sub n))) ≠ 0 := fun h0 => by rw [h0] at hH; exact lt_irrefl 0 hH
        rw [show Complex.exp (β (seq_t (φ_sub n))) = g (γ (seq_t (φ_sub n))) from Complex.exp_log hne0,
          hf.pt_eq _ hH, (hg_spec _ (hγ_in_U _ (hseq_mem (φ_sub n)))).2]
      rw [heq]
      exact (OnePoint.continuous_coe.comp hγ_cont).tendsto t₀ |>.comp (hseq_tendsto.comp hφ_mono.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  -- Since `γ t₀ ∉ points U`, `y ∉ Sopen`, hence `y.im = bankCoord s_in`!
  have hy_not_open : y ∉ Sopen := fun hyo => by
    have hexpy_H : Complex.exp y ∈ QuantumZipper.H := by
      show 0 < (Complex.exp y).im
      rw [Complex.exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hyo.1 hyo.2)
    have hpt : pt (localCoord f (Complex.exp y)) = pt (γ t₀) :=
      (hf.pt_eq _ hexpy_H).symm.trans hf_y
    exact ht₀_mem.2 (OnePoint.coe_injective hpt ▸ hf.conf.2.1 hexpy_H)
  have hy_im : y.im = bankCoord s_in := by
    have h0pi : y.im = 0 ∨ y.im = π := by
      rcases eq_or_lt_of_le hyA.1.1 with h0 | hpos
      · exact Or.inl h0.symm
      · rcases eq_or_lt_of_le hyA.1.2 with hpi | hlt
        · exact Or.inr hpi
        · exact absurd ⟨hpos, hlt⟩ hy_not_open
    cases s_in
    · rcases h0pi with h0 | hpi
      · exact absurd h0 (hnot_opp_bank y hyA)
      · simpa [bankCoord, Side.select] using hpi
    · rcases h0pi with h0 | hpi
      · simpa [bankCoord, Side.select] using h0
      · exact absurd hpi (hnot_opp_bank y hyA)
  exact ⟨y, hyA, hy_im, hK_conn.isPreconnected.subset_connectedComponentIn hz_K hK_sub_A hyK⟩

/-! ### 6. Disk Estimate and Main Theorem `strip_crossing_bound` -/

/-- For `‖u‖ < 1 / 16`, `‖Complex.exp u - 1‖ < 2 * ‖u‖` (in fact `≤ 2 * ‖u‖`, strictly `<` for `u ≠ 0`). -/
theorem norm_exp_sub_one_le {u : ℂ} (hu : ‖u‖ < 1 / 16) : ‖Complex.exp u - 1‖ ≤ 2 * ‖u‖ := by
  have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp u 1
  -- Even simpler via `Complex.norm_exp_sub_one_le` or MVT on `t ↦ exp (t * u)`!
  have hmv : ‖Complex.exp (1 * u) - Complex.exp (0 * u)‖ ≤ Real.exp ‖u‖ * ‖(1 : ℝ) - 0‖ * ‖u‖ := by
    have hdiff : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * u)) (u * Complex.exp ((t : ℂ) * u)) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * u) (1 * u) t :=
        (Complex.ofRealCLM.hasDerivAt).mul_const u
      simpa [one_mul, mul_comm] using (Complex.hasDerivAt_exp ((t : ℂ) * u)).comp t h1
    have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖u * Complex.exp ((t : ℂ) * u)‖ ≤ ‖u‖ * Real.exp ‖u‖ := fun t ht => by
      rw [norm_mul, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg u)
      calc ((t : ℂ) * u).re ≤ ‖(t : ℂ) * u‖ := Complex.re_le_norm _
        _ = |t| * ‖u‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg ht.1]; exact ht.2) (norm_nonneg u)
        _ = ‖u‖ := one_mul _
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hdiff t ht).hasDerivWithinAt) hbd (convex_Icc 0 1)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    simpa [Real.norm_eq_abs, mul_comm, mul_assoc] using h
  simp only [one_mul, zero_mul, Complex.exp_zero, sub_zero, Real.norm_one, mul_one] at hmv
  have hexp2 : Real.exp ‖u‖ ≤ 2 := by
    have hle : ‖u‖ ≤ Real.log 2 := by
      have hlog2 : (1 / 16 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      linarith
    calc Real.exp ‖u‖ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hle
      _ = 2 := Real.exp_log two_pos
  exact hmv.trans (mul_le_mul_of_nonneg_right hexp2 (norm_nonneg u))

/-- **Universal Strip Crossing Bound (Node 9.3, Step 1)**:
valid for BOTH inner-bank orientations `s_in = .right` and `s_in = .left`, and for ANY
`OpenStripMap f U` (no boundary injectivity required!). -/
theorem strip_crossing_bound_open (k : ℝ) (hk : ordinary k) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K₀ c₀ : ℝ, 0 < K₀ ∧ 0 < c₀ ∧
    ∀ (w : Word) (s_in : Side), w.ready →
      (∀ z, 0 ≤ z → avoid k ≤ w.cum s_in z) →
      (∀ z, 0 ≤ z → w.cum s_in.opp z ≤ B) →
      ∀ (U : Window) (f : SphereMap), OpenStripMap f U →
      ∀ (x : ℂ) (v r : ℝ), x ∉ points U → 0 < v → 0 < r → v < r / 4 →
      Disjoint (pt '' Metric.ball x r) (f '' closure s_in.opp.physicalRay) →
      (chordal k w).real {c | ((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty} ≤
        K₀ * (v / r) ^ c₀ := by
  obtain ⟨a_cap, ha_cap, hcap_all⟩ :=
    N10_1.uniform_cap_estimate k (avoid k) (avoid k) hk (by unfold avoid; linarith [hk.1])
  obtain ⟨C_cap, hC_cap, hCapPow⟩ := hcap_all B hB
  let C_disk : ℝ := max (C_cap * 2 ^ a_cap) (16 ^ a_cap)
  have hC_disk : 0 < C_disk := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨C₀, hC₀, hext⟩ := N10_2Ext.exists_ext
  obtain ⟨K_10, c_10, hK_10, hc_10, h10_2⟩ := N10_2.n10_2_of_ext hC₀ hext C_disk a_cap hC_disk ha_cap
  -- Exponent `c₀ = c_10 / (9 * π / 2)` and constant `K₀` enlarged to cover `v / r ≥ (3/8) * exp(-9*π/2)`!
  let c₀ : ℝ := c_10 / (9 * π / 2)
  have hc₀ : 0 < c₀ := div_pos hc_10 (by positivity)
  let θ_cut : ℝ := (3 / 8 : ℝ) * Real.exp (-(9 * π / 2))
  have hθ_pos : 0 < θ_cut := by positivity
  let K₀ : ℝ := max (K_10 * (8 / 3 : ℝ) ^ c₀) (θ_cut ^ (-c₀))
  have hK₀ : 0 < K₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K₀, c₀, hK₀, hc₀, ?_⟩
  intro w s_in hw h_in h_opp U f hf x v r hxU hv hr hvr hdisj
  haveI : IsProbabilityMeasure (chordal k w) := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  -- Easy regime: `θ_cut ≤ v / r` -> RHS ≥ 1 ≥ probability!
  by_cases hregime : θ_cut ≤ v / r
  · have hprob : (chordal k w).real {c | ((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty} ≤ 1 :=
      measureReal_le_one
    have hrhs : 1 ≤ K₀ * (v / r) ^ c₀ := by
      calc (1 : ℝ) = θ_cut ^ (-c₀) * θ_cut ^ c₀ := by
            rw [← Real.rpow_add hθ_pos, neg_add_cancel, Real.rpow_zero]
        _ ≤ K₀ * θ_cut ^ c₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hθ_pos.le _)
        _ ≤ K₀ * (v / r) ^ c₀ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hθ_pos.le hregime hc₀.le) hK₀.le
    exact hprob.trans hrhs
  · push_neg at hregime
    -- Small regime: `v / r < θ_cut = (3/8) * exp(-9π/2)`, so `E := (9π/2) / log(3r/(8v)) ∈ (0, 1)`!
    have h4vr : 4 * v < r := by linarith
    let L₀ : ℝ := Real.log (3 * r / (8 * v))
    have hL₀_gt : 9 * π / 2 < L₀ := by
      have h1 : Real.exp (9 * π / 2) < 3 * r / (8 * v) := by
        rw [lt_div_iff₀ (by positivity)]
        have h2 : v / r < (3 / 8) * (Real.exp (9 * π / 2))⁻¹ := by
          simpa [θ_cut, Real.exp_neg] using hregime
        have h3 := (div_lt_iff₀ hr).1 h2
        have h4 := mul_lt_mul_of_pos_right h3 (Real.exp_pos (9 * π / 2))
        have h5 : (3 / 8) * (Real.exp (9 * π / 2))⁻¹ * r * Real.exp (9 * π / 2) = 3 * r / 8 := by
          field_simp [(Real.exp_pos (9 * π / 2)).ne']
        linarith
      calc 9 * π / 2 = Real.log (Real.exp (9 * π / 2)) := (Real.log_exp _).symm
        _ < Real.log (3 * r / (8 * v)) := Real.log_lt_log (Real.exp_pos _) h1
    have hL₀ : 0 < L₀ := lt_trans (by positivity) hL₀_gt
    let E : ℝ := (9 * π / 2) / L₀
    have hE_pos : 0 < E := div_pos (by positivity) hL₀
    have hE_le1 : E ≤ 1 := (div_le_one hL₀).2 hL₀_gt.le
    -- Construct the single `StripTest` `R'` on `Sclosed` with `R'.atBank = s_in`!
    let φ : ℂ → ℝ := logCutoff x v r
    let F_st : ℂ → ℝ := fun z =>
      if f (pt (Complex.exp z)) = pole then 0 else φ (value (f (pt (Complex.exp z))))
    let A_st : Set ℂ := {z ∈ Sclosed | f (pt (Complex.exp z)) ∈ pt '' Metric.closedBall x v}
    -- Helper: `pt 0, pole ∈ closure s_in.opp.physicalRay`, so `f (pt 0), f pole ∉ pt '' ball x r`
    have h0_opp : pt 0 ∈ closure s_in.opp.physicalRay := by
      refine mem_closure_iff_seq_limit.2 ⟨fun n => realPt (s_in.opp.sign / ((n : ℝ) + 1)), fun n => ?_, ?_⟩
      · refine ⟨s_in.opp.sign / ((n : ℝ) + 1), ?_, rfl⟩
        show 0 < s_in.opp.sign * (s_in.opp.sign / ((n : ℝ) + 1))
        rw [← mul_div_assoc, Side.sign_sq]; positivity
      · have h1 : Tendsto (fun n : ℕ => s_in.opp.sign / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
        exact (OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto 0 |>.comp h1
    have hpole_opp : pole ∈ closure s_in.opp.physicalRay := by
      refine mem_closure_iff_seq_limit.2 ⟨fun n => realPt (s_in.opp.sign * ((n : ℝ) + 1)), fun n => ?_, ?_⟩
      · refine ⟨s_in.opp.sign * ((n : ℝ) + 1), ?_, rfl⟩
        show 0 < s_in.opp.sign * (s_in.opp.sign * ((n : ℝ) + 1))
        rw [← mul_assoc, Side.sign_sq, one_mul]; positivity
      · rw [← tendsto_comap_iff, OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact,
          ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, Side.abs_sign, one_mul, abs_of_pos (by positivity)]
    have hexp_cl : ∀ z ∈ Sclosed, pt (Complex.exp z) ∈ closure half := fun z hz => by
      have him : 0 ≤ (Complex.exp z).im := by
        rw [Complex.exp_im]; exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_mem_Icc hz)
      rcases eq_or_lt_of_le him with h0 | hpos
      · exact N1_2.onAxis_mem_closure_half fun u hu => by rw [OnePoint.coe_injective hu]; exact h0.symm
      · exact subset_closure (N17_2Chart.mem_half.2 hpos)
    have hfexp_cont : ContinuousOn (fun z : ℂ => f (pt (Complex.exp z))) Sclosed :=
      hf.cont.comp (OnePoint.continuous_coe.comp Complex.continuous_exp).continuousOn hexp_cl
    have hScl_closed : IsClosed Sclosed :=
      (isClosed_le continuous_const continuous_im).inter (isClosed_le continuous_im continuous_const)
    let K_zero : Set ℂ := {z ∈ Sclosed | f (pt (Complex.exp z)) ∉ pt '' Metric.ball x (7 * r / 8)}
    have hK_zero_cl : IsClosed K_zero := by
      have hopen : IsOpen (pt '' Metric.ball x (7 * r / 8)) :=
        OnePoint.isOpenMap_coe _ Metric.isOpen_ball
      have hcl_within := hfexp_cont.preimage_isClosed_of_isClosed hScl_closed hopen.isClosed_compl
      simpa [K_zero, preimage, Set.setOf_and] using hcl_within
    let R' : StripTest := ⟨A_st, K_zeroᶜ, F_st, E, s_in⟩
    have hR'_valid : R'.valid := by
      refine ⟨hK_zero_cl.isOpen_compl, fun _ h => h.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hE_pos.le, ?_⟩
      · -- `IsClosed A_st`
        have hcomp : IsCompact (pt '' Metric.closedBall x v) :=
          (isCompact_closedBall x v).image OnePoint.continuous_coe
        exact hfexp_cont.preimage_isClosed_of_isClosed hScl_closed hcomp.isClosed
      · -- `ContinuousOn F_st Sclosed`
        intro z hz
        by_cases hmem : f (pt (Complex.exp z)) ∈ pt '' Metric.ball x (7 * r / 8)
        · obtain ⟨w, hw, hfw⟩ := hmem
          have hopen : IsOpen (pt '' Metric.ball x (7 * r / 8)) :=
            OnePoint.isOpenMap_coe _ Metric.isOpen_ball
          have hpre := (hfexp_cont z hz).preimage_mem_nhdsWithin (hopen.mem_nhds (hfw ▸ ⟨w, hw, rfl⟩))
          have hval_c : ContinuousWithinAt (fun u => value (f (pt (Complex.exp u)))) Sclosed z := by
            rw [ContinuousWithinAt, ← OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff]
            refine (hfexp_cont z hz).congr' ?_
            filter_upwards [hpre] with u hu
            obtain ⟨y, -, hy⟩ := hu; rw [hy]; rfl
          have hcomp_c : ContinuousWithinAt (fun u => φ (value (f (pt (Complex.exp u))))) Sclosed z :=
            ((contDiff_logCutoff (x := x) hv h4vr).continuous.continuousAt).comp_continuousWithinAt hval_c
          refine hcomp_c.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [hpre] with u ⟨y, -, hy⟩
            simp [F_st, hy, OnePoint.coe_ne_infty]
          · simp [F_st, hfw, OnePoint.coe_ne_infty]
        · -- Outside `ball x (7*r/8)`, `f (pt (exp u)) ∉ closedBall x (3*r/4)` on a neighborhood in `Sclosed`, so `F_st = 0`!
          have hcl_ball : IsClosed (pt '' Metric.closedBall x (3 * r / 4)) :=
            ((isCompact_closedBall x (3 * r / 4)).image OnePoint.continuous_coe).isClosed
          have hnot : f (pt (Complex.exp z)) ∉ pt '' Metric.closedBall x (3 * r / 4) := fun h => by
            obtain ⟨w, hw, hfw⟩ := h
            exact hmem ⟨w, Metric.closedBall_subset_ball (by linarith) hw, hfw⟩
          have hpre := (hfexp_cont z hz).preimage_mem_nhdsWithin (hcl_ball.isOpen_compl.mem_nhds hnot)
          refine continuousWithinAt_const.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [hpre] with u hu
            dsimp only [F_st, φ]
            split_ifs with hp
            · rfl
            · have hgt : 3 * r / 4 < ‖value (f (pt (Complex.exp u))) - x‖ := by
                by_contra hle; push_neg at hle
                exact hu ⟨value (f (pt (Complex.exp u))), by rwa [Metric.mem_closedBall, dist_eq_norm],
                  N17_2Chart.pt_value hp⟩
              exact logCutoff_eq_zero_of_ge hv h4vr hgt.le
          · dsimp only [F_st, φ]
            split_ifs with hp
            · rfl
            · have hgt : 3 * r / 4 < ‖value (f (pt (Complex.exp z))) - x‖ := by
                by_contra hle; push_neg at hle
                exact hnot ⟨value (f (pt (Complex.exp z))), by rwa [Metric.mem_closedBall, dist_eq_norm],
                  N17_2Chart.pt_value hp⟩
              exact logCutoff_eq_zero_of_ge hv h4vr hgt.le
      · -- `∀ z ∈ A_st, F_st z = 1`
        intro z ⟨_, w, hw, hfw⟩
        dsimp only [F_st, φ]
        rw [hfw, if_neg (OnePoint.coe_ne_infty w)]
        change logCutoff x v r w = 1
        refine logCutoff_eq_one_of_le hv h4vr ?_
        have hwv : ‖w - x‖ ≤ v := by rwa [Metric.mem_closedBall, dist_eq_norm] at hw
        linarith
      · -- `∀ z ∈ Sclosed, z.im = bankCoord s_in.opp → F_st z = 0`
        intro z hz hzim
        have hray : pt (Complex.exp z) ∈ closure s_in.opp.physicalRay := by
          apply subset_closure
          cases s_in
          · simp only [Side.opp, bankCoord, Side.select] at hzim
            refine ⟨Real.exp z.re, by show 0 < 1 * Real.exp z.re; simp [Real.exp_pos], ?_⟩
            have he : Complex.exp z = (Real.exp z.re : ℂ) := by
              rw [show z = (z.re : ℂ) by exact Complex.ext rfl (by simpa using hzim), Complex.ofReal_exp]
            rw [he]; rfl
          · simp only [Side.opp, bankCoord, Side.select] at hzim
            refine ⟨-Real.exp z.re, by show 0 < (-1) * (-Real.exp z.re); simp [Real.exp_pos], ?_⟩
            have he : Complex.exp z = ((-Real.exp z.re : ℝ) : ℂ) := by
              rw [show z = (z.re : ℂ) + (π : ℂ) * Complex.I by exact Complex.ext (by simp) (by simpa using hzim),
                Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]; push_cast; ring
            rw [he]; rfl
        have hnot_ball : f (pt (Complex.exp z)) ∉ pt '' Metric.ball x r := fun hm =>
          Set.disjoint_left.1 hdisj hm ⟨pt (Complex.exp z), hray, rfl⟩
        dsimp only [F_st, φ]
        split_ifs with hp
        · rfl
        · have hge : r ≤ ‖value (f (pt (Complex.exp z))) - x‖ := by
            by_contra hlt; push_neg at hlt
            exact hnot_ball ⟨value (f (pt (Complex.exp z))), by rwa [Metric.mem_ball, dist_eq_norm],
              N17_2Chart.pt_value hp⟩
          exact logCutoff_eq_zero_of_ge hv h4vr (by linarith)
      · -- `∀ z ∈ Sclosed, z ∉ K_zeroᶜ → F_st z = 0`
        intro z hz hnot
        have hk : z ∈ K_zero := not_not.1 hnot
        dsimp only [F_st, φ]
        split_ifs with hp
        · rfl
        · have hge : 7 * r / 8 ≤ ‖value (f (pt (Complex.exp z))) - x‖ := by
            by_contra hlt; push_neg at hlt
            exact hk.2 ⟨value (f (pt (Complex.exp z))), by rwa [Metric.mem_ball, dist_eq_norm],
              N17_2Chart.pt_value hp⟩
          exact logCutoff_eq_zero_of_ge hv h4vr (by linarith)
      · -- `∃ B_re, ∀ z ∈ Sclosed, B_re < |z.re| → F_st z = 0`
        have hcl_ball : IsClosed (pt '' Metric.closedBall x (3 * r / 4)) :=
          ((isCompact_closedBall x (3 * r / 4)).image OnePoint.continuous_coe).isClosed
        have hf0_not : f (pt 0) ∉ pt '' Metric.closedBall x (3 * r / 4) := fun hm =>
          Set.disjoint_left.1 (hdisj.mono_left (image_mono (Metric.closedBall_subset_ball (by linarith))))
            hm ⟨pt 0, h0_opp, rfl⟩
        have hfp_not : f pole ∉ pt '' Metric.closedBall x (3 * r / 4) := fun hm =>
          Set.disjoint_left.1 (hdisj.mono_left (image_mono (Metric.closedBall_subset_ball (by linarith))))
            hm ⟨pole, hpole_opp, rfl⟩
        have hpre0 := (hf.cont (pt 0) N17_2Chart.pt_zero_mem).preimage_mem_nhdsWithin
          (hcl_ball.isOpen_compl.mem_nhds hf0_not)
        have hprep := (hf.cont pole N17_2Chart.pole_mem).preimage_mem_nhdsWithin
          (hcl_ball.isOpen_compl.mem_nhds hfp_not)
        have h0_nbhd : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ u : ℂ, pt u ∈ closure half → ‖u‖ < δ₀ →
            f (pt u) ∉ pt '' Metric.closedBall x (3 * r / 4) := by
          obtain ⟨V, hV_open, h0V, hVsub⟩ := mem_nhdsWithin.1 hpre0
          have hpre_c : pt ⁻¹' V ∈ 𝓝 (0 : ℂ) := (OnePoint.continuous_coe.continuousAt).preimage_mem_nhds (hV_open.mem_nhds h0V)
          obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 hpre_c
          exact ⟨δ₀, hδ₀, fun u hu hnu => hVsub ⟨hball (by simpa [Metric.mem_ball, dist_zero_right] using hnu), hu⟩⟩
        have hp_nbhd : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ u : ℂ, pt u ∈ closure half → M₀ < ‖u‖ →
            f (pt u) ∉ pt '' Metric.closedBall x (3 * r / 4) := by
          obtain ⟨V, hV_open, hpV, hVsub⟩ := mem_nhdsWithin.1 hprep
          have hpre_c : pt ⁻¹' V ∈ Filter.cocompact ℂ := by
            rw [← Filter.coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
            exact Filter.preimage_mem_comap (hV_open.mem_nhds hpV)
          rw [← Metric.cobounded_eq_cocompact, Metric.mem_cobounded_iff] at hpre_c
          obtain ⟨M₀, hM₀⟩ := hpre_c
          refine ⟨max M₀ 1, by positivity, fun u hu hnu => ?_⟩
          have hnot_cb : u ∉ Metric.closedBall (0 : ℂ) M₀ := by
            rw [Metric.mem_closedBall, dist_zero_right, not_le]
            exact lt_of_le_of_lt (le_max_left _ _) hnu
          exact hVsub ⟨hM₀ hnot_cb, hu⟩
        obtain ⟨δ₀, hδ₀, h0b⟩ := h0_nbhd
        obtain ⟨M₀, hM₀, hpb⟩ := hp_nbhd
        refine ⟨max |Real.log δ₀| |Real.log M₀| + 1, fun z hz hgt => ?_⟩
        have hnot_cb : f (pt (Complex.exp z)) ∉ pt '' Metric.closedBall x (3 * r / 4) := by
          rcases le_or_gt 0 z.re with hnn | hneg
          · have hre_gt : Real.log M₀ < z.re := by
              rw [abs_of_nonneg hnn] at hgt
              linarith [le_abs_self (Real.log M₀), le_max_right |Real.log δ₀| |Real.log M₀|]
            refine hpb (Complex.exp z) (hexp_cl z hz) ?_
            rw [Complex.norm_exp]; calc M₀ = Real.exp (Real.log M₀) := (Real.exp_log hM₀).symm
              _ < Real.exp z.re := Real.exp_lt_exp.2 hre_gt
          · have hre_lt : z.re < Real.log δ₀ := by
              rw [abs_of_neg hneg] at hgt
              linarith [neg_abs_le (Real.log δ₀), le_max_left |Real.log δ₀| |Real.log M₀|]
            refine h0b (Complex.exp z) (hexp_cl z hz) ?_
            rw [Complex.norm_exp]; calc Real.exp z.re < Real.exp (Real.log δ₀) := Real.exp_lt_exp.2 hre_lt
              _ = δ₀ := Real.exp_log hδ₀
        dsimp only [F_st, φ]
        split_ifs with hp
        · rfl
        · have hge : 3 * r / 4 < ‖value (f (pt (Complex.exp z))) - x‖ := by
            by_contra hle; push_neg at hle
            exact hnot_cb ⟨value (f (pt (Complex.exp z))), by rwa [Metric.mem_closedBall, dist_eq_norm],
              N17_2Chart.pt_value hp⟩
          exact logCutoff_eq_zero_of_ge hv h4vr hge.le
      · -- Bank join
        exact bank_join_of_openStripMap hf hxU hv (by linarith) hdisj
      · -- `CutoffEnergy SWin F_st E`: on `Sopen`, `F_st` agrees identically with `fun z => φ (value (f (pt (exp z))))`!
        have hE_log := integral_energy_logCutoff_le (x := x) hv h4vr
        obtain ⟨g, h_w, hwg, hwh, hEb⟩ := cutoffEnergy_pullback_strip hf (contDiff_logCutoff hv h4vr) hE_log.1 hE_log.2
        have hEq_Sopen : ∀ z ∈ Sopen, F_st z = φ (value (f (pt (Complex.exp z)))) := fun z hz => by
          have hexp_H : Complex.exp z ∈ QuantumZipper.H := by
            show 0 < (Complex.exp z).im
            rw [Complex.exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)
          rw [hf.pt_eq _ hexp_H]; exact if_neg (OnePoint.coe_ne_infty _)
        have hcongr_wp : ∀ {v_dir : ℂ} {g₀ : ℂ → ℝ},
            WeakPartial SWin (fun z => φ (value (f (pt (Complex.exp z))))) g₀ v_dir →
            WeakPartial SWin F_st g₀ v_dir := fun {v_dir} {g₀} hwp => by
          refine ⟨hwp.1, fun ψ => ?_⟩
          have hpt : ∀ z : ℂ, F_st z * fderiv ℝ (⇑ψ) z v_dir =
              φ (value (f (pt (Complex.exp z)))) * fderiv ℝ (⇑ψ) z v_dir := fun z => by
            by_cases hz : z ∈ tsupport (ψ : ℂ → ℝ)
            · rw [hEq_Sopen z (ψ.tsupport_subset hz)]
            · have hψ0 : (⇑ψ : ℂ → ℝ) =ᶠ[𝓝 z] 0 := by
                filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with w hw
                exact image_eq_zero_of_notMem_tsupport hw
              have hfd0 : fderiv ℝ (⇑ψ) z = 0 := by rw [hψ0.fderiv_eq, fderiv_const]; rfl
              rw [hfd0]; simp
          simp_rw [hpt]; exact hwp.2 ψ
        exact ⟨g, h_w, hcongr_wp hwg, hcongr_wp hwh, hEb⟩
    -- Disk estimate `R'.disks (chordal k w) C_disk a_cap`
    have hR'_disks : R'.disks (chordal k w) C_disk a_cap := by
      intro y hy hyb h hh
      by_cases hh16 : h < 1 / 16
      · -- `h < 1/16`: map `ball y h` under `exp` into `ball (exp y.re) (2 * h * exp y.re)`!
        have hexp_pos : 0 < Real.exp y.re := Real.exp_pos y.re
        cases s_in
        · -- `s_in = .left`, `y.im = π`: reflect by `mirror` via `N15_3.chordal_swap`!
          have hyim : y.im = π := by simpa [R', bankCoord, Side.select] using hyb
          have hw_swap_ready : w.swap.ready := by
            refine ⟨N15_3.ordered_swap hw.1, ?_⟩
            intro s; cases s
            · simpa [N15_3.cum_swap] using hw.2 .right
            · simpa [N15_3.cum_swap] using hw.2 .left
          have hsub_app : {c | enters c (Metric.ball y h)} ⊆
              (N1_1.cmap N1_1.iso_mirror) ⁻¹' (N9_2.approaches (Real.exp y.re) (2 * h)) := by
            rintro c ⟨z, ⟨hz_Scl, hz_tr⟩, hz_ball⟩
            have hz_ball' : ‖z - y‖ < h := by rwa [Metric.mem_ball, dist_eq_norm] at hz_ball
            -- Reflect `z` to `z' := z.re + (π - z.im) * I`; then `exp z' = -(star (exp z))`!
            let z' : ℂ := (z.re : ℂ) + ((π - z.im : ℝ) : ℂ) * Complex.I
            have hz'_exp : Complex.exp z' = -(star (Complex.exp z)) := by
              have h1 : z' = star z + (π : ℂ) * Complex.I :=
                Complex.ext (by simp [z']) (by simp [z']; ring)
              rw [h1, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.exp_conj]; ring
            have hz'_norm : ‖z' - (y.re : ℂ)‖ = ‖z - y‖ := by
              have hre : (z' - (y.re : ℂ)).re = (z - y).re := by simp [z']
              have him : (z' - (y.re : ℂ)).im = -(z - y).im := by simp [z', hyim]
              rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
                Complex.normSq_apply, Complex.normSq_apply, hre, him]; ring
            have hdiff : ‖Complex.exp z' - (Real.exp y.re : ℂ)‖ < 2 * h * |Real.exp y.re| := by
              have hfac : Complex.exp z' - (Real.exp y.re : ℂ) =
                  (Real.exp y.re : ℂ) * (Complex.exp (z' - (y.re : ℂ)) - 1) := by
                rw [mul_sub, mul_one, ← Complex.ofReal_exp, ← Complex.exp_add]; ring_nf
              rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hexp_pos]
              have hle := norm_exp_sub_one_le (show ‖z' - (y.re : ℂ)‖ < 1 / 16 by rw [hz'_norm]; linarith)
              calc Real.exp y.re * ‖Complex.exp (z' - (y.re : ℂ)) - 1‖
                  ≤ Real.exp y.re * (2 * ‖z' - (y.re : ℂ)‖) := mul_le_mul_of_nonneg_left hle hexp_pos.le
                _ < Real.exp y.re * (2 * h) := by rw [hz'_norm]; nlinarith
                _ = 2 * h * Real.exp y.re := by ring
            -- Show `Complex.exp z' ∈ (N1_1.cmap N1_1.iso_mirror c).finiteTrace`
            refine ⟨Complex.exp z', ?_, by rwa [Metric.mem_ball, dist_eq_norm]⟩
            show pt (Complex.exp z') ∈ (N1_1.cmap N1_1.iso_mirror c).trace
            have htr_m : (N1_1.cmap N1_1.iso_mirror c).trace = mirror '' c.trace :=
              N17_2Chart.trace_map_eq _ _
            rw [htr_m]
            exact ⟨pt (Complex.exp z), hz_tr, by simp [mirror, atInfinity, hz'_exp]⟩
          have hmeas_app : MeasurableSet (N9_2.approaches (Real.exp y.re) (2 * h)) :=
            N10_1.measurableSet_approaches _ _
          have hcm_meas : Measurable (N1_1.cmap N1_1.iso_mirror) := N1_1.measurable_cmap _
          have hstep1 : (chordal k w).real {c | enters c (Metric.ball y h)} ≤
              (chordal k w.swap).real (N9_2.approaches (Real.exp y.re) (2 * h)) := by
            rw [N15_3.chordal_swap hk.1 hw.1, Measure.real_def, Measure.real_def,
              Measure.map_apply hcm_meas hmeas_app]
            exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_app)
          have hstep2 := hCapPow w.swap hw_swap_ready
            (fun z hz => by simpa [N15_3.cum_swap] using h_opp z hz)
            (Real.exp y.re) hexp_pos
            (fun z hz => by simpa [N15_3.cum_swap] using h_in z hz.1)
            (fun z hz => by simpa [N15_3.cum_swap] using h_in z (by linarith))
            (2 * h) ⟨by linarith [hh.1], by linarith⟩
          calc (chordal k w).real {c | enters c (Metric.ball y h)}
              ≤ C_cap * (2 * h) ^ a_cap := hstep1.trans hstep2
            _ = (C_cap * 2 ^ a_cap) * h ^ a_cap := by rw [Real.mul_rpow two_pos.le hh.1.le]; ring
            _ ≤ C_disk * h ^ a_cap := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hh.1.le _)
        · -- `s_in = .right`, `y.im = 0`: direct application of `hCapPow`!
          have hyim : y.im = 0 := by simpa [R', bankCoord, Side.select] using hyb
          have hsub_app : {c | enters c (Metric.ball y h)} ⊆ N9_2.approaches (Real.exp y.re) (2 * h) := by
            rintro c ⟨z, ⟨_, hz_tr⟩, hz_ball⟩
            have hz_ball' : ‖z - (y.re : ℂ)‖ < h := by
              have hyr : y = (y.re : ℂ) := Complex.ext rfl (by simpa using hyim)
              rwa [← hyr, ← dist_eq_norm, ← Metric.mem_ball]
            have hdiff : ‖Complex.exp z - (Real.exp y.re : ℂ)‖ < 2 * h * |Real.exp y.re| := by
              have hfac : Complex.exp z - (Real.exp y.re : ℂ) =
                  (Real.exp y.re : ℂ) * (Complex.exp (z - (y.re : ℂ)) - 1) := by
                rw [mul_sub, mul_one, ← Complex.ofReal_exp, ← Complex.exp_add]; ring_nf
              rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hexp_pos]
              have hle := norm_exp_sub_one_le (show ‖z - (y.re : ℂ)‖ < 1 / 16 by linarith)
              calc Real.exp y.re * ‖Complex.exp (z - (y.re : ℂ)) - 1‖
                  ≤ Real.exp y.re * (2 * ‖z - (y.re : ℂ)‖) := mul_le_mul_of_nonneg_left hle hexp_pos.le
                _ < Real.exp y.re * (2 * h) := by nlinarith
                _ = 2 * h * Real.exp y.re := by ring
            exact ⟨Complex.exp z, hz_tr, by rwa [Metric.mem_ball, dist_eq_norm]⟩
          have hstep1 : (chordal k w).real {c | enters c (Metric.ball y h)} ≤
              (chordal k w).real (N9_2.approaches (Real.exp y.re) (2 * h)) :=
            measureReal_mono hsub_app
          have hstep2 := hCapPow w hw (fun z hz => h_opp z hz) (Real.exp y.re) hexp_pos
            (fun z hz => h_in z hz.1) (fun z hz => h_in z (by linarith))
            (2 * h) ⟨by linarith [hh.1], by linarith⟩
          calc (chordal k w).real {c | enters c (Metric.ball y h)}
              ≤ C_cap * (2 * h) ^ a_cap := hstep1.trans hstep2
            _ = (C_cap * 2 ^ a_cap) * h ^ a_cap := by rw [Real.mul_rpow two_pos.le hh.1.le]; ring
            _ ≤ C_disk * h ^ a_cap := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hh.1.le _)
      · -- `1 / 16 ≤ h`: trivial bound `≤ 1 ≤ 16^a_cap * h^a_cap ≤ C_disk * h^a_cap`!
        push_neg at hh16
        have h1 : (1 : ℝ) ≤ 16 ^ a_cap * h ^ a_cap := by
          rw [← Real.mul_rpow (by norm_num) hh.1.le]
          exact Real.one_le_rpow (by linarith) ha_cap.le
        exact measureReal_le_one.trans (h1.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hh.1.le _)))
    -- Apply `h10_2` to the single-element family `fun (_ : Unit) => R'`!
    have hbd := (h10_2 k w hk hw (ι := Unit) (fun _ => R') E hE_pos.le hE_le1
      (fun _ => ⟨hR'_valid, hR'_disks⟩)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun F => by
        by_cases hne : F.Nonempty
        · have hF : F = {()} := by ext u; cases u; simpa using hne
          rw [hF]; simp [R']
        · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp [hE_pos.le])).2 hE_pos
    -- Inclusion: `{c | ((c.map f).finiteTrace ∩ ball x v).Nonempty} ⊆ {c | ∃ _ : Unit, enters c R'.area}`
    -- (true for every curve `c` with `c.trace ⊆ closure half`!)
    have hae_cl : ∀ᵐ c ∂chordal k w, c.trace ⊆ closure half := by
      have h1 : ∀ᵐ a ∂stageLaw k w, a.path.trace ⊆ closure half := by
        obtain ⟨e, X, hR, hLaw⟩ := N2_6.isStageLaw_stageLaw hk.1 hw.1
        rw [← hLaw.2]
        -- Even cleaner: `N3_2.ae_trace_subset` or direct `ae_map_of_ae` on `Stage.generated`
        have hgood := N3_2.ae_good (N2_6.isStageLaw_stageLaw hk.1 hw.1)
        refine hgood.mono fun a ha => ?_
        rw [PathMeasurable.path_eq_raw ha, N15_3G1Cut.trace_ofRaw]
        rintro _ ⟨u, rfl⟩
        rw [PathMeasurable.raw_apply, if_pos ha]
        -- `ha` gives `∀ t, a.fromTime t ∈ closure half`!
        exact ha.2.1 u
      -- Push along `Stage.path`
      unfold chordal
      exact ae_map_of_ae h1
    have hsub_ent : ∀ c : Curve, c.trace ⊆ closure half →
        ((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty →
        ∃ _ : Unit, enters c R'.area := fun c hcl ⟨w_pt, hw_tr, hw_ball⟩ => by
      -- `pt w_pt ∈ (c.map f).trace = f '' c.trace`, so `pt w_pt = f q` with `q ∈ c.trace ⊆ closure half`
      have htr_eq : (c.map f).trace = f '' c.trace := N17_2Chart.trace_map_eq f c
      have hw_img : pt w_pt ∈ f '' c.trace := htr_eq ▸ hw_tr
      obtain ⟨q, hqc, hfq⟩ := hw_img
      have hq_cl : q ∈ closure half := hcl hqc
      -- `q ∉ closure s_in.opp.physicalRay` since `f q = pt w_pt ∈ pt '' ball x v ⊆ pt '' ball x r`!
      have hq_not_opp : q ∉ closure s_in.opp.physicalRay := fun hqopp =>
        Set.disjoint_left.1 hdisj ⟨w_pt, Metric.ball_subset_ball (by linarith) hw_ball, rfl⟩
          ⟨q, hqopp, hfq⟩
      have hq_np : q ≠ pole := fun hp => hq_not_opp (hp ▸ hpole_opp)
      have hq_n0 : q ≠ pt 0 := fun h0 => hq_not_opp (h0 ▸ h0_opp)
      let u : ℂ := value q
      have hu_pt : pt u = q := N17_2Chart.pt_value hq_np
      have hu_ne0 : u ≠ 0 := fun h0 => hq_n0 (by rw [← hu_pt, h0]; rfl)
      have hu_im : 0 ≤ u.im := by
        by_contra hlt; push_neg at hlt
        have hopen : IsOpen (pt '' {ζ : ℂ | ζ.im < 0}) :=
          OnePoint.isOpenMap_coe _ (isOpen_lt continuous_im continuous_const)
        have hdisjH : Disjoint (pt '' {ζ : ℂ | ζ.im < 0}) half := by
          rw [Set.disjoint_left]; rintro _ ⟨ζ₁, h₁, rfl⟩ ⟨ζ₂, h₂, h12⟩
          have := OnePoint.coe_injective h12; subst this; linarith
        exact Set.disjoint_left.1 (hdisjH.closure_right hopen) ⟨u, hlt, hu_pt⟩ hq_cl
      let z_log : ℂ := Complex.log u
      have hz_Scl : z_log ∈ Sclosed := ⟨Complex.arg_nonneg_iff.2 hu_im, Complex.arg_le_pi u⟩
      have hz_exp : Complex.exp z_log = u := Complex.exp_log hu_ne0
      refine ⟨(), z_log, ⟨hz_Scl, by show pt (Complex.exp z_log) ∈ c.trace; rwa [hz_exp, hu_pt]⟩,
        hz_Scl, ?_⟩
      rw [hz_exp, hu_pt, hfq]
      exact ⟨w_pt, Metric.ball_subset_closedBall hw_ball, rfl⟩
    have hmeas_le : (chordal k w).real {c | ((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty} ≤
        (chordal k w).real {c | ∃ _ : Unit, enters c R'.area} := by
      rw [Measure.real_def, Measure.real_def]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [hae_cl] with c hcl hhit
      exact hsub_ent c hcl hhit
    -- Algebraic simplification: `K_10 * exp(-c_10 / E) = K_10 * (8/3)^c₀ * (v/r)^c₀ ≤ K₀ * (v/r)^c₀`!
    have hexp_eq : K_10 * Real.exp (-c_10 / E) = (K_10 * (8 / 3 : ℝ) ^ c₀) * (v / r) ^ c₀ := by
      have hdiv : -c_10 / E = -c₀ * L₀ := by
        dsimp only [E, c₀]; field_simp [(by positivity : (9 * π / 2 : ℝ) ≠ 0), hL₀.ne']; ring
      rw [hdiv, mul_comm (-c₀) L₀, show L₀ * (-c₀) = Real.log (3 * r / (8 * v)) * (-c₀) from rfl,
        ← Real.rpow_def_of_pos (by positivity : 0 < 3 * r / (8 * v)),
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      have hfac : 8 * v / (3 * r) = (8 / 3 : ℝ) * (v / r) := by ring
      rw [hfac, Real.mul_rpow (by positivity) (by positivity)]; ring
    calc (chordal k w).real {c | ((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty}
        ≤ (chordal k w).real {c | ∃ _ : Unit, enters c R'.area} := hmeas_le
      _ ≤ K_10 * Real.exp (-c_10 / E) := hbd
      _ = (K_10 * (8 / 3 : ℝ) ^ c₀) * (v / r) ^ c₀ := hexp_eq
      _ ≤ K₀ * (v / r) ^ c₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)

/-- Composition of two `OpenStripMap`s is an `OpenStripMap` onto the image window `localCoord f '' points V`. -/
theorem openStripMap_comp {f g : SphereMap} {U V : Window}
    (hf : OpenStripMap f U) (hg : OpenStripMap g V)
    (hg_cl : MapsTo g (closure half) (closure half)) :
    ∃ W : Window, points W = localCoord f '' points V ∧ points W ⊆ points U ∧ OpenStripMap (f ∘ g) W := by
  -- `localCoord f` is an open map on `H` (holomorphic injective on open `H`), so `localCoord f '' points V` is open!
  have hopen_img : IsOpen (localCoord f '' points V) := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨z, hzV, rfl⟩
    have hzH : z ∈ QuantumZipper.H := hg.sub_H hzV
    have hderiv_ne : deriv (localCoord f) z ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hf.conf.1 hf.conf.2.2.1 hzH
    have hstrict : HasStrictDerivAt (localCoord f) (deriv (localCoord f) z) z :=
      (hf.conf.1.analyticAt (QuantumZipper.isOpen_H.mem_nhds hzH)).hasStrictDerivAt
    exact hstrict.map_nhds_eq_of_equiv hderiv_ne ▸ image_mem_map (V.isOpen.mem_nhds hzV)
  let W : Window := ⟨localCoord f '' points V, hopen_img⟩
  have hWU : points W ⊆ points U := by
    rintro _ ⟨z, hzV, rfl⟩; exact hf.conf.2.1 (hg.sub_H hzV)
  have hpt_fg : ∀ z ∈ QuantumZipper.H, (f ∘ g) (pt z) = pt (localCoord f (localCoord g z)) := fun z hz => by
    simp only [Function.comp_apply, hg.pt_eq z hz, hf.pt_eq _ (hg.sub_H (hg.conf.2.1 hz))]
  have hlc_fg : ∀ z ∈ QuantumZipper.H, localCoord (f ∘ g) z = localCoord f (localCoord g z) := fun z hz => by
    show value ((f ∘ g) (pt z)) = _; rw [hpt_fg z hz]; rfl
  refine ⟨W, rfl, hWU, hWU.trans hf.sub_H, hf.cont.comp hg.cont hg_cl, fun z hz => by
    rw [hpt_fg z hz, hlc_fg z hz], ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    have hda : DifferentiableAt ℂ (fun u => localCoord f (localCoord g u)) z :=
      (hf.conf.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hg.sub_H (hg.conf.2.1 hz)))).comp z
        (hg.conf.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz))
    have hev : localCoord (f ∘ g) =ᶠ[𝓝 z] fun u => localCoord f (localCoord g u) := by
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with u hu; exact hlc_fg u hu
    exact (hda.congr_of_eventuallyEq hev).differentiableWithinAt
  · intro z hz; rw [hlc_fg z hz]; exact ⟨localCoord g z, hg.conf.2.1 hz, rfl⟩
  · intro z₁ h₁ z₂ h₂ heq
    rw [hlc_fg z₁ h₁, hlc_fg z₂ h₂] at heq
    exact hg.conf.2.2.1 h₁ h₂ (hf.conf.2.2.1 (hg.sub_H (hg.conf.2.1 h₁)) (hg.sub_H (hg.conf.2.1 h₂)) heq)
  · rintro _ ⟨u, huV, rfl⟩
    obtain ⟨z, hzH, hgu⟩ := hg.conf.2.2.2 huV
    exact ⟨z, hzH, by rw [hlc_fg z hzH, hgu]⟩

theorem strip_crossing_bound (k : ℝ) (hk : ordinary k) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K₀ c₀ : ℝ, 0 < K₀ ∧ 0 < c₀ ∧
    ∀ (w : Word) (s_in : Side), w.ready →
      (∀ z, 0 ≤ z → avoid k ≤ w.cum s_in z) →
      (∀ z, 0 ≤ z → w.cum s_in.opp z ≤ B) →
      ∀ (U : Window) (f : SphereMap) (a b : Sph),
      points U ⊆ QuantumZipper.H → StripChart f (onSphere U) a b →
      ∀ (x : ℂ) (v r : ℝ), x ∉ points U → 0 < v → 0 < r → v < r / 4 →
      Disjoint (pt '' Metric.ball x r) (f '' closure s_in.opp.physicalRay) →
      (chordal k w).real {c | ((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty} ≤
        K₀ * (v / r) ^ c₀ := by
  obtain ⟨K₀, c₀, hK₀, hc₀, h⟩ := strip_crossing_bound_open k hk B hB
  exact ⟨K₀, c₀, hK₀, hc₀, fun w s_in hw h_in h_opp U f a b hUH hf =>
    h w s_in hw h_in h_opp U f (openStripMap_of_stripChart hUH hf)⟩

end IGBlueprint.Lib.N9_3StripCrossing
