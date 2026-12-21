import IGBlueprint.Lib.N24_1TargetDiff
import IGBlueprint.Lib.N2_2PTest
import InteractingSLE.GFF.LocalSets.Truncation
import InteractingSLE.GFF.LocalSets.AbsContBoundary

/-! # Node 24.1: Smooth radial cutoff `openingShift` and its `H_0^1(ℍ)` approximation

Construct the smooth radial bump `openingCutoff o` equal to `1` on `closedBall 0 (2 * o.R)`
and supported in `ball 0 (3 * o.R)`, and the shift function
`openingShift o q b := openingCutoff o * targetDiff (o.a.strength q) b o.z`.

Using `InteractingSLE.GFF.exists_dirichlet_approx` on `V' = H ∩ ball 0 (4 * o.R)` with
`U' = ball 0 (3 * o.R)`, produce an explicit sequence `openingShiftTest o q b hR hz : ℕ → HTest`
(with `zsSub` counterpart `openingShiftZs`) such that:
1. `energy H (g n) → v` for some `v : ℝ`;
2. `energy H (g m - g n) → 0`;
3. `∫ g n * φ → ∫ openingShift o q b * φ` for every `φ : HTest`;
4. `dirPair H (g n) φ → ∫ openingShift o q b * dirTest φ` for every `φ : HTest`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_1

open IGBlueprint InteractingSLE InteractingSLE.GFF LQGMetric

/-! ### Smooth radial cutoff on `ball 0 (3 * o.R)` equal to `1` on `closedBall 0 (2 * o.R)` -/

/-- Smooth radial cutoff equal to `1` on `closedBall 0 (2 * o.R)` and vanishing outside
`ball 0 (5 * o.R / 2) ⊂ ball 0 (3 * o.R)`. -/
def openingCutoff (o : Opening) (w : ℂ) : ℝ :=
  Real.smoothTransition (((25 / 4 : ℝ) * o.R ^ 2 - ‖w‖ ^ 2) / ((9 / 4 : ℝ) * o.R ^ 2))

theorem contDiff_openingCutoff (o : Opening) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (openingCutoff o) := by
  have hnsq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℂ => ‖w‖ ^ 2) := by
    have heq : (fun w : ℂ => ‖w‖ ^ 2) = fun w : ℂ => w.re ^ 2 + w.im ^ 2 := by
      funext w
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    exact ((Complex.reCLM.contDiff).pow 2).add ((Complex.imCLM.contDiff).pow 2)
  unfold openingCutoff
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnsq).div_const _)

theorem openingCutoff_eq_one_of_norm_le {o : Opening} (hR : 0 < o.R) {w : ℂ}
    (hw : ‖w‖ ≤ 2 * o.R) : openingCutoff o w = 1 := by
  unfold openingCutoff
  apply Real.smoothTransition.one_of_one_le
  have hsq : ‖w‖ ^ 2 ≤ 4 * o.R ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg w) hw 2
    nlinarith
  rw [one_le_div (by positivity)]
  linarith

theorem openingCutoff_eq_zero_of_norm_ge {o : Opening} (hR : 0 < o.R) {w : ℂ}
    (hw : 5 * o.R / 2 ≤ ‖w‖) : openingCutoff o w = 0 := by
  unfold openingCutoff
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : (25 / 4 : ℝ) * o.R ^ 2 ≤ ‖w‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 5 * o.R / 2) hw 2
    nlinarith
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem tsupport_openingCutoff_subset {o : Opening} (hR : 0 < o.R) :
    tsupport (openingCutoff o) ⊆ Metric.ball (0 : ℂ) (3 * o.R) := by
  have hsub : tsupport (openingCutoff o) ⊆ Metric.closedBall (0 : ℂ) (5 * o.R / 2) := by
    refine closure_minimal (fun w hw => ?_) isClosed_closedBall
    rw [Function.mem_support] at hw
    by_contra hnot
    have hgt : 5 * o.R / 2 < ‖w‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
    exact hw (openingCutoff_eq_zero_of_norm_ge hR hgt.le)
  exact hsub.trans (Metric.closedBall_subset_ball (by linarith))

theorem hasCompactSupport_openingCutoff {o : Opening} (hR : 0 < o.R) :
    HasCompactSupport (openingCutoff o) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (3 * o.R))
    (subset_tsupport (openingCutoff o) |>.trans ((tsupport_openingCutoff_subset hR).trans
      Metric.ball_subset_closedBall))

/-! ### The shift `openingShift = openingCutoff * targetDiff` and its `H_0^1(ℍ)` sequence -/

/-- The smooth shift `φ = χ * d_0`, equal to `targetDiff (o.a.strength q) b o.z` on `hCap (2 * o.R)`
and vanishing on `ℝ` and outside `ball 0 (3 * o.R)`. -/
def openingShift (o : Opening) (q b : ℝ) (w : ℂ) : ℝ :=
  openingCutoff o w * targetDiff (o.a.strength q) b o.z w

theorem openingShift_eq_targetDiff {o : Opening} (hR : 0 < o.R) (q b : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ 2 * o.R) :
    openingShift o q b w = targetDiff (o.a.strength q) b o.z w := by
  unfold openingShift
  rw [openingCutoff_eq_one_of_norm_le hR hw, one_mul]

theorem openingShift_eq_targetDiff_on_hCap {o : Opening} (hR : 0 < o.R) (q b : ℝ) {w : ℂ}
    (hw : w ∈ points (hCap (2 * o.R))) :
    openingShift o q b w = targetDiff (o.a.strength q) b o.z w := by
  have hopen : IsOpen (halfDisk (2 * o.R)) := QuantumZipper.isOpen_H.inter isOpen_ball
  have hw' : w ∈ halfDisk (2 * o.R) := by simpa [points, hCap, win, hopen.interior_eq] using hw
  have hnorm : ‖w‖ < 2 * o.R := by simpa [Metric.mem_ball, dist_zero_right] using hw'.2
  exact openingShift_eq_targetDiff hR q b hnorm.le

theorem continuous_openingShift {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) (q b : ℝ) :
    Continuous (openingShift o q b) := by
  have hz_pos : 0 < o.z.im := by linarith
  have hharm := harmonicOnNhd_targetDiff (o.a.strength q) b hz_pos
  have hcont_td : ContinuousOn (targetDiff (o.a.strength q) b o.z) (Metric.ball (0 : ℂ) o.z.im) :=
    (contDiffOn_of_harmonicOnNhd (n := 0) hharm).continuousOn
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w ∈ Metric.ball (0 : ℂ) (3 * o.R)
  · have hwB : w ∈ Metric.ball (0 : ℂ) o.z.im := Metric.ball_subset_ball (by linarith) hw
    exact (contDiff_openingCutoff o).continuous.continuousAt.mul
      (hcont_td.continuousAt (isOpen_ball.mem_nhds hwB))
  · have hns : w ∉ tsupport (openingCutoff o) := fun h => hw (tsupport_openingCutoff_subset hR h)
    have hev : openingShift o q b =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hns] with y hy
      simp [openingShift, hy]
    exact continuousAt_const.congr hev.symm

theorem locallyIntegrableOn_openingShift {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    (q b : ℝ) : LocallyIntegrableOn (openingShift o q b) (points hWin) :=
  (continuous_openingShift hR hz q b).continuousOn.locallyIntegrableOn
    QuantumZipper.isOpen_H.measurableSet

/-! ### Truncated `HTest` approximation via `InteractingSLE.GFF.Truncation` -/

private def truncDom (o : Opening) : Set ℂ :=
  QuantumZipper.H ∩ Metric.ball (0 : ℂ) (4 * o.R)

private theorem truncDom_isOpen (o : Opening) : IsOpen (truncDom o) :=
  QuantumZipper.isOpen_H.inter isOpen_ball

private theorem truncDom_harmonic {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) (q b : ℝ) :
    InnerProductSpace.HarmonicOnNhd (targetDiff (o.a.strength q) b o.z) (truncDom o) := by
  have hz_pos : 0 < o.z.im := by linarith
  refine (harmonicOnNhd_targetDiff (o.a.strength q) b hz_pos).mono ?_
  exact inter_subset_right.trans (Metric.ball_subset_ball (by linarith))

private theorem truncDom_bdry_zero {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) (q b : ℝ) :
    ∀ w ∈ frontier (truncDom o) ∩ Metric.ball (0 : ℂ) (3 * o.R),
      Tendsto (targetDiff (o.a.strength q) b o.z) (𝓝[truncDom o] w) (𝓝 0) := by
  intro w ⟨hwf, hw3⟩
  have hz_pos : 0 < o.z.im := by linarith
  have hw4 : w ∈ Metric.ball (0 : ℂ) (4 * o.R) := Metric.ball_subset_ball (by linarith) hw3
  have hwB : w ∈ Metric.ball (0 : ℂ) o.z.im := Metric.ball_subset_ball (by linarith) hw3
  -- Since `w ∈ ball 0 (4 * o.R)` and `w ∈ frontier (H ∩ ball 0 (4 * o.R))`, we must have `w.im = 0`!
  have hw_im : w.im = 0 := by
    have hnot : w ∉ truncDom o := by
      rw [frontier, (truncDom_isOpen o).interior_eq] at hwf
      exact hwf.2
    have hnotH : ¬ 0 < w.im := fun hpos => hnot ⟨hpos, hw4⟩
    have hcl : w ∈ closure QuantumZipper.H :=
      closure_mono inter_subset_left hwf.1
    rw [InteractingSLE.closure_H] at hcl
    exact le_antisymm (not_lt.1 hnotH) hcl
  have hw_real : w = (w.re : ℂ) := Complex.ext rfl (by simp [hw_im])
  have htd0 : targetDiff (o.a.strength q) b o.z w = 0 := by
    rw [hw_real]; exact targetDiff_real (o.a.strength q) b hz_pos w.re
  have hcont : ContinuousAt (targetDiff (o.a.strength q) b o.z) w :=
    ((contDiffOn_of_harmonicOnNhd (n := 0)
      (harmonicOnNhd_targetDiff (o.a.strength q) b hz_pos)).continuousOn).continuousAt
      (isOpen_ball.mem_nhds hwB)
  rw [← htd0]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- The `n`-th smooth compactly supported approximant to `openingShift o q b` in `MarkovZB.zsSub H`. -/
def openingShiftZs (o : Opening) (q b : ℝ) (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    (n : ℕ) : LQGMetric.MarkovZB.zsSub (hWin : Set ℂ) :=
  let V := truncDom o
  let u := targetDiff (o.a.strength q) b o.z
  let χ := openingCutoff o
  let hV := truncDom_isOpen o
  let hu := truncDom_harmonic hR hz q b
  let hbd := truncDom_bdry_zero hR hz q b
  let hχU := tsupport_openingCutoff_subset hR
  have hcu : ContinuousOn u V := (contDiffOn_of_harmonicOnNhd (n := 0) hu).continuousOn
  ⟨truncCutoff V u χ (epsSeq n),
    contDiff_truncCutoff hV hu hbd hχU (contDiff_openingCutoff o) (epsSeq_pos n),
    hasCompactSupport_truncCutoff (hasCompactSupport_openingCutoff hR) _,
    (tsupport_truncCutoff_subset hV hcu hbd hχU (epsSeq_pos n)).trans inter_subset_left⟩

/-- The `n`-th approximant packaged as an `HTest`. -/
def openingShiftTest (o : Opening) (q b : ℝ) (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    (n : ℕ) : HTest :=
  ⟨(openingShiftZs o q b hR hz n : ℂ → ℝ),
    (openingShiftZs o q b hR hz n).2.1,
    (openingShiftZs o q b hR hz n).2.2.1,
    (openingShiftZs o q b hR hz n).2.2.2⟩

theorem openingShiftTest_coe (o : Opening) (q b : ℝ) (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    (n : ℕ) :
    (openingShiftTest o q b hR hz n : ℂ → ℝ) =
      truncCutoff (truncDom o) (targetDiff (o.a.strength q) b o.z) (openingCutoff o) (epsSeq n) :=
  rfl

/-- `openingShiftTest` converges to `openingShift` in Dirichlet energy on `ℍ` and in pairing
against every `HTest` and every `dirTest φ`. -/
theorem openingShiftTest_spec (o : Opening) (q b : ℝ) (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) :
    let g := openingShiftTest o q b hR hz
    (∃ v : ℝ, Tendsto (fun n => energy QuantumZipper.H (g n)) atTop (𝓝 v)) ∧
    Tendsto (fun p : ℕ × ℕ => energy QuantumZipper.H (fun z => g p.1 z - g p.2 z)) atTop (𝓝 0) ∧
    (∀ φ : HTest, Tendsto (fun n => ∫ z, g n z * φ z) atTop
      (𝓝 (∫ z, openingShift o q b z * φ z))) ∧
    (∀ φ : HTest, Tendsto (fun n => dirPair QuantumZipper.H (g n) φ) atTop
      (𝓝 (∫ z, openingShift o q b z * dirTest φ z))) := by
  intro g
  let V := truncDom o
  let u := targetDiff (o.a.strength q) b o.z
  let χ := openingCutoff o
  have hV := truncDom_isOpen o
  have hu := truncDom_harmonic hR hz q b
  have hbd := truncDom_bdry_zero hR hz q b
  have hχU := tsupport_openingCutoff_subset hR
  have hcu : ContinuousOn u V := (contDiffOn_of_harmonicOnNhd (n := 0) hu).continuousOn
  obtain ⟨v, hv, hw, hpair⟩ := exists_dirichlet_approx hV hu hbd hχU
    (contDiff_openingCutoff o) (hasCompactSupport_openingCutoff hR)
  have hsupp : ∀ n, tsupport (g n : ℂ → ℝ) ⊆ V := fun n =>
    tsupport_truncCutoff_subset hV hcu hbd hχU (epsSeq_pos n)
  have henergy_eq : ∀ n, energy QuantumZipper.H (g n) = energy V (g n) := fun n =>
    (N2_2Integrand.energy_eq (hsupp n) inter_subset_left).symm
  have henergy_sub_eq : ∀ p : ℕ × ℕ,
      energy QuantumZipper.H (fun z => g p.1 z - g p.2 z) =
      energy V (fun z => g p.1 z - g p.2 z) := fun p => by
    have hs : tsupport (fun z => g p.1 z - g p.2 z) ⊆ V :=
      (tsupport_sub (g p.1 : ℂ → ℝ) (g p.2 : ℂ → ℝ)).trans (union_subset (hsupp p.1) (hsupp p.2))
    exact (N2_2Integrand.energy_eq hs inter_subset_left).symm
  have hind_eq : ∀ φ : HTest,
      (∫ z, χ z * V.indicator u z * φ z) = ∫ z, openingShift o q b z * φ z := by
    intro φ
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hχz : χ z = 0
    · simp [openingShift, χ, hχz]
    · by_cases hφz : φ z = 0
      · simp [hφz]
      · have hzH : z ∈ QuantumZipper.H := φ.tsupport_subset (subset_tsupport _ hφz)
        have hz3 : z ∈ Metric.ball (0 : ℂ) (3 * o.R) := hχU (subset_tsupport _ hχz)
        have hzV : z ∈ V := ⟨hzH, Metric.ball_subset_ball (by linarith) hz3⟩
        simp [openingShift, χ, u, Set.indicator_of_mem hzV]
  have hpair_H : ∀ φ : HTest, Tendsto (fun n => ∫ z, g n z * φ z) atTop
      (𝓝 (∫ z, openingShift o q b z * φ z)) := by
    intro φ
    rw [← hind_eq φ]
    exact hpair φ φ.continuous φ.hasCompactSupport
  refine ⟨⟨v, hv.congr fun n => by rw [← openingShiftTest_coe o q b hR hz n]; exact (henergy_eq n).symm⟩,
    hw.congr fun p => by rw [← openingShiftTest_coe o q b hR hz p.1, ← openingShiftTest_coe o q b hR hz p.2]; exact (henergy_sub_eq p).symm,
    hpair_H, fun φ => ?_⟩
  have hdp : ∀ n, dirPair QuantumZipper.H (g n) φ = ∫ z, g n z * dirTest φ z := fun n => by
    rw [show QuantumZipper.H = points hWin from rfl,
      ← N2_2Integrand.inner_covVec_dirTest QuantumZipper.isOpen_H subset_rfl
      (g n).tsupport_subset φ.tsupport_subset,
      N2_2Integrand.inner_covVec_dirTest_left QuantumZipper.isOpen_H subset_rfl
      (g n).tsupport_subset (dirTest φ)]
  simp_rw [hdp]
  exact hpair_H (dirTest φ)

end IGBlueprint.Lib.N24_1
