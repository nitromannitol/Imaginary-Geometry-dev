import QuantumZipper.Field.Sample
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Node 76.1 Standalone Acyclic Potential & Coarse-Radius Interfaces

Lightweight leaf module exporting the shared definitions for `board2/advisor/answers/008.md` §4
so both lead's actual covariance/compact-potential modules and N1's free-window transfer modules
can import them acyclically with zero duplicate definitions:

- `IGBlueprint.Lib.N76_1FreeWindowCore.coarseRad`, `safeDomain`, `clampProcess`
- `IGBlueprint.Lib.N76_1FreeTransferArea.concPot`, `areaDiff`, `areaDiffCov`
- `IGBlueprint.Lib.N76_1FreeTransferLength.unitI`, `lenDiff`, `lenDiffCov`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Function Complex
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N76_1FreeWindowCore

variable {X : Type*} [MetricSpace X]

/-- Continuous positive coarse radius `R(x) = (1/2) * min(1, dist(x, Dᶜ))`. -/
def coarseRad (D : Set X) (x : X) : ℝ :=
  (1 / 2 : ℝ) * min 1 (Metric.infDist x Dᶜ)

theorem continuous_coarseRad (D : Set X) : Continuous (coarseRad D) :=
  continuous_const.mul (continuous_const.min (Metric.continuous_infDist_pt Dᶜ))

theorem coarseRad_le_half (D : Set X) (x : X) : coarseRad D x ≤ 1 / 2 := by
  unfold coarseRad
  linarith [min_le_left (1 : ℝ) (Metric.infDist x Dᶜ)]

theorem coarseRad_pos {D : Set X} (hDo : IsOpen D) (hDc : Dᶜ.Nonempty) {x : X} (hx : x ∈ D) :
    0 < coarseRad D x := by
  unfold coarseRad
  have h1 : 0 < Metric.infDist x Dᶜ :=
    (hDo.isClosed_compl.notMem_iff_infDist_pos hDc).1 (by simpa using hx)
  exact mul_pos (by norm_num) (lt_min one_pos h1)

theorem closedBall_coarseRad_subset {D : Set X} (hDo : IsOpen D) (hDc : Dᶜ.Nonempty)
    {x : X} (hx : x ∈ D) : Metric.closedBall x (coarseRad D x) ⊆ D := by
  intro y hy
  by_contra hyc
  have hinf : Metric.infDist x Dᶜ ≤ dist x y := Metric.infDist_le_dist_of_mem hyc
  have hdy : dist x y ≤ coarseRad D x := by
    rw [dist_comm]; exact Metric.mem_closedBall.1 hy
  have hpos : 0 < Metric.infDist x Dᶜ :=
    (hDo.isClosed_compl.notMem_iff_infDist_pos hDc).1 (by simpa using hx)
  have hle : coarseRad D x ≤ (1 / 2 : ℝ) * Metric.infDist x Dᶜ := by
    unfold coarseRad
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  linarith

/-- Safe domain `{(x, r) | x ∈ D ∧ 0 < r ≤ coarseRad D x}` where `closedBall x r ⊆ D`. -/
def safeDomain (D : Set X) : Set (X × ℝ) :=
  {p | p.1 ∈ D ∧ 0 < p.2 ∧ p.2 ≤ coarseRad D p.1}

/-- Clamped process `clampProcess D Y (x, r) := Y (x, min r (coarseRad D x))`, which stays
inside `safeDomain D` for every `(x, r) ∈ D ×ˢ Ioi 0`. -/
def clampProcess (D : Set X) (Y : X × ℝ → ℝ) (p : X × ℝ) : ℝ :=
  Y (p.1, min p.2 (coarseRad D p.1))

theorem clampProcess_eq_of_le (D : Set X) (Y : X × ℝ → ℝ) {x : X} {r : ℝ}
    (hr : r ≤ coarseRad D x) : clampProcess D Y (x, r) = Y (x, r) := by
  simp [clampProcess, min_eq_left hr]

theorem continuousOn_clampProcess {D : Set X} (hDo : IsOpen D) (hDc : Dᶜ.Nonempty)
    {Y : X × ℝ → ℝ} (hYc : ContinuousOn Y (safeDomain D)) :
    ContinuousOn (clampProcess D Y) (D ×ˢ Ioi 0) :=
  hYc.comp
    (continuous_fst.prodMk (continuous_snd.min ((continuous_coarseRad D).comp continuous_fst))).continuousOn
    fun p hp => ⟨hp.1, lt_min hp.2 (coarseRad_pos hDo hDc hp.1), min_le_right _ _⟩

theorem exists_pos_le_coarseRad_on_compact {D : Set X} (hDo : IsOpen D) (hDc : Dᶜ.Nonempty)
    {K : Set X} (hKc : IsCompact K) (hKD : K ⊆ D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ coarseRad D x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ hx => hx.elim⟩
  · obtain ⟨x₀, hx₀K, hx₀min⟩ := hKc.exists_isMinOn hne (continuous_coarseRad D).continuousOn
    exact ⟨coarseRad D x₀, coarseRad_pos hDo hDc (hKD hx₀K), fun x hx => hx₀min hx⟩

end IGBlueprint.Lib.N76_1FreeWindowCore

namespace IGBlueprint.Lib.N76_1FreeTransferArea

open N76_1FreeWindowCore QuantumZipper

/-- Concentric-circle potential `H_{x, r, R}(y) = log (max R ‖x - y‖) - log (max r ‖x - y‖)`. -/
def concPot (x : ℂ) (r R : ℝ) (y : ℂ) : ℝ :=
  Real.log (max R ‖x - y‖) - Real.log (max r ‖x - y‖)

theorem continuous_concPot (x : ℂ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    Continuous (concPot x r R) := by
  unfold concPot
  have hc : Continuous (fun y : ℂ => ‖x - y‖) := (continuous_const.sub continuous_id).norm
  exact ((continuous_const.max hc).log fun _ => (hR.trans_le (le_max_left _ _)).ne').sub
    ((continuous_const.max hc).log fun _ => (hr.trans_le (le_max_left _ _)).ne')

theorem concPot_eq_zero_of_le {r R : ℝ} (hrR : r ≤ R) (x y : ℂ) (hy : R ≤ ‖x - y‖) :
    concPot x r R y = 0 := by
  unfold concPot
  rw [max_eq_right hy, max_eq_right (hrR.trans hy), sub_self]

theorem concPot_eq_log_div_of_le {r R : ℝ} (hrR : r ≤ R) (x y : ℂ) (hy : ‖x - y‖ ≤ r) :
    concPot x r R y = Real.log R - Real.log r := by
  unfold concPot
  rw [max_eq_left (hy.trans hrR), max_eq_left hy]

theorem hasCompactSupport_concPot {r R : ℝ} (hrR : r ≤ R) (x : ℂ) :
    HasCompactSupport (concPot x r R) := by
  refine HasCompactSupport.intro (isCompact_closedBall x R) fun y hy => ?_
  apply concPot_eq_zero_of_le hrR
  have h : R < dist y x := lt_of_not_ge fun hc => hy (Metric.mem_closedBall.2 hc)
  rw [dist_comm, dist_eq_norm] at h
  exact h.le

/-- Coarse-radius subtracted process `𝒟 Y (x, r) = Y (x, min r (R x)) - Y (x, R x)` on `U`. -/
def areaDiff (U : Set ℂ) (Y : ℂ × ℝ → ℝ) (p : ℂ × ℝ) : ℝ :=
  Y (p.1, min p.2 (coarseRad U p.1)) - Y (p.1, coarseRad U p.1)

/-- Explicit covariance formula `(4)` for `areaDiff U` (`k = 1`). -/
def areaDiffCov (U : Set ℂ) (p q : ℂ × ℝ) : ℝ :=
  let r' := min p.2 (coarseRad U p.1)
  let R₁ := coarseRad U p.1
  let s' := min q.2 (coarseRad U q.1)
  let R₂ := coarseRad U q.1
  (∫ w, concPot p.1 r' R₁ w ∂circleUnif q.1 s') -
    (∫ w, concPot p.1 r' R₁ w ∂circleUnif q.1 R₂)

/-- Every continuous function on `ℂ` is integrable under `circleUnif z ε`. -/
theorem integrable_circleUnif {f : ℂ → ℝ} (hf : Continuous f) (z : ℂ) (ε : ℝ) :
    Integrable f (circleUnif z ε) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall z |ε|).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable M ?_
  unfold circleUnif
  rw [ae_iff, Measure.smul_apply, smul_eq_mul]
  have h0 : Measure.map (circleMap z ε) (volume.restrict (Ico 0 (2 * π)))
      {a | ¬ ‖f a‖ ≤ M} = 0 := by
    have hm_set : MeasurableSet {a : ℂ | ¬ ‖f a‖ ≤ M} :=
      (isClosed_le hf.norm continuous_const).measurableSet.compl
    rw [Measure.map_apply (measurable_circleMap z ε) hm_set]
    have hempty : circleMap z ε ⁻¹' {a | ¬ ‖f a‖ ≤ M} = ∅ := by
      ext θ
      simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false, not_not]
      refine hM (circleMap z ε θ) ?_
      rw [Metric.mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero]
    rw [hempty, measure_empty]
  rw [h0, mul_zero]

/-- Translation of `circleUnif`: `circleUnif (z + c) r = (circleUnif z r).map (· + c)`. -/
theorem circleUnif_add_right (z c : ℂ) (r : ℝ) :
    circleUnif (z + c) r = (circleUnif z r).map (· + c) := by
  unfold circleUnif
  have hmc : Measurable (fun x : ℂ => x + c) := (continuous_id.add continuous_const).measurable
  ext s hs
  rw [Measure.map_apply hmc hs, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply (measurable_circleMap (z + c) r) hs,
    Measure.map_apply (measurable_circleMap z r) (hmc hs)]
  congr 2
  ext θ
  simp [circleMap, add_assoc, add_comm, add_left_comm]

/-- A.e. support of `circleUnif z r` lies on the circle `‖w - z‖ = r` for `r > 0`. -/
theorem ae_circleUnif_norm_sub (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ w ∂circleUnif z r, ‖w - z‖ = r := by
  unfold circleUnif
  rw [ae_iff, Measure.smul_apply, smul_eq_mul]
  have h0 : Measure.map (circleMap z r) (volume.restrict (Ico 0 (2 * π)))
      {w | ¬ ‖w - z‖ = r} = 0 := by
    have hm_set : MeasurableSet {w : ℂ | ¬ ‖w - z‖ = r} :=
      (isClosed_eq (continuous_id.sub continuous_const).norm continuous_const).measurableSet.compl
    rw [Measure.map_apply (measurable_circleMap z r) hm_set]
    have hempty : circleMap z r ⁻¹' {w | ¬ ‖w - z‖ = r} = ∅ := by
      ext θ
      simp [circleMap_sub_center, abs_of_pos hr]
    rw [hempty, measure_empty]
  rw [h0, mul_zero]

end IGBlueprint.Lib.N76_1FreeTransferArea

namespace IGBlueprint.Lib.N76_1FreeTransferLength

open N76_1FreeWindowCore N76_1FreeTransferArea QuantumZipper

/-- Open unit interval `I = (-1, 1)`. -/
def unitI : Set ℝ := Ioo (-1 : ℝ) 1

theorem isOpen_unitI : IsOpen unitI := isOpen_Ioo

theorem nonempty_unitI : unitI.Nonempty := ⟨0, by norm_num [unitI]⟩

theorem compl_nonempty_unitI : unitIᶜ.Nonempty := ⟨2, by norm_num [unitI]⟩

/-- Coarse-radius subtracted boundary process `𝒟 Y (x, r) = Y (x, min r (R x)) - Y (x, R x)` on `unitI`. -/
def lenDiff (Y : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Y (p.1, min p.2 (coarseRad unitI p.1)) - Y (p.1, coarseRad unitI p.1)

/-- Explicit covariance formula `(4)` for `lenDiff` (`k = 2`). -/
def lenDiffCov (p q : ℝ × ℝ) : ℝ :=
  let r' := min p.2 (coarseRad unitI p.1)
  let R₁ := coarseRad unitI p.1
  let s' := min q.2 (coarseRad unitI q.1)
  let R₂ := coarseRad unitI q.1
  2 * ((∫ w, concPot (p.1 : ℂ) r' R₁ w ∂circleUnif (q.1 : ℂ) s') -
    (∫ w, concPot (p.1 : ℂ) r' R₁ w ∂circleUnif (q.1 : ℂ) R₂))

end IGBlueprint.Lib.N76_1FreeTransferLength
