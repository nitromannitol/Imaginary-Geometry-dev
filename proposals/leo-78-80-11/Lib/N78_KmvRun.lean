import IGBlueprint.Lib.N78_KmvUnq
import IGBlueprint.Lib.N78_KmvPth

/-!
# Node 78.1: `flowMean` along a run is the limit of the means of the library

`run_of` : almost every stage of a coupling is a run of the word (`IsRunOf`), and so is the stage stopped before its end
(`run_stop`). `runMeanAt_stage` : the mean at a time in the words of `flowMean` is `N4_5W.stageMean`. `runMean_lim` : the value
`runMean` is the limit along the times before the closing time, whenever this limit exists.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Kmv

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N4_5ClosingMean IGBlueprint.Lib.N4_5L
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N18_1Fin (toClose)

local notation "QH" => QuantumZipper.H

variable {k : ℝ} {w : Word} {a : Stage} {T : ℝ≥0}

theorem run_of {q : ℝ} {b : ℝ≥0 → ℝ} (hF : Facts w a)
    (h : InteractingSLE.IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w) b a.life) :
    IsRunOf w a.path a := by
  obtain ⟨h0, hL0, hR0, -, -, -, -, hLW, hWR, -, hiL, hiR, -, hL, hR, hnL, hnR, -⟩ := h
  exact ⟨hF.frozen, hF.gen, ⟨h0, fun i t ht => ⟨hLW t ht i, hiL t ht i, hL t ht i⟩,
    fun i t ht => ⟨hWR t ht i, hiR t ht i, hR t ht i⟩, hL0, hR0, hnL, hnR⟩, rfl⟩

/-- The stage stopped before its end is a run which traces the stopped path. -/
theorem run_stop (hF : Facts w a) (h : IsRunOf w a.path a) (hT : (T : ℝ≥0∞) < a.life) :
    IsRunOf w (RootData.stopped a T).path (RootData.stopped a T) := by
  have hS := stop_facts hF hT
  obtain ⟨-, -, ⟨h0, hL, hR, hL0, hR0, hnL, hnR⟩, -⟩ := h
  have e : ∀ {t : ℝ≥0} {s : ℝ}, (t : ℝ≥0∞) < (RootData.stopped a T).life → s ∈ uIcc (0 : ℝ) t → min T s.toNNReal = s.toNNReal := by
    intro t s ht hs
    rw [uIcc_of_le t.coe_nonneg] at hs
    have ht' : t < T := ENNReal.coe_lt_coe.1 ht
    exact min_eq_right ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht'.le)
  refine ⟨hS.frozen, hS.gen, ⟨hS.zero, fun i t ht => ?_, fun i t ht => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩, rfl⟩
  · have ht' : t < T := ENNReal.coe_lt_coe.1 ht
    obtain ⟨h1, h2, h3⟩ := hL i t (ht.trans hT)
    have em : min T t = t := min_eq_right ht'.le
    refine ⟨?_, ?_, ?_⟩
    · show a.toDrive.left w i (min T t) ≤ a.W (min T t)
      rwa [em]
    · refine h2.congr fun s hs => ?_
      show _ = (a.W (min T s.toNNReal) - a.toDrive.left w i (min T s.toNNReal))⁻¹
      rw [e ht (uIoc_subset_uIcc hs)]
    · show a.toDrive.left w i (min T t) = w.xL i + ∫ s in (0 : ℝ)..t,
        2 / (a.toDrive.left w i (min T s.toNNReal) - a.W (min T s.toNNReal))
      rw [em, h3]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [e ht hs]
  · have ht' : t < T := ENNReal.coe_lt_coe.1 ht
    obtain ⟨h1, h2, h3⟩ := hR i t (ht.trans hT)
    have em : min T t = t := min_eq_right ht'.le
    refine ⟨?_, ?_, ?_⟩
    · show a.W (min T t) ≤ a.toDrive.right w i (min T t)
      rwa [em]
    · refine h2.congr fun s hs => ?_
      show _ = (a.W (min T s.toNNReal) - a.toDrive.right w i (min T s.toNNReal))⁻¹
      rw [e ht (uIoc_subset_uIcc hs)]
    · show a.toDrive.right w i (min T t) = w.xR i + ∫ s in (0 : ℝ)..t,
        2 / (a.toDrive.right w i (min T s.toNNReal) - a.W (min T s.toNNReal))
      rw [em, h3]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [e ht hs]
  · show a.toDrive.left w i (min T 0) = _
    rw [min_eq_right (zero_le : (0 : ℝ≥0) ≤ T)]; exact hL0 i
  · show a.toDrive.right w i (min T 0) = _
    rw [min_eq_right (zero_le : (0 : ℝ≥0) ≤ T)]; exact hR0 i
  · refine measure_mono_null ?_ (hnL i)
    rintro s ⟨hs, hst, h2⟩
    have h3 : a.W (min T s.toNNReal) = a.toDrive.left w i (min T s.toNNReal) := h2
    rw [min_eq_right (ENNReal.coe_lt_coe.1 hst).le] at h3
    exact ⟨hs, hst.trans hT, h3⟩
  · refine measure_mono_null ?_ (hnR i)
    rintro s ⟨hs, hst, h2⟩
    have h3 : a.W (min T s.toNNReal) = a.toDrive.right w i (min T s.toNNReal) := h2
    rw [min_eq_right (ENNReal.coe_lt_coe.1 hst).le] at h3
    exact ⟨hs, hst.trans hT, h3⟩

/-- The mean at a time, in the words of `flowMean` and in those of the library. -/
theorem runMeanAt_stage (hF : Facts w a) {t : ℝ≥0} {z : ℂ} (hz : z ∈ QH) (hzt : z ∉ QuantumZipper.fwdHull (drv a) t) :
    runMeanAt k w a t z = N4_5W.stageMean k w a t z := by
  have h1 := N2_2Integrand.uExt_spec k w (fun _ : Unit => a) () t
  have h2 := N37_3K0.eqOn_of_isBHE (N37_3K0.forceJumpSet_finite _ _) (N37_3K0.forceJumpSet_finite _ _)
    (Classical.epsilon_spec (p := InteractingSLE.IsBoundedHarmonicExtension
      (InteractingSLE.forceBoundaryData k w.ρL w.ρR (fun i => a.toDrive.left w i t - a.W t) (fun i => a.toDrive.right w i t - a.W t))
      (InteractingSLE.forceJumpSet (fun i => a.toDrive.left w i t - a.W t) (fun i => a.toDrive.right w i t - a.W t))) ⟨_, h1⟩) h1
  have h3 : QuantumZipper.fwdMap (drv a) t z ∈ QH :=
    InteractingSLE.Ito.im_fwdMap_pos (cont_drv hF) t.coe_nonneg (⟨hz, hzt⟩ : z ∈ QH \ _) ⟨t.coe_nonneg, le_rfl⟩
  have h4 := h2 h3
  unfold runMeanAt N4_5W.stageMean InteractingSLE.couplingMean
  exact congrArg (· - _) h4

theorem closing_pos' (hF : Facts w a) (hl : 0 < a.life) {z : ℂ} (hz : z ∈ QH) : 0 < closing a z :=
  lt_min hl (QuantumZipper.swallowTime_pos (cont_drv hF) hz)

/-- The times before `z` is swallowed increase to the closing time. -/
theorem alive_tendsto (hF : Facts w a) (hl : 0 < a.life) {z : ℂ} (hz : z ∈ QH) :
    Tendsto (Subtype.val : aliveTimes a z → ℝ≥0) atTop (toClose a z) := by
  have hlt : ∀ t : aliveTimes a z, ((t : ℝ≥0) : ℝ≥0∞) < closing a z := by
    rintro ⟨t, rfl | ⟨h1, h2⟩⟩
    · exact closing_pos' hF hl hz
    · refine lt_min h1 (not_le.1 fun h => h2 ⟨hz, ?_⟩)
      rwa [ENNReal.ofReal_coe_nnreal]
  have hmem : ∀ t : ℝ≥0, (t : ℝ≥0∞) < closing a z → t ∈ aliveTimes a z := fun t ht => by
    refine Or.inr ⟨ht.trans_le (min_le_left _ _), fun h => ?_⟩
    have h1 := h.2
    rw [ENNReal.ofReal_coe_nnreal] at h1
    exact absurd (ht.trans_le (min_le_right _ _)) (not_lt.2 h1)
  refine tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩, Eventually.of_forall hlt⟩)
  · obtain ⟨t, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
    filter_upwards [eventually_ge_atTop (⟨t, hmem t h2⟩ : aliveTimes a z)] with s hs
    exact h1.trans_le (ENNReal.coe_le_coe.2 hs)
  · exact Eventually.of_forall fun t => (hlt t).trans hb

/-- **The value `runMean` is the limit of the means of the library**, if this limit exists. -/
theorem runMean_lim (hF : Facts w a) (hl : 0 < a.life) {z : ℂ} (hz : z ∈ QH) {m : ℝ}
    (h : Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k w a s z) (toClose a z) (𝓝 m)) : runMean k w a z = m := by
  have : Nonempty (aliveTimes a z) := ⟨⟨0, Or.inl rfl⟩⟩
  refine Tendsto.limUnder_eq ((h.comp (alive_tendsto hF hl hz)).congr fun t => (runMeanAt_stage hF hz ?_).symm)
  rcases t with ⟨t, rfl | ⟨-, h2⟩⟩
  · rw [hull_zero hF]; exact notMem_empty z
  · exact h2

/-- A run without duration has the mean of the word. -/
theorem runMean_zero (hF : Facts w a) (hT : 0 < a.life) {z : ℂ} (hz : z ∈ QH) :
    runMean k w (RootData.stopped a 0) z = w.mean k z := by
  have hF' := stop_facts hF (T := 0) hT
  have : Nonempty (aliveTimes (RootData.stopped a 0) z) := ⟨⟨0, Or.inl rfl⟩⟩
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr fun t => ?_)
  have ht : (t : ℝ≥0) = 0 := by
    rcases t with ⟨t, h0 | ⟨h1, -⟩⟩
    · exact h0
    · exact absurd h1 (not_lt.2 bot_le)
  rw [ht, runMeanAt_stage hF' hz (by rw [hull_zero hF']; exact notMem_empty z), stageMean_stop a le_rfl, stageMean_zero hF hT hz]

/-- **On the part still open at `T`** `flowMean` of the stopped path is the mean at the time `T`. -/
theorem flowMean_open (hF : Facts w a) (h : IsRunOf w a.path a) (hT : (T : ℝ≥0∞) < a.life) {z : ℂ} (hz : z ∈ QH)
    (hzK : z ∉ QuantumZipper.fwdHull (drv a) T) :
    flowMean k w (RootData.stopped a T).path z = N4_5W.stageMean k w a T z := by
  rw [flowMean_eq_runMean k w _ _ (run_stop hF h hT) z hz]
  rcases eq_or_ne T 0 with rfl | h0
  · rw [runMean_zero hF hT hz, stageMean_zero hF hT hz]
  have h0' := pos_iff_ne_zero.2 h0
  have hlt : (T : ℝ≥0∞) < QuantumZipper.swallowTime (drv a) z := by
    by_contra h
    exact hzK ⟨hz, by rw [ENNReal.ofReal_coe_nnreal]; exact not_lt.1 h⟩
  have hcl : closing (RootData.stopped a T) z = T := by rw [closing_stop hF hz, min_eq_left hlt.le]
  refine runMean_lim (stop_facts hF hT) (ENNReal.coe_pos.2 h0') hz ?_
  unfold toClose
  rw [hcl, ← stageMean_stop a le_rfl z]
  exact open_lim hF hT h0' hz hzK

/-- **On the part swallowed up to `T`** `flowMean` of the stopped path is the limit along the whole path. -/
theorem flowMean_closed (hF : Facts w a) (h : IsRunOf w a.path a) (hT : (T : ℝ≥0∞) < a.life) {z : ℂ}
    (hzK : z ∈ QuantumZipper.fwdHull (drv a) T) {m : ℝ}
    (hm : Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k w a s z) (toClose a z) (𝓝 m)) :
    flowMean k w (RootData.stopped a T).path z = m := by
  have hz : z ∈ QH := hzK.1
  rw [flowMean_eq_runMean k w _ _ (run_stop hF h hT) z hz]
  have h0 : T ≠ 0 := by
    rintro rfl
    rw [hull_zero hF] at hzK
    exact hzK
  have hle : QuantumZipper.swallowTime (drv a) z ≤ T := by
    have h := hzK.2
    rwa [ENNReal.ofReal_coe_nnreal] at h
  have hcl : closing (RootData.stopped a T) z = closing a z := by
    rw [closing_stop hF hz, min_eq_right hle]
    exact (min_eq_right (hle.trans hT.le)).symm
  refine runMean_lim (stop_facts hF hT) (ENNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)) hz ?_
  unfold toClose at hm ⊢
  rw [hcl]
  refine hm.congr' ?_
  filter_upwards [N18_1Fin.eventually_lt_close (a := a) z] with s hs
  exact (stageMean_stop a (ENNReal.coe_le_coe.1 (hs.le.trans ((min_le_right _ _).trans hle))) z).symm

/-- `flowMean` of the whole path. -/
theorem flowMean_free (hF : Facts w a) (h : IsRunOf w a.path a) (hl : 0 < a.life) {z : ℂ} (hz : z ∈ QH) {m : ℝ}
    (hm : Tendsto (fun s : ℝ≥0 => N4_5W.stageMean k w a s z) (toClose a z) (𝓝 m)) : flowMean k w a.path z = m := by
  rw [flowMean_eq_runMean k w _ _ h z hz]
  exact runMean_lim hF hl hz hm

end IGBlueprint.Lib.N78_Kmv
