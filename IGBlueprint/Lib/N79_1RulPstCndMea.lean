import IGBlueprint.Lib.N79_1RulPstClkTop
import IGBlueprint.Lib.N79_1RulPstFct
import IGBlueprint.Lib.N44_2FinWme

/-!
# `CondStep`: the stopped path is read from the stop

`exists_cut`: a Borel clock `clk C` and a Borel path `e C`, which are for a stop `C` in the disk the time and the path up to this time, for a path with
the same trace. `Cut`: the path of the stop on the time axis `[0,1]`, for the stops of a good set; it is Borel. `wm`: the driving value is
Borel if it is read from Borel force means.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst

open IGBlueprint N79_1Rul N79_1RulMov N79_1RulWll
open IGBlueprint.Lib.N29_8Fin (hcurve)
open IGBlueprint.Lib.N79_1RulWst (runTo)
open IGBlueprint.Lib.N44_2Fin (cut cut_valid cut_track data_congr eval_meas)

/-- The path up to a time is an initial piece of the whole path, in the clock of the curve. -/
theorem runTo_upTo {X : HalfPath} (hX : X.valid) (hi : Function.Injective X.η) {t : ℝ≥0} (ht : 0 < t) : ∃ s : ℝ≥0, 0 < s ∧ upTo X s = runTo X t := by
  have ht' : (0 : ℝ) < t := ht
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (N40_4Fin.hcf_cont hX)
  have hst : StrictMonoOn φ (Icc 0 1) := hφ.strict fun a b ha hab hb =>
    ⟨b, ⟨hab.le, le_rfl⟩, fun h => hab.ne' (hcf_inj hi ⟨ha.trans hab.le, hb⟩ ⟨ha, hab.le.trans hb⟩ h)⟩
  set u : ℝ := t / (1 + t) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu0.le, hu1.le⟩
  have e1 : (hcurve X).part 0 (φ u) = runTo X t := by
    refine (N63_7Fin.part_begin hφ huI).trans ?_
    rw [whole_part hX ⟨hu0.le, hu1⟩]
    have : tm u = t := by unfold tm; rw [hu]; field_simp; ring
    rw [this, Real.toNNReal_coe]
  have p0 : 0 < φ u := by rw [← hφ.zero]; exact hst ⟨le_rfl, zero_le_one⟩ huI hu0
  have p1 : φ u < 1 := by rw [← hφ.one]; exact hst huI ⟨zero_le_one, le_rfl⟩ hu1
  have p2 : 0 < tm (φ u) := div_pos p0 (by linarith)
  refine ⟨(tm (φ u)).toNNReal, Real.toNNReal_pos.2 p2, ?_⟩
  rw [← e1]
  unfold upTo ending
  rw [ite_eq_right ENNReal.coe_ne_top, ENNReal.coe_toReal, Real.coe_toNNReal _ p2.le]
  congr 1
  have : (1 : ℝ) - φ u ≠ 0 := by linarith
  unfold tm; field_simp; ring

theorem runTo_track {X : HalfPath} (hX : X.valid) (t : ℝ≥0) : (runTo X t).trace = pt '' X.track t := by
  rw [runTo_coe, N5_2.trace_ofFun (runTo_cont hX t).continuousOn]
  unfold HalfPath.track
  rw [image_image]
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(t * u).toNNReal, ⟨zero_le, ?_⟩, rfl⟩
    rw [Real.toNNReal_le_iff_le_coe]; exact mul_le_of_le_one_right t.2 hu.2
  · rintro ⟨s, hs, rfl⟩
    rcases eq_or_ne t 0 with rfl | h0
    · have : s = 0 := le_antisymm hs.2 hs.1
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [this]⟩
    · have h1 : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)
      have h2 : (s : ℝ) ≤ t := hs.2
      refine ⟨s / t, ⟨by positivity, (div_le_one h1).2 h2⟩, ?_⟩
      show pt (X.η ((t : ℝ) * (s / t)).toNNReal) = _
      rw [mul_div_cancel₀ _ h1.ne', Real.toNNReal_coe]

theorem track_of_runTo {X Y : HalfPath} (hX : X.valid) (hY : Y.valid) {s t : ℝ≥0} (h : runTo X s = runTo Y t) : X.track s = Y.track t := by
  have h1 := congrArg Curve.trace h
  rw [runTo_track hX, runTo_track hY] at h1
  exact (OnePoint.coe_injective.image_injective) h1

/-- **The clock and the path are read from the stop.** -/
theorem exists_cut {D : Chamber} (hD : D.marked) : ∃ (clk : Curve → ℝ≥0) (e : Curve → ℝ≥0 → ℂ), Measurable clk ∧ (∀ t, Measurable fun C => e C t) ∧
    ∀ (C : Curve) (X : HalfPath) (t : ℝ≥0), X.valid → Function.Injective X.η → 0 < t → onward D C = (runTo X t).map D.chart →
      ∃ X' : HalfPath, X'.valid ∧ 0 < clk C ∧ (∀ u, e C u = X'.η (min u (clk C))) ∧ X'.track (clk C) = X.track t := by
  obtain ⟨κ, η, h1, h2, h3⟩ := clockStep
  refine ⟨fun C => κ (back D C), fun C t => η (back D C) t, h1.comp (measurable_back hD), fun t => (h2 t).comp (measurable_back hD),
    fun C X t hX hi ht he => ?_⟩
  obtain ⟨s, hs, e1⟩ := runTo_upTo hX hi ht
  obtain ⟨X', θ, v1, -, -, v4, v5⟩ := h3 X hX hi
  have e2 : back D C = runTo X' (θ s) := by rw [back_eq hD hX he, v4, e1]
  have h0 : θ 0 = 0 := le_antisymm (by simpa using θ.monotone (zero_le (a := θ.symm 0))) (zero_le (a := _))
  have e3 : κ (back D C) = θ s := by rw [e2]; exact (v5 (θ s) 0).1
  refine ⟨X', v1, ?_, fun u => ?_, ?_⟩
  · show 0 < κ (back D C)
    rw [e3, ← h0]; exact θ.strictMono hs
  · show η (back D C) u = X'.η (min u (κ (back D C)))
    rw [e3, e2]; exact (v5 (θ s) u).2
  · show X'.track (κ (back D C)) = _
    rw [e3]; exact track_of_runTo v1 hX (by rw [v4, e1])

/-- A stop which gives a half path. -/
def Fine (clk : Curve → ℝ≥0) (e : Curve → ℝ≥0 → ℂ) (C : Curve) : Prop :=
  ∃ X' : HalfPath, X'.valid ∧ 0 < clk C ∧ ∀ u, e C u = X'.η (min u (clk C))

/-- The path of the stop, on the time axis `[0,1]`. -/
def Cut (clk : Curve → ℝ≥0) (e : Curve → ℝ≥0 → ℂ) (G : Set Curve) (C : Curve) : HalfPath :=
  if C ∈ G then cut ⟨e C⟩ (clk C) else ⟨fun _ => 0⟩

theorem cut_fine {clk : Curve → ℝ≥0} {e : Curve → ℝ≥0 → ℂ} {G : Set Curve} {C : Curve} (hC : C ∈ G) {X' : HalfPath}
    (h : ∀ u, e C u = X'.η (min u (clk C))) : Cut clk e G C = cut X' (clk C) := by
  unfold Cut; rw [ite_eq_left hC]
  unfold cut
  congr 1; funext u
  split_ifs with hu
  · show e C (u * clk C) = _
    rw [h, min_eq_left (mul_le_of_le_one_left zero_le hu)]
  · show e C (clk C) + _ = _
    rw [h, min_self]

theorem cut_meas {clk : Curve → ℝ≥0} {e : Curve → ℝ≥0 → ℂ} (h1 : Measurable clk) (h2 : ∀ t, Measurable fun C => e C t) {G : Set Curve}
    (hG : MeasurableSet G) (hf : ∀ C ∈ G, Fine clk e C) : ∀ s ≤ 1, Measurable fun C => (Cut clk e G C).η s := fun s hs => by
  have h3 := eval_meas (E := ℂ) (Y := fun t => G.indicator fun C => e C t) (fun C => ?_) (fun t => (h2 t).indicator hG) (h1.const_mul s)
  · convert h3 using 1
    funext C
    by_cases hC : C ∈ G
    · rw [indicator_of_mem hC]; unfold Cut; rw [ite_eq_left hC]; exact ite_eq_left hs
    · rw [indicator_of_notMem hC]; unfold Cut; rw [ite_eq_right hC]
  · by_cases hC : C ∈ G
    · simp only [indicator_of_mem hC]
      obtain ⟨X', v1, -, v3⟩ := hf C hC
      simp only [v3]; exact v1.1.comp (continuous_id.min continuous_const)
    · simp only [indicator_of_notMem hC]; exact continuous_const

theorem cut_val {clk : Curve → ℝ≥0} {e : Curve → ℝ≥0 → ℂ} {G : Set Curve} (hf : ∀ C ∈ G, Fine clk e C) : ∀ C ∈ G, (Cut clk e G C).valid := fun C hC => by
  obtain ⟨X', v1, v2, v3⟩ := hf C hC
  rw [cut_fine hC v3]; exact cut_valid v1 v2

end IGBlueprint.Lib.N79_1RulPst
