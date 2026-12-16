import IGBlueprint.Lib.ChartEvol
import IGBlueprint.Lib.WinCanon
import InteractingSLE.Spec.Dimension.TraceBridge
import InteractingSLE.Spec.Supplement.SB2CfHull
import InteractingSLE.Spec.Supplement.LPAssembly
import InteractingSLE.Frozen.Spec.IsIntegratedSLEEvolution_ae_exists_isGeneratingTrace

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # From the generating trace of the clock-time driver to the canonical window trace

The frozen Theorem 1.3 makes every ordered word complete. A generating trace of a driver which,
in the window clock, is the chart driver `Wh` up to `u(S)`, is (after freezing just past `u(T₀)`)
a continuous Loewner trace of the canonical chordal driver `chD` before `u(T₀)`, continuous on the
closed interval, for every `T₀ < S`. -/

namespace IGBlueprint.Lib.ChartInst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath

/-- **Ordered words are complete** (the frozen Theorem 1.3). -/
theorem isCompleteForceWord_of_ordered.{u} {a : ℝ} (ha : 0 < a) {nL nR : ℕ} {xL : Fin nL → ℝ}
    {xR : Fin nR → ℝ} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (hF : IsOrderedForceWord xL xR) :
    LP.IsCompleteForceWord.{u} a xL xR ρL ρR := by
  intro Ω mΩ P _ 𝓕 W VL VR B ζ hE
  exact (hE.ae_exists_isGeneratingTrace ha hF).mono fun _ h => h.2

/-- **The canonical window trace from the generating trace.** -/
theorem loewner_chD {A0 ε y0 : ℝ} {w : ℝ → ℝ} (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π)
    (hA0 : 0 < A0) {T0 S : ℝ} (hT0 : 0 ≤ T0) (hTS : T0 < S) {W : ℝ≥0 → ℝ} {τ : ℝ≥0 → ℝ}
    (hτ : ∀ v : ℝ≥0, (v : ℝ) ≤ up A0 ε y0 w S → 0 ≤ τ v ∧ up A0 ε y0 w (τ v) = v)
    (hWτ : ∀ v : ℝ≥0, (v : ℝ) ≤ up A0 ε y0 w S → W v = Wh A0 ε y0 w (τ v))
    {η : ℝ≥0 → ℂ} (hη : IsGeneratingTrace W (ENNReal.ofReal (up A0 ε y0 w S)) η) :
    ∃ η' : ℝ → ℂ, IsLoewnerTraceLT (chD A0 ε y0 w T0) (up A0 ε y0 w T0) η' ∧
      ContinuousOn η' (Icc 0 (up A0 ε y0 w T0)) := by
  have hmono := up_strictMonoOn (y0 := y0) hw hε hεπ hA0
  have hS0 : 0 ≤ S := hT0.trans hTS.le
  have hu0 : 0 ≤ up A0 ε y0 w T0 := up_nonneg hw hε hεπ hA0 hT0
  have huTS : up A0 ε y0 w T0 < up A0 ε y0 w S := hmono (mem_Ici.2 hT0) (mem_Ici.2 hS0) hTS
  set t₂ : ℝ := (up A0 ε y0 w T0 + up A0 ε y0 w S) / 2 with ht₂
  have h1 : up A0 ε y0 w T0 < t₂ := by rw [ht₂]; linarith
  have h2 : t₂ < up A0 ε y0 w S := by rw [ht₂]; linarith
  have hlt : ENNReal.ofReal t₂ < ENNReal.ofReal (up A0 ε y0 w S) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h2
  have hL := hη.isLoewnerTraceLT hlt
  refine ⟨fun s => η s.toNNReal, ⟨hL.1, hL.2.1.mono fun s hs => ⟨hs.1, hs.2.trans h1⟩,
    fun t ht htT => ?_⟩, hL.2.1.mono fun s hs => ⟨hs.1, hs.2.trans_lt h1⟩⟩
  rw [← hL.2.2 t ht (htT.trans h1)]
  -- the two drivers agree on `[0, u(T₀)]`
  refine Theorem14.SB.Cf.fwdHull_congr ht htT fun r hr => ?_
  have hr2 : r ∈ Icc (0 : ℝ) t₂ := ⟨hr.1, hr.2.trans h1.le⟩
  rw [frozenDrive_eq hr2]
  have hcU : ContinuousOn (up A0 ε y0 w) (Icc 0 T0) := fun x hx =>
    (hasDerivWithinAt_up hw hε hεπ hT0 hx).continuousWithinAt
  obtain ⟨hi1, hi2⟩ := IGBlueprint.Lib.SW.invClock_spec hT0 hcU
    (up_zero (A0 := A0) (ε := ε) (y0 := y0) (w := w)) hr
  have hrS : ((r.toNNReal : ℝ≥0) : ℝ) ≤ up A0 ε y0 w S := by
    rw [Real.coe_toNNReal _ hr.1]; exact hr.2.trans huTS.le
  obtain ⟨hτ0, hτu⟩ := hτ r.toNNReal hrS
  rw [Real.coe_toNNReal _ hr.1] at hτu
  have heq : τ r.toNNReal = IGBlueprint.Lib.SW.invClock (up A0 ε y0 w) T0 r :=
    hmono.injOn (mem_Ici.2 hτ0) (mem_Ici.2 hi1.1) (hτu.trans hi2.symm)
  rw [hWτ _ hrS, chD, max_eq_right (le_min hT0 hi1.1), min_eq_right hi1.2, heq]
  rfl

end IGBlueprint.Lib.ChartInst
