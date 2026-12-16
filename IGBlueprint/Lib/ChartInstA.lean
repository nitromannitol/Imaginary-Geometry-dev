import IGBlueprint.Lib.ChartTime
import IGBlueprint.Lib.ChartGirs

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # The window processes on `Ω`: exit stops and bounds

For a driver process `w` with the window parameters `p` (clamp `p.ε`), the exit stop
`Sx ℓ N` is the first time in `[0, N]` at which the relative pole `Y` leaves
`(ℓ, 2π - ℓ)` (or `N`), on a time-0 event `G`, and `0` off `G`. Before it `Y` stays in
`[ℓ, 2π - ℓ]`. The chart scale `A` lies between `a0 e^{-(Zb²+1)t/2}` and `a0`, which bounds the
clock `u` above and its increments below. -/

namespace IGBlueprint.Lib.ChartInst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartIto

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

open scoped Classical

/-- The exit level function: nonpositive exactly when `Y ∈ [ℓ, 2π - ℓ]`. -/
def exitF (p : Prm) (w : ℝ≥0 → Ω → ℝ) (ℓ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  max (ℓ - Yt p w t ω) (Yt p w t ω - (2 * π - ℓ))

/-- The exit stop of level `ℓ`, capped at `N`, on `G`. -/
def Sx (p : Prm) (w : ℝ≥0 → Ω → ℝ) (G : Set Ω) (ℓ : ℝ) (N : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  if ω ∈ G then hittingBtwn (exitF p w ℓ) (Ici 0) 0 N ω else 0

variable {p : Prm} {w : ℝ≥0 → Ω → ℝ} {G : Set Ω} {𝓗 : Filtration ℝ≥0 mΩ}

theorem exitF_nonpos_iff {ℓ : ℝ} {t : ℝ≥0} {ω : Ω} :
    exitF p w ℓ t ω ≤ 0 ↔ Yt p w t ω ∈ Icc ℓ (2 * π - ℓ) := by
  simp only [exitF, max_le_iff, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

theorem continuous_exitF (hwc : ∀ ω, Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    (ℓ : ℝ) (ω : Ω) : Continuous (exitF p w ℓ · ω) :=
  (continuous_const.sub (continuous_Yt hwc hε hεπ ω)).max
    ((continuous_Yt hwc hε hεπ ω).sub continuous_const)

theorem measurable_exitF (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hε : 0 < p.ε) (hεπ : p.ε < π) (ℓ : ℝ) (t : ℝ≥0) :
    Measurable[𝓗 t] (exitF p w ℓ t) :=
  (measurable_const.sub (measurable_Yt hwm hwc hε hεπ t)).max
    ((measurable_Yt hwm hwc hε hεπ t).sub measurable_const)

theorem isStoppingTime_Sx (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hε : 0 < p.ε) (hεπ : p.ε < π) (hG : MeasurableSet[𝓗 0] G) (ℓ : ℝ) (N : ℝ≥0) :
    IsStoppingTime 𝓗 fun ω => (Sx p w G ℓ N ω : WithTop ℝ≥0) := by
  have hH := QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed (𝓕 := 𝓗)
    (U := exitF p w ℓ) (measurable_exitF hwm hwc hε hεπ ℓ) (continuous_exitF hwc hε hεπ ℓ)
    (isClosed_Ici (a := (0 : ℝ))) N
  intro t
  have hGt : MeasurableSet[𝓗 t] G := 𝓗.mono (bot_le : (0 : ℝ≥0) ≤ t) _ hG
  have e : {ω | (Sx p w G ℓ N ω : WithTop ℝ≥0) ≤ t} =
      (G ∩ {ω | ((hittingBtwn (exitF p w ℓ) (Ici 0) 0 N ω : ℝ≥0) : WithTop ℝ≥0) ≤ t}) ∪ Gᶜ := by
    ext ω
    by_cases h : ω ∈ G
    · simp only [Sx, h, if_true, mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff,
        not_true, or_false, true_and]
    · simp only [Sx, h, if_false, mem_setOf_eq, mem_union, mem_compl_iff, not_false_eq_true,
        or_true, mem_inter_iff, false_and, iff_true]
      exact WithTop.coe_le_coe.2 bot_le
  rw [e]
  exact (hGt.inter (hH t)).union hGt.compl

theorem Sx_le {ℓ : ℝ} {N : ℝ≥0} (ω : Ω) : Sx p w G ℓ N ω ≤ N := by
  unfold Sx
  split_ifs
  · exact hittingBtwn_le _
  · exact bot_le

/-- **Before the exit stop, `Y` stays in `[ℓ, 2π - ℓ]`.** -/
theorem Yt_mem_of_le_Sx (hwc : ∀ ω, Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    {ℓ : ℝ} {N : ℝ≥0} {ω : Ω} (hω : ω ∈ G) (h0 : Yt p w 0 ω ∈ Icc ℓ (2 * π - ℓ))
    {t : ℝ≥0} (ht : t ≤ Sx p w G ℓ N ω) : Yt p w t ω ∈ Icc ℓ (2 * π - ℓ) := by
  simp only [Sx, hω, if_true] at ht
  exact exitF_nonpos_iff.1 (le_zero_of_le_hitting (continuous_exitF hwc hε hεπ ℓ ω)
    (exitF_nonpos_iff.2 h0) ht)

/-- A continuous path is in the closed set `[0, ∞)` at its hitting time. -/
theorem hitting_mem_of_continuous {f : ℝ≥0 → Ω → ℝ} {ω : Ω} {N : ℝ≥0} (hf : Continuous (f · ω))
    (hex : ∃ j ∈ Icc (0 : ℝ≥0) N, f j ω ∈ Ici (0 : ℝ)) :
    f (hittingBtwn f (Ici 0) 0 N ω) ω ∈ Ici (0 : ℝ) := by
  rw [hittingBtwn, if_pos hex]
  have hC : IsClosed (Icc (0 : ℝ≥0) N ∩ {i : ℝ≥0 | f i ω ∈ Ici (0 : ℝ)}) :=
    isClosed_Icc.inter (isClosed_Ici.preimage hf)
  obtain ⟨j, hj, hjs⟩ := hex
  have hmem := hC.csInf_mem ⟨j, hj, hjs⟩ (OrderBot.bddBelow _)
  exact hmem.2

/-- **If `Y` stays in `(ℓ, 2π - ℓ)` on `[0, T]` and `T < N`, the exit stop is after `T`.** -/
theorem lt_Sx (hwc : ∀ ω, Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    {ℓ : ℝ} {N : ℝ≥0} {ω : Ω} (hω : ω ∈ G) {T : ℝ≥0} (hTN : T < N)
    (hin : ∀ t ≤ T, Yt p w t ω ∈ Ioo ℓ (2 * π - ℓ)) : T < Sx p w G ℓ N ω := by
  simp only [Sx, hω, if_true]
  by_contra hle
  push_neg at hle
  by_cases hex : ∃ j ∈ Icc (0 : ℝ≥0) N, exitF p w ℓ j ω ∈ Ici (0 : ℝ)
  · have hmem := hitting_mem_of_continuous (continuous_exitF hwc hε hεπ ℓ ω) hex
    have := hin _ hle
    simp only [mem_Ici] at hmem
    have h2 : exitF p w ℓ (hittingBtwn (exitF p w ℓ) (Ici 0) 0 N ω) ω < 0 := by
      simp only [exitF, max_lt_iff]
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    linarith
  · have : hittingBtwn (exitF p w ℓ) (Ici 0) 0 N ω = N := by
      rw [hittingBtwn, if_neg hex]
    rw [this] at hle
    exact absurd hle (not_le.2 hTN)

end IGBlueprint.Lib.ChartInst
