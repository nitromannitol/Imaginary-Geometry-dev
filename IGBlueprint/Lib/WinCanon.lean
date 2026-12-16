import IGBlueprint.Lib.WinDet

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

/-! # Traced windows from canonical windows

`WinTracedE` asks for a traced window for every pole path with clearance. By pole uniqueness
(`WinDet.pole_canon`) every such pole path is a canonical pole `θp`, and the chordal driver of
its canonical window is `chD`, an explicit functional of the driver path. `CanonTraced` asks for
a trace of `chD` for every clamp level and winding at which the canonical pole keeps clearance;
`winTracedE_of_canon` shows it gives `WinTracedE`. -/

namespace IGBlueprint.Lib.WinDet

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.GapPath IGBlueprint.Lib.RadSew

/-- The clamped chordal driver `A Z + C` of the canonical window, read in the chordal clock. -/
def chD (A0 ε y0 : ℝ) (w : ℝ → ℝ) (T v : ℝ) : ℝ :=
  Ap A0 ε y0 w (max 0 (min T (invClock (up A0 ε y0 w) T v))) *
      Zp ε y0 w (max 0 (min T (invClock (up A0 ε y0 w) T v))) +
    Cp A0 ε y0 w (max 0 (min T (invClock (up A0 ε y0 w) T v)))

/-- The driver path of the radial driver shifted to time `s`. -/
def wOf (W : Angle) (s : ℝ≥0) (r : ℝ) : ℝ := shiftW W s r.toNNReal

/-- The canonical windows of `W` from time `s` with pole `x` are traced on `[0, T]`. -/
def CanonTraced (W : Angle) (s : ℝ≥0) (T x : ℝ) : Prop :=
  ∀ k : ℤ, ∀ n : ℕ,
    (∀ r ∈ Icc 0 T, Yp (1 / ((n : ℝ) + 1) / 4) (x - wOf W s 0 - 2 * π * k) (wOf W s) r
      ∈ Icc (1 / ((n : ℝ) + 1)) (2 * π - 1 / ((n : ℝ) + 1))) →
    ∃ A0 : ℝ, 0 < A0 ∧ ∃ η : ℝ → ℂ,
      InteractingSLE.IsLoewnerTraceLT
        (chD A0 (1 / ((n : ℝ) + 1) / 4) (x - wOf W s 0 - 2 * π * k) (wOf W s) T)
        (up A0 (1 / ((n : ℝ) + 1) / 4) (x - wOf W s 0 - 2 * π * k) (wOf W s) T) η ∧
      ContinuousOn η (Icc 0
        (up A0 (1 / ((n : ℝ) + 1) / 4) (x - wOf W s 0 - 2 * π * k) (wOf W s) T))

theorem continuous_wOf {W : Angle} (hW : Continuous W) (s : ℝ≥0) : Continuous (wOf W s) :=
  (continuous_shiftW hW s).comp continuous_real_toNNReal

theorem winTracedE_of_canon {W : Angle} (hW : Continuous W) {s : ℝ≥0} {T x : ℝ} (hT : 0 ≤ T)
    (h : CanonTraced W s T x) : WinTracedE W s T x := by
  intro θ h0 hd hs
  have hw := continuous_wOf hW s
  obtain ⟨k, n, hkn⟩ := pole_canon (w := wOf W s) hw hT h0 hd hs
  set ε0 : ℝ := 1 / ((n : ℝ) + 1) with hε0def
  set ε : ℝ := ε0 / 4 with hεdef
  set y0 := x - wOf W s 0 - 2 * π * k with hy0
  have hε0 : 0 < ε0 := by positivity
  have hε01 : ε0 ≤ 1 := by
    rw [hε0def, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hε : 0 < ε := by positivity
  have hεπ : ε < π := by linarith [Real.pi_gt_three]
  have hin0 : ∀ r ∈ Icc 0 T, Yp ε y0 (wOf W s) r ∈ Icc ε0 (2 * π - ε0) := fun r hr =>
    (hkn r hr).2
  have hin : ∀ r ∈ Icc 0 T, Yp ε y0 (wOf W s) r ∈ Icc ε (2 * π - ε) := fun r hr =>
    ⟨by linarith [(hin0 r hr).1], by linarith [(hin0 r hr).2]⟩
  obtain ⟨A0, hA0, η, hη, hηc⟩ := h k n hin0
  have hk : x - wOf W s 0 - y0 = 2 * π * k := by rw [hy0]; ring
  have hwW : ∀ r, 0 ≤ r → wOf W s r = shiftW W s r.toNNReal := fun r _ => rfl
  have hz : ∀ r ∈ Icc 0 T, zc θ (shiftW W s) r = Zp ε y0 (wOf W s) r := fun r hr => by
    have := zc_eq_of_inside (x := x) hwW hk hr.1 (hin r hr)
    rw [zc] at this ⊢
    rw [(hkn r hr).1]
    exact this
  have hwin : IsWindow (shiftW W s) T θ (Ap A0 ε y0 (wOf W s)) (Cp A0 ε y0 (wOf W s))
      (up A0 ε y0 (wOf W s)) := by
    refine ⟨hT, hw.continuousOn, hd, hs, fun r _ => Ap_pos hA0 r, fun r hr => ?_, fun r hr => ?_,
      fun r hr => ?_, by simp [up]⟩
    · rw [hz r hr]; exact hasDerivWithinAt_Ap hw hε hεπ hT hr
    · rw [hz r hr]; exact hasDerivWithinAt_Cp hw hε hεπ hT hr
    · rw [udot, hz r hr]; exact hasDerivWithinAt_up hw hε hεπ hT hr
  have hcd : chordDriver (Ap A0 ε y0 (wOf W s)) (Cp A0 ε y0 (wOf W s)) θ (shiftW W s)
      (up A0 ε y0 (wOf W s)) T = chD A0 ε y0 (wOf W s) T := by
    funext v
    have hmem : max 0 (min T (invClock (up A0 ε y0 (wOf W s)) T v)) ∈ Icc 0 T :=
      ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
    rw [chordDriver, wch, hz _ hmem, chD]
  refine ⟨Ap A0 ε y0 (wOf W s), Cp A0 ε y0 (wOf W s), up A0 ε y0 (wOf W s), hwin, ?_, η, ?_, ?_⟩
  · rw [hwin.chordDriver_zero, wch, hz 0 ⟨le_rfl, hT⟩, Ap_zero, Cp_zero]; ring
  · rw [hcd]; exact hη
  · exact hηc

end IGBlueprint.Lib.WinDet
