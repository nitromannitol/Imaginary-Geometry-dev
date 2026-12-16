import IGBlueprint.Lib.ChartChordB
import Mathlib.MeasureTheory.Function.JacobianOneDim

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

/-! # Window time and clock time along one path

The clock `u = up` is strictly increasing. For an inverse `τ` of `u` on `[0, u T]`,
`∫₀ᵛ h(τ s) ds = ∫₀^{τ v} u̇ h` (`integral_clock`), integrability transfers the same way
(`intervalIntegrable_clock`), and `u` maps null sets of `[0, T]` to null sets
(`volume_image_up`). -/

namespace IGBlueprint.Lib.ChartPath

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet

variable {ε y0 A0 T : ℝ} {w : ℝ → ℝ}

theorem ud_pos (hA0 : 0 < A0) (r : ℝ) : 0 < ud ε y0 A0 w r := by
  have hA := Ap_pos (ε := ε) (y0 := y0) (w := w) hA0 r
  simp only [ud]
  positivity

theorem up_zero : up A0 ε y0 w 0 = 0 := by simp [up]

theorem up_strictMonoOn (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hA0 : 0 < A0) :
    StrictMonoOn (up A0 ε y0 w) (Ici 0) := by
  intro a ha b hb hab
  have hia : IntervalIntegrable (ud ε y0 A0 w) volume 0 a :=
    (continuousOn_ud hw hε hεπ (mem_Ici.1 ha)).intervalIntegrable_of_Icc (mem_Ici.1 ha)
  have hib : IntervalIntegrable (ud ε y0 A0 w) volume 0 b :=
    (continuousOn_ud hw hε hεπ (mem_Ici.1 hb)).intervalIntegrable_of_Icc (mem_Ici.1 hb)
  have hab' : IntervalIntegrable (ud ε y0 A0 w) volume a b := hia.symm.trans hib
  have h := intervalIntegral.integral_interval_sub_left hib hia
  have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on hab' (fun x _ => ud_pos hA0 x) hab
  have e1 : up A0 ε y0 w b = ∫ v in (0 : ℝ)..b, ud ε y0 A0 w v := rfl
  have e2 : up A0 ε y0 w a = ∫ v in (0 : ℝ)..a, ud ε y0 A0 w v := rfl
  linarith

theorem up_nonneg (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hA0 : 0 < A0) {r : ℝ}
    (hr : 0 ≤ r) : 0 ≤ up A0 ε y0 w r := by
  rw [← up_zero (A0 := A0) (ε := ε) (y0 := y0) (w := w)]
  exact (up_strictMonoOn hw hε hεπ hA0).monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hr) hr

/-- An inverse of the clock on `[0, u T]`. -/
def IsInvClock (A0 ε y0 : ℝ) (w : ℝ → ℝ) (T : ℝ) (τ : ℝ → ℝ) : Prop :=
  ∀ v ∈ Icc 0 (up A0 ε y0 w T), τ v ∈ Icc 0 T ∧ up A0 ε y0 w (τ v) = v

theorem IsInvClock.up_eq (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hA0 : 0 < A0)
    {τ : ℝ → ℝ} (hτ : IsInvClock A0 ε y0 w T τ) {x : ℝ} (hx : x ∈ Icc 0 T) :
    τ (up A0 ε y0 w x) = x := by
  have hmono := up_strictMonoOn (y0 := y0) hw hε hεπ hA0
  have hux : up A0 ε y0 w x ∈ Icc 0 (up A0 ε y0 w T) :=
    ⟨up_nonneg hw hε hεπ hA0 hx.1, hmono.monotoneOn hx.1 (hx.1.trans hx.2) hx.2⟩
  obtain ⟨h1, h2⟩ := hτ _ hux
  exact hmono.injOn h1.1 hx.1 h2

theorem image_up_Icc (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hA0 : 0 < A0) {a : ℝ}
    (ha : 0 ≤ a) : up A0 ε y0 w '' Icc 0 a = Icc 0 (up A0 ε y0 w a) := by
  have hc : ContinuousOn (up A0 ε y0 w) (Icc 0 a) := fun r hr =>
    (hasDerivWithinAt_up hw hε hεπ ha hr).continuousWithinAt
  rw [hc.image_Icc_of_monotoneOn ha ((up_strictMonoOn (y0 := y0) hw hε hεπ hA0).monotoneOn.mono
    Icc_subset_Ici_self), up_zero]

/-- **Change of variables to clock time.** -/
theorem integral_clock (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hA0 : 0 < A0)
    {τ : ℝ → ℝ} (hτ : IsInvClock A0 ε y0 w T τ) (h : ℝ → ℝ) {v : ℝ}
    (hv : v ∈ Icc 0 (up A0 ε y0 w T)) :
    ∫ s in (0 : ℝ)..v, h (τ s) = ∫ r in (0 : ℝ)..(τ v), ud ε y0 A0 w r * h r := by
  obtain ⟨ha, hua⟩ := hτ v hv
  set a := τ v
  have hderiv : ∀ x ∈ Icc 0 a, HasDerivWithinAt (up A0 ε y0 w) (ud ε y0 A0 w x) (Icc 0 a) x :=
    fun x hx => hasDerivWithinAt_up hw hε hεπ ha.1 hx
  have hinj : InjOn (up A0 ε y0 w) (Icc 0 a) :=
    (up_strictMonoOn (y0 := y0) hw hε hεπ hA0).injOn.mono Icc_subset_Ici_self
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hderiv hinj
    (fun x => h (τ x))
  rw [image_up_Icc hw hε hεπ hA0 ha.1, hua] at key
  rw [intervalIntegral.integral_of_le hv.1, intervalIntegral.integral_of_le ha.1,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, key]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  have hxT : x ∈ Icc 0 T := ⟨hx.1, hx.2.trans ha.2⟩
  simp only [smul_eq_mul]
  rw [abs_of_pos (ud_pos hA0 x), hτ.up_eq hw hε hεπ hA0 hxT]

/-- **Integrability in clock time.** -/
theorem intervalIntegrable_clock (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hA0 : 0 < A0)
    {τ : ℝ → ℝ} (hτ : IsInvClock A0 ε y0 w T τ) {h : ℝ → ℝ} {v : ℝ}
    (hv : v ∈ Icc 0 (up A0 ε y0 w T))
    (hi : IntervalIntegrable (fun r => ud ε y0 A0 w r * h r) volume 0 (τ v)) :
    IntervalIntegrable (fun s => h (τ s)) volume 0 v := by
  obtain ⟨ha, hua⟩ := hτ v hv
  set a := τ v
  have hderiv : ∀ x ∈ Icc 0 a, HasDerivWithinAt (up A0 ε y0 w) (ud ε y0 A0 w x) (Icc 0 a) x :=
    fun x hx => hasDerivWithinAt_up hw hε hεπ ha.1 hx
  have hinj : InjOn (up A0 ε y0 w) (Icc 0 a) :=
    (up_strictMonoOn (y0 := y0) hw hε hεπ hA0).injOn.mono Icc_subset_Ici_self
  have key := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hderiv hinj
    (fun x => h (τ x))
  rw [image_up_Icc hw hε hεπ hA0 ha.1, hua] at key
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hv.1]
  refine key.2 ?_
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha.1] at hi
  refine hi.congr_fun (fun x hx => ?_) measurableSet_Icc
  have hxT : x ∈ Icc 0 T := ⟨hx.1, hx.2.trans ha.2⟩
  simp only [smul_eq_mul]
  rw [abs_of_pos (ud_pos hA0 x), hτ.up_eq hw hε hεπ hA0 hxT]

/-- **The clock maps null sets to null sets.** -/
theorem volume_image_up (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hT : 0 ≤ T)
    {N : Set ℝ} (hN : N ⊆ Icc 0 T) (h0 : volume N = 0) :
    volume (up A0 ε y0 w '' N) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun x hx => ((hasDerivWithinAt_up (A0 := A0) (y0 := y0) hw hε hεπ hT
      (hN hx)).differentiableWithinAt).mono hN) h0

end IGBlueprint.Lib.ChartPath
