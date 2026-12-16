import IGBlueprint.Lib.ChartInstB

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # The chart state processes of the window on `Ω`

`Θ = Y + √q β̃`, `A`, `K = C - R`, `U = u`, their density `lam` and `I = ∫ ‖lam‖`, and the
facts the chart Brownian theorem asks for, path by path on the time-0 event. -/

namespace IGBlueprint.Lib.ChartInst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartIto
  IGBlueprint.Lib.ChartGen

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

section Defs

variable (q ρ : ℝ) (p : Prm) (a0 : Ω → ℝ) (w g βt : ℝ≥0 → Ω → ℝ)

/-- `Θ = Y + √q β̃`. -/
def Θi (t : ℝ≥0) (ω : Ω) : ℝ := Yt p w t ω + Real.sqrt q * βt t ω

/-- `K = C - R`. -/
def Ki (t : ℝ≥0) (ω : Ω) : ℝ := Ct p a0 w t ω - Rt p ρ a0 w g t ω

/-- The density of the state. -/
def lamN (t : ℝ≥0) (ω : Ω) : St :=
  (Θd q ρ p.ε (y0 p w ω) (rp w ω) (rp g ω) t, Ad p.ε (y0 p w ω) (a0 ω) (rp w ω) t,
    Kd ρ p.ε (y0 p w ω) (a0 ω) (rp w ω) (rp g ω) t, ud p.ε (y0 p w ω) (a0 ω) (rp w ω) t)

/-- The density in real time. -/
def lam (s : ℝ) (ω : Ω) : St := lamN q ρ p a0 w g s.toNNReal ω

/-- `I = ∫ ‖lam‖`. -/
def Ii (t : ℝ≥0) (ω : Ω) : ℝ := ∫ s in (0 : ℝ)..t, ‖lam q ρ p a0 w g s ω‖

end Defs

variable {q μ ρ : ℝ} {p : Prm} {a0 : Ω → ℝ} {w g β βt : ℝ≥0 → Ω → ℝ} {𝓗 : Filtration ℝ≥0 mΩ}

theorem rp_coe' (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) : rp X ω (t : ℝ) = X t ω := by
  simp [rp]

/-- The density as a function of `(A, Z, g)` and the singular density. -/
theorem lamN_eq (t : ℝ≥0) (ω : Ω) : lamN q ρ p a0 w g t ω =
    ((q - 4 - ρ) / 2 * Zt p w t ω + ρ / 2 * Real.cot (g t ω / 2),
      -(At p a0 w t ω) * (Zt p w t ω ^ 2 + 1) / 2,
      -(At p a0 w t ω) * (Zt p w t ω ^ 2 + 1) * Zt p w t ω / 2 - Rdt p ρ a0 w g t ω,
      At p a0 w t ω ^ 2 * (Zt p w t ω ^ 2 + 1) ^ 2 / 4) := by
  simp only [lamN, Θd, Ad, Kd, ud, Rd, Rdt, kg, rp_coe', Zt, At]

/-- Progressive measurability of a measurable function of three progressive processes. -/
theorem prog_comp3 {u1 u2 u3 : ℝ≥0 → Ω → ℝ} (h1 : IsStronglyProgressive 𝓗 u1)
    (h2 : IsStronglyProgressive 𝓗 u2) (h3 : IsStronglyProgressive 𝓗 u3) {F : ℝ × ℝ × ℝ → ℝ}
    (hF : Measurable F) :
    IsStronglyProgressive 𝓗 fun s ω => F (u1 s ω, u2 s ω, u3 s ω) := fun i =>
  (hF.comp ((h1 i).measurable.prodMk ((h2 i).measurable.prodMk (h3 i).measurable))).stronglyMeasurable

theorem prog_normLam (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgm : StronglyAdapted 𝓗 g) (hgc : ∀ ω, Continuous (g · ω))
    (ha : Measurable[𝓗 0] a0) (hε : 0 < p.ε) (hεπ : p.ε < π) :
    IsStronglyProgressive 𝓗 fun t ω => ‖lamN q ρ p a0 w g t ω‖ := by
  have hA := prog_of_cont (measurable_At hwm hwc ha hε hεπ) (continuous_At hwc hε hεπ)
  have hZ := prog_of_cont (measurable_Zt hwm hwc hε hεπ) (continuous_Zt hwc hε hεπ)
  have hg := prog_of_cont (fun t => (hgm t).measurable) hgc
  set F : ℝ × ℝ × ℝ → ℝ := fun x =>
    ‖(((q - 4 - ρ) / 2 * x.2.1 + ρ / 2 * Real.cot (x.2.2 / 2),
      -x.1 * (x.2.1 ^ 2 + 1) / 2,
      -x.1 * (x.2.1 ^ 2 + 1) * x.2.1 / 2 -
        x.1 * (x.2.1 ^ 2 + 1) * (ρ * x.2.1 - ρ * Real.cot (x.2.2 / 2)) / 4,
      x.1 ^ 2 * (x.2.1 ^ 2 + 1) ^ 2 / 4) : St)‖ with hF
  have hFm : Measurable F := by
    have hc : Measurable fun x : ℝ × ℝ × ℝ => Real.cot (x.2.2 / 2) :=
      measurable_cot.comp ((measurable_snd.comp measurable_snd).div_const 2)
    refine Measurable.norm ?_
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
    · exact (measurable_const.mul (measurable_fst.comp measurable_snd)).add
        (measurable_const.mul hc)
    · exact ((measurable_fst.neg).mul
        (((measurable_fst.comp measurable_snd).pow_const 2).add measurable_const)).div_const 2
    · exact ((((measurable_fst.neg).mul
        (((measurable_fst.comp measurable_snd).pow_const 2).add measurable_const)).mul
        (measurable_fst.comp measurable_snd)).div_const 2).sub
        (((measurable_fst.mul (((measurable_fst.comp measurable_snd).pow_const 2).add
          measurable_const)).mul ((measurable_const.mul (measurable_fst.comp measurable_snd)).sub
          (measurable_const.mul hc))).div_const 4)
    · exact ((measurable_fst.pow_const 2).mul
        ((((measurable_fst.comp measurable_snd).pow_const 2).add measurable_const).pow_const 2)).div_const 4
  have h := prog_comp3 hA hZ hg hFm
  convert h using 1
  funext t ω
  rw [lamN_eq]
  simp only [hF, Rdt]

theorem measurable_Ii (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgm : StronglyAdapted 𝓗 g) (hgc : ∀ ω, Continuous (g · ω))
    (ha : Measurable[𝓗 0] a0) (hε : 0 < p.ε) (hεπ : p.ε < π) (t : ℝ≥0) :
    Measurable[𝓗 t] (Ii q ρ p a0 w g t) :=
  InteractingSLE.ZhanGT4.A1Asm.measurable_integral_of_progressive
    (prog_normLam hwm hwc hgm hgc ha hε hεπ) t

/-- On `[0, t]` the density is the window density of the path. -/
theorem lam_eq {s : ℝ} (hs : 0 ≤ s) (ω : Ω) : lam q ρ p a0 w g s ω =
    (Θd q ρ p.ε (y0 p w ω) (rp w ω) (rp g ω) s, Ad p.ε (y0 p w ω) (a0 ω) (rp w ω) s,
      Kd ρ p.ε (y0 p w ω) (a0 ω) (rp w ω) (rp g ω) s, ud p.ε (y0 p w ω) (a0 ω) (rp w ω) s) := by
  simp only [lam, lamN, Real.coe_toNNReal s hs]

theorem intervalIntegrable_lam (hwc : ∀ ω, Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    {ω : Ω} {t : ℝ} (ht : 0 ≤ t) (hgi : IntervalIntegrable (kg (rp g ω)) volume 0 t) :
    IntervalIntegrable (lam q ρ p a0 w g · ω) volume 0 t := by
  have hw := continuous_rp hwc ω
  have i1 := intervalIntegrable_Θd (q := q) (ρ := ρ) (y0 := y0 p w ω) hw hε hεπ ht hgi
  have i2 := (continuousOn_Ad (A0 := a0 ω) (y0 := y0 p w ω) hw hε hεπ ht).intervalIntegrable_of_Icc
    (μ := volume) ht
  have i3 := intervalIntegrable_Kd (A0 := a0 ω) (y0 := y0 p w ω) (ρ := ρ) hw hε hεπ ht hgi
  have i4 := (continuousOn_ud (A0 := a0 ω) (y0 := y0 p w ω) hw hε hεπ ht).intervalIntegrable_of_Icc
    (μ := volume) ht
  have hI : IntervalIntegrable (fun s => ((Θd q ρ p.ε (y0 p w ω) (rp w ω) (rp g ω) s,
      Ad p.ε (y0 p w ω) (a0 ω) (rp w ω) s, Kd ρ p.ε (y0 p w ω) (a0 ω) (rp w ω) (rp g ω) s,
      ud p.ε (y0 p w ω) (a0 ω) (rp w ω) s) : St)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at i1 i2 i3 i4 ⊢
    exact i1.prodMk (i2.prodMk (i3.prodMk i4))
  refine (intervalIntegrable_congr fun s hs => ?_).1 hI
  rw [uIoc_of_le ht] at hs
  exact (lam_eq hs.1.le ω).symm

end IGBlueprint.Lib.ChartInst
