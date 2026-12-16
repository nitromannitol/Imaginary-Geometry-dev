import IGBlueprint.Lib.ChartProc

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

/-! # The chart state as an integral

Along one path with the driver equation `w = w₀ + √q β + qμ t - (ρ/2) ∫ cot(g/2)` and a
locally integrable `cot(g/2)` (`GoodPath`), the chart state
`Λ = (Y + √q β̃, A, C - R, u)` is `Λ₀ + ∫ (Θd, Ad, Kd, ud)` (`state_eq`), where
`β̃ = β + ∫ thG(Y)`. -/

namespace IGBlueprint.Lib.ChartPath

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet

/-- The driver equation and the local integrability of `cot(g/2)` along one path. -/
structure GoodPath (q μ ρ : ℝ) (w g β : ℝ → ℝ) : Prop where
  wq : ∀ r, 0 ≤ r → w r = w 0 + Real.sqrt q * β r + q * μ * r - ρ / 2 * ∫ v in (0 : ℝ)..r, kg g v
  gi : ∀ r, 0 ≤ r → IntervalIntegrable (kg g) volume 0 r

/-- FTC on `[0, t]` from one-sided derivatives with a continuous derivative. -/
theorem eq_add_integral_of_hasDerivWithinAt {f f' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hd : ∀ r ∈ Icc 0 t, HasDerivWithinAt f (f' r) (Icc 0 t) r) (hc : ContinuousOn f' (Icc 0 t)) :
    f t = f 0 + ∫ v in (0 : ℝ)..t, f' v := by
  have hfc : ContinuousOn f (Icc 0 t) := fun r hr => (hd r hr).continuousWithinAt
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) t, HasDerivAt f (f' r) r := fun r hr =>
    (hd r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hfc hderiv
    (hc.intervalIntegrable_of_Icc ht)
  rw [key]; ring

variable {q μ ρ ε y0 A0 : ℝ} {w g β : ℝ → ℝ}

theorem continuousOn_Ad (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (Ad ε y0 A0 w) (Icc 0 T) :=
  (((continuousOn_Ap hw hε hεπ hT).neg.mul
    (((continuousOn_Zp hw hε hεπ hT).pow 2).add continuousOn_const)).div_const 2)

theorem continuousOn_Cd (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun r => -(Ap A0 ε y0 w r) * (Zp ε y0 w r ^ 2 + 1) * Zp ε y0 w r / 2)
      (Icc 0 T) :=
  ((((continuousOn_Ap hw hε hεπ hT).neg.mul
    (((continuousOn_Zp hw hε hεπ hT).pow 2).add continuousOn_const)).mul
      (continuousOn_Zp hw hε hεπ hT)).div_const 2)

theorem continuousOn_ud (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (ud ε y0 A0 w) (Icc 0 T) :=
  ((((continuousOn_Ap hw hε hεπ hT).pow 2).mul
    ((((continuousOn_Zp hw hε hεπ hT).pow 2).add continuousOn_const).pow 2)).div_const 4)

theorem intervalIntegrable_Rd (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {t : ℝ}
    (ht : 0 ≤ t) (hgi : IntervalIntegrable (kg g) volume 0 t) :
    IntervalIntegrable (Rd ρ ε y0 A0 w g) volume 0 t := by
  have hA := continuousOn_Ap (A0 := A0) (y0 := y0) hw hε hεπ ht
  have hZ := continuousOn_Zp (y0 := y0) hw hε hεπ ht
  have hc1 : ContinuousOn (fun r => Ap A0 ε y0 w r * (Zp ε y0 w r ^ 2 + 1) * (ρ * Zp ε y0 w r) / 4)
      (Icc 0 t) := (((hA.mul ((hZ.pow 2).add continuousOn_const)).mul
        (continuousOn_const.mul hZ)).div_const 4)
  have hc2 : ContinuousOn (fun r => Ap A0 ε y0 w r * (Zp ε y0 w r ^ 2 + 1) * ρ / 4) (Icc 0 t) :=
    (((hA.mul ((hZ.pow 2).add continuousOn_const)).mul continuousOn_const).div_const 4)
  have hi2 : IntervalIntegrable (fun r => Ap A0 ε y0 w r * (Zp ε y0 w r ^ 2 + 1) * ρ / 4 * kg g r)
      volume 0 t := by
    have := hgi.continuousOn_mul (by rw [uIcc_of_le ht]; exact hc2)
    exact this
  have e : Rd ρ ε y0 A0 w g = fun r =>
      Ap A0 ε y0 w r * (Zp ε y0 w r ^ 2 + 1) * (ρ * Zp ε y0 w r) / 4 -
        Ap A0 ε y0 w r * (Zp ε y0 w r ^ 2 + 1) * ρ / 4 * kg g r := by
    funext r; simp only [Rd]; ring
  rw [e]
  exact (hc1.intervalIntegrable_of_Icc ht).sub hi2

theorem intervalIntegrable_Θd (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {t : ℝ}
    (ht : 0 ≤ t) (hgi : IntervalIntegrable (kg g) volume 0 t) :
    IntervalIntegrable (Θd q ρ ε y0 w g) volume 0 t :=
  ((intervalIntegrable_Zp (y0 := y0) hw hε hεπ ht).const_mul _).add (hgi.const_mul _)

theorem intervalIntegrable_Kd (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {t : ℝ}
    (ht : 0 ≤ t) (hgi : IntervalIntegrable (kg g) volume 0 t) :
    IntervalIntegrable (Kd ρ ε y0 A0 w g) volume 0 t :=
  ((continuousOn_Cd (A0 := A0) (y0 := y0) hw hε hεπ ht).intervalIntegrable_of_Icc ht).sub
    (intervalIntegrable_Rd hw hε hεπ ht hgi)

theorem A_eq (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {t : ℝ} (ht : 0 ≤ t) :
    Ap A0 ε y0 w t = A0 + ∫ v in (0 : ℝ)..t, Ad ε y0 A0 w v := by
  rw [eq_add_integral_of_hasDerivWithinAt ht (fun r hr => hasDerivWithinAt_Ap hw hε hεπ ht hr)
    (continuousOn_Ad hw hε hεπ ht), Ap_zero]
  rfl

theorem K_eq (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {t : ℝ} (ht : 0 ≤ t)
    (hgi : IntervalIntegrable (kg g) volume 0 t) :
    Kp ρ ε y0 A0 w g t = Kp ρ ε y0 A0 w g 0 + ∫ v in (0 : ℝ)..t, Kd ρ ε y0 A0 w g v := by
  have hC := eq_add_integral_of_hasDerivWithinAt ht
    (fun r hr => hasDerivWithinAt_Cp (A0 := A0) (y0 := y0) hw hε hεπ ht hr)
    (continuousOn_Cd hw hε hεπ ht)
  have hKd : ∫ v in (0 : ℝ)..t, Kd ρ ε y0 A0 w g v =
      (∫ v in (0 : ℝ)..t, -(Ap A0 ε y0 w v) * (Zp ε y0 w v ^ 2 + 1) * Zp ε y0 w v / 2) -
        ∫ v in (0 : ℝ)..t, Rd ρ ε y0 A0 w g v :=
    intervalIntegral.integral_sub ((continuousOn_Cd hw hε hεπ ht).intervalIntegrable_of_Icc ht)
      (intervalIntegrable_Rd hw hε hεπ ht hgi)
  simp only [Kp, Rp]
  rw [hKd, hC]
  simp only [intervalIntegral.integral_same, sub_zero]
  ring

theorem u_eq {t : ℝ} : up A0 ε y0 w t = up A0 ε y0 w 0 + ∫ v in (0 : ℝ)..t, ud ε y0 A0 w v := by
  simp [up, ud]

/-- The Girsanov Brownian path `β̃ = β + ∫ thG(Y)`. -/
def βt (q μ ρ ε y0 : ℝ) (w β : ℝ → ℝ) (r : ℝ) : ℝ :=
  β r + ∫ v in (0 : ℝ)..r, thG q μ ρ ε (Yp ε y0 w v)

/-- **The chart state is its initial value plus the integral of its density.** -/
theorem state_eq (hq : 0 < q) (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {t : ℝ}
    (ht : 0 ≤ t) (hG : GoodPath q μ ρ w g β) :
    ((Yp ε y0 w t + Real.sqrt q * βt q μ ρ ε y0 w β t, Ap A0 ε y0 w t, Kp ρ ε y0 A0 w g t,
        up A0 ε y0 w t) : ℝ × ℝ × ℝ × ℝ) =
      (y0, A0, Kp ρ ε y0 A0 w g 0, 0) +
        ∫ v in (0 : ℝ)..t, ((Θd q ρ ε y0 w g v, Ad ε y0 A0 w v, Kd ρ ε y0 A0 w g v,
          ud ε y0 A0 w v) : ℝ × ℝ × ℝ × ℝ) := by
  have hgi := hG.gi t ht
  have i1 := intervalIntegrable_Θd (q := q) (ρ := ρ) (y0 := y0) hw hε hεπ ht hgi
  have i2 := (continuousOn_Ad (A0 := A0) (y0 := y0) hw hε hεπ ht).intervalIntegrable_of_Icc
    (μ := volume) ht
  have i3 := intervalIntegrable_Kd (A0 := A0) (y0 := y0) (ρ := ρ) hw hε hεπ ht hgi
  have i4 := (continuousOn_ud (A0 := A0) (y0 := y0) hw hε hεπ ht).intervalIntegrable_of_Icc
    (μ := volume) ht
  have hpair : ∫ v in (0 : ℝ)..t, ((Θd q ρ ε y0 w g v, Ad ε y0 A0 w v, Kd ρ ε y0 A0 w g v,
      ud ε y0 A0 w v) : ℝ × ℝ × ℝ × ℝ) =
      (∫ v in (0 : ℝ)..t, Θd q ρ ε y0 w g v, ∫ v in (0 : ℝ)..t, Ad ε y0 A0 w v,
        ∫ v in (0 : ℝ)..t, Kd ρ ε y0 A0 w g v, ∫ v in (0 : ℝ)..t, ud ε y0 A0 w v) := by
    simp only [intervalIntegral.integral_of_le ht]
    rw [integral_pair i1.1 (i2.1.prodMk (i3.1.prodMk i4.1)), integral_pair i2.1 (i3.1.prodMk i4.1),
      integral_pair i3.1 i4.1]
  rw [hpair]
  have hΘ := Θ_eq (y0 := y0) hq hw hε hεπ ht (hG.wq t ht) hgi
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [Prod.fst_add]; rw [βt]; exact hΘ
  · simp only [Prod.snd_add, Prod.fst_add]; exact A_eq hw hε hεπ ht
  · simp only [Prod.snd_add, Prod.fst_add]; exact K_eq hw hε hεπ ht hgi
  · simp only [Prod.snd_add]; rw [u_eq]; simp [up]

end IGBlueprint.Lib.ChartPath
