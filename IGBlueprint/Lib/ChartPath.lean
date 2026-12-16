import IGBlueprint.Lib.WinCanon
import IGBlueprint.Lib.ChartGen

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

/-! # The chart processes along one path

Along a driver path `w`, a gap path `g` and a Brownian path `β` with

  `w r = w 0 + √q β r + qμ r - (ρ/2) ∫₀ʳ cot(g/2)`,

the canonical window (`WinDet`: `Y = Yp`, `Z = Zp`, `A = Ap`, `C = Cp`, `u = up`) gives

* the singular part `R = ∫ Rd`, `Rd = A(Z²+1)(ρZ - ρ cot(g/2))/4`, and `K = C - R`;
* the Girsanov drift `thG(Y) = ((q-6-ρ)/2 Z + qμ)/√q` and `β̃ = β + ∫ thG(Y)`;
* `Θ = Y + √q β̃ = y0 + ∫ Θd`, `Θd = (q-4-ρ)/2 Z + (ρ/2) cot(g/2)` (`Θ_eq`);
* the chart martingale path `Mp = (A Z + C - R)/√q` (`Mp_zero`).

While `Y ∈ [ε, 2π - ε]` the densities satisfy the relations of `ChartGen.itoGen_chartΦ`
(`itoGen_chart_eq_zero`) and the chart exponent is `ν Mp - ν² u/2` (`chartH_eq`). -/

namespace IGBlueprint.Lib.ChartPath

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartGen InteractingSLE

variable (q μ ρ ε y0 A0 : ℝ) (w g β : ℝ → ℝ)

/-- `cot(g/2)`. -/
def kg (r : ℝ) : ℝ := Real.cot (g r / 2)

/-- The density of the singular part. -/
def Rd (r : ℝ) : ℝ :=
  Ap A0 ε y0 w r * (Zp ε y0 w r ^ 2 + 1) * (ρ * Zp ε y0 w r - ρ * kg g r) / 4

/-- The singular part `R`. -/
def Rp (r : ℝ) : ℝ := ∫ v in (0 : ℝ)..r, Rd ρ ε y0 A0 w g v

/-- `K = C - R`. -/
def Kp (r : ℝ) : ℝ := Cp A0 ε y0 w r - Rp ρ ε y0 A0 w g r

/-- The density of `K`. -/
def Kd (r : ℝ) : ℝ :=
  -(Ap A0 ε y0 w r) * (Zp ε y0 w r ^ 2 + 1) * Zp ε y0 w r / 2 - Rd ρ ε y0 A0 w g r

/-- The density of `A`. -/
def Ad (r : ℝ) : ℝ := -(Ap A0 ε y0 w r) * (Zp ε y0 w r ^ 2 + 1) / 2

/-- The density of `u`. -/
def ud (r : ℝ) : ℝ := Ap A0 ε y0 w r ^ 2 * (Zp ε y0 w r ^ 2 + 1) ^ 2 / 4

/-- The density of `Θ`. -/
def Θd (r : ℝ) : ℝ := (q - 4 - ρ) / 2 * Zp ε y0 w r + ρ / 2 * kg g r

/-- The Girsanov drift as a function of the relative pole. -/
def thG (y : ℝ) : ℝ := ((q - 6 - ρ) / 2 * gDrift 1 0 ε y + q * μ) / Real.sqrt q

/-- The chart martingale path `(A Z + C - R)/√q`. -/
def Mp (r : ℝ) : ℝ :=
  (Ap A0 ε y0 w r * Zp ε y0 w r + Cp A0 ε y0 w r - Rp ρ ε y0 A0 w g r) / Real.sqrt q

theorem Mp_zero : Mp q ρ ε y0 A0 w g 0 = 0 := by
  simp [Mp, Rp, Ap_zero, Cp_zero]

variable {q μ ρ ε y0 A0 w g β}

theorem Yp_eq (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {r : ℝ} (hr : 0 ≤ r) :
    Yp ε y0 w r = y0 - (w r - w 0) + ∫ v in (0 : ℝ)..r, Zp ε y0 w v := by
  rw [Yp, pathSol_eq (admissible_one hε hεπ) (continuous_shift hw) hr]
  rfl

theorem intervalIntegrable_Zp (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {r : ℝ}
    (hr : 0 ≤ r) : IntervalIntegrable (Zp ε y0 w) volume 0 r :=
  (continuousOn_Zp hw hε hεπ hr).intervalIntegrable_of_Icc hr

/-- **`Θ = Y + √q β̃` is `y0 + ∫ Θd`.** -/
theorem Θ_eq (hq : 0 < q) (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) {r : ℝ} (hr : 0 ≤ r)
    (hwq : w r = w 0 + Real.sqrt q * β r + q * μ * r - ρ / 2 * ∫ v in (0 : ℝ)..r, kg g v)
    (hgi : IntervalIntegrable (kg g) volume 0 r) :
    Yp ε y0 w r + Real.sqrt q * (β r + ∫ v in (0 : ℝ)..r, thG q μ ρ ε (Yp ε y0 w v)) =
      y0 + ∫ v in (0 : ℝ)..r, Θd q ρ ε y0 w g v := by
  have hsq : Real.sqrt q ≠ 0 := Real.sqrt_ne_zero'.2 hq
  have hZi := intervalIntegrable_Zp (y0 := y0) hw hε hεπ hr
  have h1 : ∫ v in (0 : ℝ)..r, thG q μ ρ ε (Yp ε y0 w v) =
      ((q - 6 - ρ) / 2 * (∫ v in (0 : ℝ)..r, Zp ε y0 w v) + q * μ * r) / Real.sqrt q := by
    have e : ∀ v, thG q μ ρ ε (Yp ε y0 w v) =
        ((q - 6 - ρ) / 2 * Zp ε y0 w v + q * μ) / Real.sqrt q := fun v => rfl
    simp only [e]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      ((hZi.const_mul _)) intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero]
    ring
  have h2 : ∫ v in (0 : ℝ)..r, Θd q ρ ε y0 w g v =
      (q - 4 - ρ) / 2 * (∫ v in (0 : ℝ)..r, Zp ε y0 w v) +
        ρ / 2 * ∫ v in (0 : ℝ)..r, kg g v := by
    simp only [Θd]
    rw [intervalIntegral.integral_add (hZi.const_mul _) (hgi.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [Yp_eq hw hε hεπ hr, h1, h2, hwq]
  field_simp
  ring

/-! ### The density relations inside the window -/

theorem cot_sq_add_one {y : ℝ} (hs : Real.sin y ≠ 0) :
    Real.cot y ^ 2 + 1 = 1 / Real.sin y ^ 2 := by
  rw [Real.cot_eq_cos_div_sin]
  have := Real.sin_sq_add_cos_sq y
  field_simp
  linarith

/-- Inside the window, `Zp` is `cot(Y/2)` and `sin(Y/2) ≠ 0`. -/
theorem Zp_of_mem {r : ℝ} (hin : Yp ε y0 w r ∈ Icc ε (2 * π - ε)) :
    Zp ε y0 w r = Real.cot (Yp ε y0 w r / 2) := by
  rw [Zp, gDrift_of_mem hin]; ring

theorem sin_ne_of_mem (hε : 0 < ε) {r : ℝ} (hin : Yp ε y0 w r ∈ Icc ε (2 * π - ε)) :
    Real.sin (Yp ε y0 w r / 2) ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi (by linarith [hin.1]) (by linarith [hin.2])).ne'

/-- **The chart observable has no drift inside the window.** -/
theorem itoGen_chart_eq_zero (hq : 0 < q) (hε : 0 < ε) (ν : ℝ) {r b : ℝ}
    (hin : Yp ε y0 w r ∈ Icc ε (2 * π - ε)) :
    Ito.itoGen (chartΦ q ν)
      ((Yp ε y0 w r + Real.sqrt q * b, Ap A0 ε y0 w r, Kp ρ ε y0 A0 w g r, up A0 ε y0 w r), b)
      (Θd q ρ ε y0 w g r, Ad ε y0 A0 w r, Kd ρ ε y0 A0 w g r, ud ε y0 A0 w r) = 0 := by
  have hY : Yp ε y0 w r + Real.sqrt q * b - Real.sqrt q * b = Yp ε y0 w r := by ring
  have hs := sin_ne_of_mem hε hin
  have hZ := Zp_of_mem hin
  have hZ2 := cot_sq_add_one hs
  refine itoGen_chartΦ hq ν (by rw [hY]; exact hs) ?_ ?_ ?_
  · rw [hY, Ad, hZ, hZ2]; ring
  · rw [hY, ud, hZ, hZ2]; ring
  · rw [hY, Ad, Kd, Θd, Rd, hZ, hZ2]
    rw [Real.cot_eq_cos_div_sin]
    field_simp
    ring

/-- Inside the window the chart exponent is `ν Mp - ν² u/2`. -/
theorem chartH_eq (ν : ℝ) {r b : ℝ} (hin : Yp ε y0 w r ∈ Icc ε (2 * π - ε)) :
    chartH q ν
      ((Yp ε y0 w r + Real.sqrt q * b, Ap A0 ε y0 w r, Kp ρ ε y0 A0 w g r, up A0 ε y0 w r), b) =
      ν * Mp q ρ ε y0 A0 w g r - ν ^ 2 / 2 * up A0 ε y0 w r := by
  have hY : Yp ε y0 w r + Real.sqrt q * b - Real.sqrt q * b = Yp ε y0 w r := by ring
  simp only [chartH, hY, Mp, Kp]
  rw [← Zp_of_mem hin]
  ring

end IGBlueprint.Lib.ChartPath
