import IGBlueprint.Lib.RadialChordalLawA

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # The law of the chordal driver of a general circle word

The driver of a radial word is `W = w₀ + √q B + qμ t - (1/2) ∫ F`, with the force sum
`F = Σᵢ ρᵢ cot(gapᵢ/2)`. For any weight `ρ' ≠ 0`, the proxy gap `gArt ρ' F = π - 2 arctan(F/ρ')`
has `ρ' cot(gArt/2) = F` (`mul_kg_gArt`). So the driver equation of the word is the driver
equation of the one-force window with weight `ρ'` and gap `gArt` (`goodPath_gArt`), and the chart
Brownian theorem applies (`WinHypG`, file `RadialChordalLawA`).

The chart is taken at a pole whose force term is `c Z` inside the window (a pole mark of weight
`c`, or `c = 0`). The other marks have gaps `gⱼ`, weights `ρⱼ` and chart images `Vh gⱼ`. Then the
singular part of the chart splits over the marks (`Rp_gArt`):

  `R = Σⱼ ∫ ρⱼ u̇ / (Ŵ - xⱼ) + (ρ' - c - Σⱼ ρⱼ) ∫ A (Z² + 1) Z / 4`.

In the chordal clock `v = u(t)` (`W_clock`, `V_clock`):

  `Ŵ = √q b + Σⱼ ρⱼ ∫ dv / (Ŵ - xⱼ) + (ρ' - c - Σⱼ ρⱼ) ∫ Z / (A (Z² + 1)) dv`,
  `xⱼ = xⱼ(0) + ∫ 2 dv / (xⱼ - Ŵ)`.

The last drift is bounded by `|ρ' - c - Σⱼ ρⱼ| / (2A)` (`abs_xc_le`), and it vanishes for the
natural weight `ρ' = c + Σⱼ ρⱼ` when that is nonzero.

On `Ω` (`law_chordal`): under `WinHypG` with the proxy gap, on each path of the time-0 event,
the chart driver in the window clock is this sum with `b = BE`, a Brownian motion of the
time-changed filtration. -/

namespace IGBlueprint.Lib.RadialChordalLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartIto
  IGBlueprint.Lib.ChartGen IGBlueprint.Lib.ChartInst

/-! ### The proxy gap -/

/-- The proxy gap of a force sum `F` for the weight `ρ'`. -/
def gArt (ρ' : ℝ) (F : ℝ → ℝ) (r : ℝ) : ℝ := π - 2 * Real.arctan (F r / ρ')

theorem cot_pi_sub_two_arctan (x : ℝ) : Real.cot ((π - 2 * Real.arctan x) / 2) = x := by
  have e : (π - 2 * Real.arctan x) / 2 = π / 2 - Real.arctan x := by ring
  rw [e, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    ← Real.tan_eq_sin_div_cos, Real.tan_arctan]

theorem kg_gArt (ρ' : ℝ) (F : ℝ → ℝ) (r : ℝ) : kg (gArt ρ' F) r = F r / ρ' :=
  cot_pi_sub_two_arctan _

theorem mul_kg_gArt {ρ' : ℝ} (hρ : ρ' ≠ 0) (F : ℝ → ℝ) (r : ℝ) :
    ρ' * kg (gArt ρ' F) r = F r := by
  rw [kg_gArt]; field_simp

theorem kg_gArt_eq (ρ' : ℝ) (F : ℝ → ℝ) : kg (gArt ρ' F) = fun r => F r / ρ' :=
  funext (kg_gArt ρ' F)

/-- **The driver equation of a word is a one-force driver equation for the proxy gap.** -/
theorem goodPath_gArt {q μ ρ' : ℝ} (hρ : ρ' ≠ 0) {w β F : ℝ → ℝ}
    (hwq : ∀ r, 0 ≤ r →
      w r = w 0 + Real.sqrt q * β r + q * μ * r - (∫ v in (0 : ℝ)..r, F v) / 2)
    (hFi : ∀ r, 0 ≤ r → IntervalIntegrable F volume 0 r) :
    GoodPath q μ ρ' w (gArt ρ' F) β where
  wq r hr := by
    rw [kg_gArt_eq, intervalIntegral.integral_div, hwq r hr]
    field_simp
  gi r hr := by
    rw [kg_gArt_eq]
    exact (hFi r hr).div_const ρ'

/-- The force sum of a family of marks. -/
def forceSum {ι : Type*} [Fintype ι] (ρs : ι → ℝ) (gs : ι → ℝ → ℝ) (r : ℝ) : ℝ :=
  ∑ i, ρs i * kg (gs i) r

theorem integral_forceSum {ι : Type*} [Fintype ι] (ρs : ι → ℝ) (gs : ι → ℝ → ℝ) {r : ℝ}
    (hi : ∀ i, IntervalIntegrable (kg (gs i)) volume 0 r) :
    ∫ v in (0 : ℝ)..r, forceSum ρs gs v = ∑ i, ρs i * ∫ v in (0 : ℝ)..r, kg (gs i) v := by
  simp only [forceSum]
  rw [intervalIntegral.integral_finset_sum fun i _ => (hi i).const_mul (ρs i)]
  simp only [intervalIntegral.integral_const_mul]

theorem intervalIntegrable_forceSum {ι : Type*} [Fintype ι] (ρs : ι → ℝ) (gs : ι → ℝ → ℝ)
    {r : ℝ} (hi : ∀ i, IntervalIntegrable (kg (gs i)) volume 0 r) :
    IntervalIntegrable (forceSum ρs gs) volume 0 r := by
  have h := IntervalIntegrable.sum (Finset.univ : Finset ι) fun i _ => (hi i).const_mul (ρs i)
  refine (intervalIntegrable_congr fun v _ => ?_).1 h
  simp [forceSum]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The proxy gap as a process. -/
def gArtP (ρ' : ℝ) (F : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := π - 2 * Real.arctan (F t ω / ρ')

theorem rp_gArtP (ρ' : ℝ) (F : ℝ≥0 → Ω → ℝ) (ω : Ω) : rp (gArtP ρ' F) ω = gArt ρ' (rp F ω) :=
  rfl

theorem prog_gArtP {𝓗 : Filtration ℝ≥0 mΩ} {F : ℝ≥0 → Ω → ℝ} (hF : IsStronglyProgressive 𝓗 F)
    (ρ' : ℝ) : IsStronglyProgressive 𝓗 (gArtP ρ' F) :=
  prog_comp hF (F := fun x => π - 2 * Real.arctan (x / ρ'))
    (measurable_const.sub (measurable_const.mul (Real.measurable_arctan.comp
      (measurable_id.div_const ρ'))))

/-! ### The singular part split over the marks -/

variable {ε y0 A0 T ρ' c : ℝ} {w F : ℝ → ℝ} {ι : Type*} [Fintype ι] {ρs : ι → ℝ}
  {gs : ι → ℝ → ℝ}

/-- The density of the extra drift in window time. -/
def xd (ε y0 A0 : ℝ) (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  Ap A0 ε y0 w r * (Zp ε y0 w r ^ 2 + 1) * Zp ε y0 w r / 4

/-- The density of the extra drift in the chordal clock. -/
def xc (ε y0 A0 : ℝ) (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  Zp ε y0 w r / (Ap A0 ε y0 w r * (Zp ε y0 w r ^ 2 + 1))

theorem ud_mul_xc (hA0 : 0 < A0) (r : ℝ) :
    ud ε y0 A0 w r * xc ε y0 A0 w r = xd ε y0 A0 w r := by
  have hA := (Ap_pos (ε := ε) (y0 := y0) (w := w) hA0 r).ne'
  have hZ : Zp ε y0 w r ^ 2 + 1 ≠ 0 := by positivity
  simp only [ud, xc, xd]
  field_simp

theorem abs_xc_le (hA0 : 0 < A0) (r : ℝ) :
    |xc ε y0 A0 w r| ≤ 1 / (2 * Ap A0 ε y0 w r) := by
  have hA := Ap_pos (ε := ε) (y0 := y0) (w := w) hA0 r
  set Z := Zp ε y0 w r
  have hZ : 0 < Z ^ 2 + 1 := by positivity
  simp only [xc]
  rw [abs_div, abs_of_pos (mul_pos hA hZ), div_le_div_iff₀ (mul_pos hA hZ) (by positivity)]
  have h1 : 2 * |Z| ≤ Z ^ 2 + 1 := by
    have := sq_nonneg (|Z| - 1)
    rw [sub_sq, sq_abs] at this
    linarith
  nlinarith [abs_nonneg Z]

theorem continuousOn_xd (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hT : 0 ≤ T) :
    ContinuousOn (xd ε y0 A0 w) (Icc 0 T) :=
  ((((continuousOn_Ap hw hε hεπ hT).mul (((continuousOn_Zp hw hε hεπ hT).pow 2).add
    continuousOn_const)).mul (continuousOn_Zp hw hε hεπ hT)).div_const 4)

/-- The singular density of the proxy gap, split over the marks. -/
theorem Rd_gArt (hρ : ρ' ≠ 0) {r : ℝ}
    (hF : F r = c * Zp ε y0 w r + ∑ j, ρs j * kg (gs j) r) :
    Rd ρ' ε y0 A0 w (gArt ρ' F) r =
      ∑ j, Rd (ρs j) ε y0 A0 w (gs j) r + (ρ' - c - ∑ j, ρs j) * xd ε y0 A0 w r := by
  set X := Ap A0 ε y0 w r * (Zp ε y0 w r ^ 2 + 1)
  set Z := Zp ε y0 w r
  have hsum : ∑ j, Rd (ρs j) ε y0 A0 w (gs j) r =
      ∑ j, (X * Z / 4 * ρs j - X / 4 * (ρs j * kg (gs j) r)) :=
    Finset.sum_congr rfl fun j _ => by simp only [Rd, X, Z]; ring
  rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hR : Rd ρ' ε y0 A0 w (gArt ρ' F) r = X * (ρ' * Z - ρ' * kg (gArt ρ' F) r) / 4 := rfl
  rw [hR, mul_kg_gArt hρ, hF]
  simp only [xd, X, Z]
  ring

/-- **The singular part of the proxy gap is the sum of the drifts of the marks**, plus the
extra drift. -/
theorem Rp_gArt (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hT : 0 ≤ T) (hA0 : 0 < A0)
    (hρ : ρ' ≠ 0) (hF : ∀ r ∈ Icc 0 T, F r = c * Zp ε y0 w r + ∑ j, ρs j * kg (gs j) r)
    (hG : ∀ j, GapOn w (gs j) T) (hin : Inside ε y0 w T)
    (h0 : ∀ j, Real.sin (bb ε y0 w (gs j) 0) ≠ 0) {r : ℝ} (hr : r ∈ Icc 0 T) :
    Rp ρ' ε y0 A0 w (gArt ρ' F) r =
      ∑ j, (∫ v in (0 : ℝ)..r,
        ρs j * ud ε y0 A0 w v / (Wh A0 ε y0 w v - Vh A0 ε y0 w (gs j) v)) +
      (ρ' - c - ∑ j, ρs j) * ∫ v in (0 : ℝ)..r, xd ε y0 A0 w v := by
  have hsub : uIcc 0 r ⊆ uIcc 0 T := by
    rw [uIcc_of_le hr.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl hr.2
  have hRi : ∀ j, IntervalIntegrable (Rd (ρs j) ε y0 A0 w (gs j)) volume 0 r := fun j =>
    intervalIntegrable_Rd (y0 := y0) (A0 := A0) hw hε hεπ hr.1 ((hG j).kint.mono_set hsub)
  have hxi : IntervalIntegrable (xd ε y0 A0 w) volume 0 r :=
    (continuousOn_xd (y0 := y0) (A0 := A0) hw hε hεπ hr.1).intervalIntegrable_of_Icc hr.1
  have e1 : Rp ρ' ε y0 A0 w (gArt ρ' F) r = ∫ v in (0 : ℝ)..r,
      ((∑ j, Rd (ρs j) ε y0 A0 w (gs j) v) + (ρ' - c - ∑ j, ρs j) * xd ε y0 A0 w v) := by
    simp only [Rp]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hr.1] at hv
    exact Rd_gArt hρ (hF v ⟨hv.1, hv.2.trans hr.2⟩)
  have hS : IntervalIntegrable (fun v => ∑ j, Rd (ρs j) ε y0 A0 w (gs j) v) volume 0 r := by
    have := IntervalIntegrable.sum (Finset.univ : Finset ι) fun j _ => hRi j
    refine (intervalIntegrable_congr fun v _ => ?_).1 this
    simp
  rw [e1, intervalIntegral.integral_add hS (hxi.const_mul _),
    intervalIntegral.integral_finset_sum fun j _ => hRi j,
    intervalIntegral.integral_const_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Rp_eq hw hε hεπ hT hA0 (hG j) hin (h0 j) hr

/-! ### The chordal clock -/

/-- **The chordal driver in the chordal clock**: a Brownian path, the drifts of the marks and the
extra bounded drift. -/
theorem W_clock (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hT : 0 ≤ T) (hA0 : 0 < A0)
    (hρ : ρ' ≠ 0) (hF : ∀ r ∈ Icc 0 T, F r = c * Zp ε y0 w r + ∑ j, ρs j * kg (gs j) r)
    (hG : ∀ j, GapOn w (gs j) T) (hin : Inside ε y0 w T)
    (h0 : ∀ j, Real.sin (bb ε y0 w (gs j) 0) ≠ 0) {τ : ℝ → ℝ} (hτ : IsInvClock A0 ε y0 w T τ)
    {q : ℝ} {b : ℝ≥0 → ℝ}
    (hdrive : ∀ s : ℝ≥0, (s : ℝ) ≤ up A0 ε y0 w T →
      Real.sqrt q * b s = Wh A0 ε y0 w (τ s) - Rp ρ' ε y0 A0 w (gArt ρ' F) (τ s))
    {s : ℝ≥0} (hs : (s : ℝ) ≤ up A0 ε y0 w T) :
    Wh A0 ε y0 w (τ s) = Real.sqrt q * b s +
      ∑ j, (∫ v in (0 : ℝ)..s, ρs j / (Wh A0 ε y0 w (τ v) - Vh A0 ε y0 w (gs j) (τ v))) +
      (ρ' - c - ∑ j, ρs j) * ∫ v in (0 : ℝ)..s, xc ε y0 A0 w (τ v) := by
  have hv : (s : ℝ) ∈ Icc 0 (up A0 ε y0 w T) := ⟨s.coe_nonneg, hs⟩
  have hj : ∀ j, ∫ v in (0 : ℝ)..s, ρs j / (Wh A0 ε y0 w (τ v) - Vh A0 ε y0 w (gs j) (τ v)) =
      ∫ v in (0 : ℝ)..τ s, ρs j * ud ε y0 A0 w v / (Wh A0 ε y0 w v - Vh A0 ε y0 w (gs j) v) := by
    intro j
    rw [integral_clock hw hε hεπ hA0 hτ
      (fun r => ρs j / (Wh A0 ε y0 w r - Vh A0 ε y0 w (gs j) r)) hv]
    exact intervalIntegral.integral_congr fun r _ => by ring
  have hx : ∫ v in (0 : ℝ)..s, xc ε y0 A0 w (τ v) = ∫ v in (0 : ℝ)..τ s, xd ε y0 A0 w v := by
    rw [integral_clock hw hε hεπ hA0 hτ (xc ε y0 A0 w) hv]
    exact intervalIntegral.integral_congr fun r _ => ud_mul_xc hA0 r
  simp only [hj, hx]
  rw [hdrive s hs, Rp_gArt hw hε hεπ hT hA0 hρ hF hG hin h0 (hτ s hv).1]
  ring

/-- Each mark moves by the chordal Loewner flow in the chordal clock. -/
theorem V_clock (hw : Continuous w) (hε : 0 < ε) (hεπ : ε < π) (hT : 0 ≤ T) (hA0 : 0 < A0)
    {g : ℝ → ℝ} (hG : GapOn w g T) (hin : Inside ε y0 w T)
    (h0 : Real.sin (bb ε y0 w g 0) ≠ 0) {τ : ℝ → ℝ} (hτ : IsInvClock A0 ε y0 w T τ)
    {s : ℝ} (hs : s ∈ Icc 0 (up A0 ε y0 w T)) :
    Vh A0 ε y0 w g (τ s) = Vh A0 ε y0 w g 0 +
      ∫ v in (0 : ℝ)..s, 2 / (Vh A0 ε y0 w g (τ v) - Wh A0 ε y0 w (τ v)) := by
  rw [integral_clock hw hε hεπ hA0 hτ (fun r => 2 / (Vh A0 ε y0 w g r - Wh A0 ε y0 w r)) hs,
    Vh_eq hw hε hεπ hT hA0 hG hin h0 (hτ s hs).1]
  congr 1
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [fV]; ring

/-! ### On `Ω` -/

variable {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {q μ : ℝ} {p : Prm} {cap : ℝ≥0}
  {a0 : Ω → ℝ} {w' Fp β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω}

/-- **The law of the chordal driver of a word.** Under `WinHypG` for the proxy gap of the force
sum `Fp`, the chart driver read in the window clock is a Brownian motion of the time-changed
filtration (times `√q`), plus the drifts `ρⱼ/(Ŵ - xⱼ)` of the marks, plus the bounded extra
drift; each mark moves by the chordal Loewner flow. -/
theorem law_chordal (hρ : ρ' ≠ 0)
    (h : WinHypG 𝓗 P q μ ρ' p cap a0 w' (gArtP ρ' Fp) β βt m G) :
    IsFilteredBrownianReal (Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono)
      (BE q ρ' p cap a0 w' (gArtP ρ' Fp) βt G) P ∧
    ∀ ω ∈ G, ∀ (gs : ι → ℝ → ℝ),
      (∀ r ∈ Icc 0 (S2 p w' G cap ω : ℝ), rp Fp ω r =
        c * Zp p.ε (ChartProc.y0 p w' ω) (rp w' ω) r + ∑ j, ρs j * kg (gs j) r) →
      (∀ j, GapOn (rp w' ω) (gs j) (S2 p w' G cap ω)) →
      (∀ j, Real.sin (bb p.ε (ChartProc.y0 p w' ω) (rp w' ω) (gs j) 0) ≠ 0) →
      ∀ s : ℝ≥0, (s : ℝ) ≤ up (a0 ω) p.ε (ChartProc.y0 p w' ω) (rp w' ω) (S2 p w' G cap ω) →
        WE q ρ' p cap a0 w' (gArtP ρ' Fp) βt G s ω =
          Real.sqrt q * BE q ρ' p cap a0 w' (gArtP ρ' Fp) βt G s ω +
          ∑ j, (∫ v in (0 : ℝ)..s, ρs j /
            (WE q ρ' p cap a0 w' (gArtP ρ' Fp) βt G v.toNNReal ω -
              Vh (a0 ω) p.ε (ChartProc.y0 p w' ω) (rp w' ω) (gs j)
                (tauW q ρ' p cap a0 w' (gArtP ρ' Fp) βt G v.toNNReal ω))) +
          (ρ' - c - ∑ j, ρs j) * ∫ v in (0 : ℝ)..s, xc p.ε (ChartProc.y0 p w' ω) (a0 ω) (rp w' ω)
            (tauW q ρ' p cap a0 w' (gArtP ρ' Fp) βt G v.toNNReal ω) := by
  refine ⟨h.isFilteredBrownianReal_XW, fun ω hω gs hF hG h0 s hs => ?_⟩
  have hW := W_clock (ρs := ρs) (c := c) (F := rp Fp ω) (continuous_rp h.hwc ω) h.hε h.hεπ
    (S2 p w' G cap ω).coe_nonneg (h.a0_pos hω) hρ hF hG (h.inside hω) h0 (h.inv hω)
    (q := q) (b := fun s => BE q ρ' p cap a0 w' (gArtP ρ' Fp) βt G s ω)
    (fun s hs => by
      simpa only [Real.toNNReal_coe, rp_gArtP] using h.drive hω s hs) hs
  simp only [Real.toNNReal_coe] at hW
  simpa only [WE] using hW

/-! ### The order of the chordal force points -/

/-- Two marks on the same side of the driver (the half angles `bb` to the pole have sines of the
same sign) keep the order of their gaps in the chart. -/
theorem Vh_le_Vh {g₁ g₂ : ℝ → ℝ} (hA0 : 0 < A0) {r : ℝ}
    (hside : 0 < Real.sin (bb ε y0 w g₁ r) * Real.sin (bb ε y0 w g₂ r))
    (hle : g₁ r ≤ g₂ r) (hπ : g₂ r - g₁ r ≤ 2 * π) :
    Vh A0 ε y0 w g₁ r ≤ Vh A0 ε y0 w g₂ r := by
  have hA := Ap_pos (ε := ε) (y0 := y0) (w := w) hA0 r
  have h1 : Real.sin (bb ε y0 w g₁ r) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hside; exact lt_irrefl _ hside
  have h2 : Real.sin (bb ε y0 w g₂ r) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hside; exact lt_irrefl _ hside
  have hd := cot_sub_cot h2 h1
  have e : bb ε y0 w g₁ r - bb ε y0 w g₂ r = (g₂ r - g₁ r) / 2 := by simp only [bb]; ring
  rw [e] at hd
  have hs : 0 ≤ Real.sin ((g₂ r - g₁ r) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hc : 0 ≤ Real.cot (bb ε y0 w g₂ r) - Real.cot (bb ε y0 w g₁ r) := by
    rw [hd, mul_comm]; exact div_nonneg hs hside.le
  simp only [Vh]
  nlinarith

end IGBlueprint.Lib.RadialChordalLaw
