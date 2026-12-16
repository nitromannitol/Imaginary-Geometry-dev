import IGBlueprint.Lib.OneLaw
import IGBlueprint.Lib.GapContraction
import IGBlueprint.Lib.ChartChord
import InteractingSLE.Spec.Supplement.LP4HalfBallFuture
import InteractingSLE.Spec.Ito.FiltrationBasic

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # The one-force radial process after a time `s`, as window input

On a space with a Brownian motion `B`, the radial process `radProc` read after time `s`:
the driver `wS r = W (s + r)`, the gap `gS r = V₀ (s + r) - W (s + r)` and the Brownian
increments `βS r = B (s + r) - B s`. They are continuous for every `ω` and adapted to the usual
augmentation `𝓗` of the shifted construction filtration, `βS` is a Brownian motion of `𝓗`, and
off a null set the paths satisfy the driver equation (`GoodPath`) and the gap hypotheses
(`GapOn`) of the window. -/

namespace IGBlueprint.Lib.ChartRad

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw
  IGBlueprint.Lib.GapPath IGBlueprint.Lib.ChartPath IGBlueprint.Lib.GapLimit

/-! ### Bounds for `csc` -/

theorem inv_sin_half_le {v : ℝ} (h0 : 0 < v) (h1 : v < 2 * π) :
    (Real.sin (v / 2))⁻¹ ≤ π * v⁻¹ + π * (2 * π - v)⁻¹ := by
  have hpi := Real.pi_pos
  have hb : 0 < 2 * π - v := by linarith
  have hp1 : 0 ≤ π * (2 * π - v)⁻¹ := by positivity
  have hp2 : 0 ≤ π * v⁻¹ := by positivity
  rcases le_total v π with hv | hv
  · have hs := Real.mul_le_sin (x := v / 2) (by linarith) (by linarith)
    have hpos : 0 < 2 / π * (v / 2) := by positivity
    have : (Real.sin (v / 2))⁻¹ ≤ (2 / π * (v / 2))⁻¹ := inv_anti₀ hpos hs
    have e : (2 / π * (v / 2))⁻¹ = π * v⁻¹ := by field_simp
    linarith
  · have hs := Real.mul_le_sin (x := (2 * π - v) / 2) (by linarith) (by linarith)
    have e1 : Real.sin ((2 * π - v) / 2) = Real.sin (v / 2) := by
      rw [show (2 * π - v) / 2 = π - v / 2 by ring, Real.sin_pi_sub]
    rw [e1] at hs
    have hpos : 0 < 2 / π * ((2 * π - v) / 2) := by positivity
    have : (Real.sin (v / 2))⁻¹ ≤ (2 / π * ((2 * π - v) / 2))⁻¹ := inv_anti₀ hpos hs
    have e : (2 / π * ((2 * π - v) / 2))⁻¹ = π * (2 * π - v)⁻¹ := by field_simp
    linarith

theorem intervalIntegrable_csc {X : Angle} {t : ℝ≥0} (hX : Continuous X)
    (h : noCollisionTime X t) :
    IntervalIntegrable (fun u : ℝ => (Real.sin (X u.toNNReal / 2))⁻¹) volume 0 t := by
  obtain ⟨hae, h1, h2⟩ := h
  have hg : IntervalIntegrable (fun u : ℝ => π * (X u.toNNReal)⁻¹ + π * (2 * π - X u.toNNReal)⁻¹)
      volume 0 t := (h1.const_mul π).add (h2.const_mul π)
  have hxc : Continuous fun u : ℝ => X u.toNNReal := hX.comp continuous_real_toNNReal
  refine hg.mono_fun ?_ ?_
  · exact ((Real.continuous_sin.comp (hxc.div_const 2)).measurable.inv).aestronglyMeasurable
  · have hsub : uIoc (0 : ℝ) t ⊆ Icc 0 t := by
      rw [uIoc_of_le (NNReal.coe_nonneg t)]; exact Ioc_subset_Icc_self
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae] with u hu
    have hpi := Real.pi_pos
    have hs : 0 < Real.sin (X u.toNNReal / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2])
    have hp1 : 0 < π * (X u.toNNReal)⁻¹ := by have := hu.1; positivity
    have hp2 : 0 < π * (2 * π - X u.toNNReal)⁻¹ := by
      have : 0 < 2 * π - X u.toNNReal := by linarith [hu.2]
      positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (add_pos hp1 hp2), abs_of_pos (inv_pos.2 hs)]
    exact inv_sin_half_le hu.1 hu.2

/-! ### Shifting integrals and almost-everywhere statements -/

theorem integral_shift (f : ℝ≥0 → ℝ) (s : ℝ≥0) {r : ℝ} (hr : 0 ≤ r) :
    ∫ u in (s : ℝ)..(s + r), f u.toNNReal = ∫ v in (0 : ℝ)..r, f (s + v.toNNReal) := by
  have h : ∫ v in (0 : ℝ)..r, f (v + (s : ℝ)).toNNReal =
      ∫ u in (0 + (s : ℝ))..(r + s), f u.toNNReal :=
    intervalIntegral.integral_comp_add_right (fun u : ℝ => f u.toNNReal) (s : ℝ)
  rw [zero_add] at h
  rw [add_comm (s : ℝ) r, ← h]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le hr] at hv
  congr 1
  rw [Real.toNNReal_add hv.1 s.coe_nonneg, Real.toNNReal_coe, add_comm]

theorem intervalIntegrable_shift {f : ℝ≥0 → ℝ} (s : ℝ≥0) {r : ℝ} (hr : 0 ≤ r)
    (hf : IntervalIntegrable (fun u : ℝ => f u.toNNReal) volume 0 (s + r)) :
    IntervalIntegrable (fun v : ℝ => f (s + v.toNNReal)) volume 0 r := by
  have h1 : IntervalIntegrable (fun u : ℝ => f u.toNNReal) volume s (s + r) :=
    hf.mono_set (by
      rw [uIcc_of_le (by linarith [s.coe_nonneg]), uIcc_of_le (by linarith [s.coe_nonneg])]
      exact Icc_subset_Icc s.coe_nonneg le_rfl)
  have h2 : IntervalIntegrable (fun v : ℝ => f (v + (s : ℝ)).toNNReal) volume
      ((s : ℝ) - s) (s + r - s) := h1.comp_add_right (s : ℝ)
  rw [sub_self, add_sub_cancel_left] at h2
  refine (intervalIntegrable_congr fun v hv => ?_).1 h2
  rw [uIoc_of_le hr] at hv
  congr 1
  rw [Real.toNNReal_add hv.1.le s.coe_nonneg, Real.toNNReal_coe, add_comm]

theorem ae_shift {p : ℝ → Prop} (s : ℝ≥0) {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ᵐ u ∂volume.restrict (Icc 0 ((s : ℝ) + T)), p u) :
    ∀ᵐ v : ℝ, v ∈ Icc 0 T → p (v + (s : ℝ)) := by
  rw [ae_restrict_iff' measurableSet_Icc] at h
  have hq : ∀ᵐ v ∂(volume : Measure ℝ), (v + (s : ℝ)) ∈ Icc 0 ((s : ℝ) + T) →
      p (v + (s : ℝ)) :=
    (quasiMeasurePreserving_add_right volume (s : ℝ)).ae h
  filter_upwards [hq] with v hv hvT
  exact hv ⟨by linarith [hvT.1, s.coe_nonneg], by linarith [hvT.2]⟩

theorem cotInt_split {G : Angle}
    (hci : ∀ t : ℝ≥0, IntervalIntegrable (fun u : ℝ => Real.cot (G u.toNNReal / 2)) volume 0 t)
    (s : ℝ≥0) {r : ℝ} (hr : 0 ≤ r) :
    cotInt G (s + r.toNNReal) = cotInt G s +
      ∫ v in (0 : ℝ)..r, Real.cot (G (s + v.toNNReal) / 2) := by
  unfold cotInt
  have hsr : ((s + r.toNNReal : ℝ≥0) : ℝ) = s + r := by
    rw [NNReal.coe_add, Real.coe_toNNReal r hr]
  have h1 := hci s
  have h2 : IntervalIntegrable (fun u : ℝ => Real.cot (G u.toNNReal / 2)) volume
      (s : ℝ) ((s + r.toNNReal : ℝ≥0) : ℝ) :=
    (hci (s + r.toNNReal)).mono_set (by
      rw [hsr, uIcc_of_le (by linarith [s.coe_nonneg]), uIcc_of_le (by linarith [s.coe_nonneg])]
      exact Icc_subset_Icc s.coe_nonneg le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hsr,
    integral_shift (fun u => Real.cot (G u / 2)) s hr]

/-! ### The shifted processes -/

section Proc

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
variable {q ρ μ w x : ℝ}

/-- The driver after `s`. -/
def wS (q ρ μ w x : ℝ) (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (r : ℝ≥0) (ω : Ω) : ℝ :=
  (radProc q ρ μ w x B ω).W (s + r)

/-- The gap after `s`. -/
def gS (q ρ μ w x : ℝ) (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (r : ℝ≥0) (ω : Ω) : ℝ :=
  (radProc q ρ μ w x B ω).V 0 (s + r) - (radProc q ρ μ w x B ω).W (s + r)

/-- The Brownian increments after `s`. -/
def βS (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (r : ℝ≥0) (ω : Ω) : ℝ := B (s + r) ω - B s ω

/-- The window filtration: the usual augmentation of the shifted construction filtration. -/
def 𝓗 (q ρ μ x : ℝ) (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (hρ : -2 < ρ) (P : Measure Ω) (s : ℝ≥0) : Filtration ℝ≥0 mΩ :=
  usualAugmentation (LP.LP4HB.shiftFiltration (radFilt q ρ μ x hBm hBc hρ) s) P

theorem gS_eq_of_fin {ω : Ω} (h : Fin q ρ μ x B ω) (s r : ℝ≥0) :
    gS q ρ μ w x B s r ω = gapPath q ρ μ x B ω (s + r) := by
  simp only [gS, radProc_W, radProc_V, h, if_true]
  ring

theorem continuous_wS (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ) (s : ℝ≥0) (ω : Ω) :
    Continuous (wS q ρ μ w x B s · ω) :=
  (continuous_radProc hBc hρ ω).1.comp (continuous_const.add continuous_id)

theorem continuous_gS (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ) (s : ℝ≥0) (ω : Ω) :
    Continuous (gS q ρ μ w x B s · ω) :=
  (((continuous_radProc hBc hρ ω).2 0).comp (continuous_const.add continuous_id)).sub
    ((continuous_radProc hBc hρ ω).1.comp (continuous_const.add continuous_id))

theorem continuous_βS (hBc : ∀ ω, Continuous (B · ω)) (s : ℝ≥0) (ω : Ω) :
    Continuous (βS B s · ω) :=
  ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const

theorem βS_zero (s : ℝ≥0) (ω : Ω) : βS B s 0 ω = 0 := by simp [βS]

theorem le_𝓗 (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ)
    (s r : ℝ≥0) :
    radFilt q ρ μ x hBm hBc hρ (s + r) ≤ 𝓗 q ρ μ x hBm hBc hρ P s r :=
  (Ito.le_usualAugmentation (LP.LP4HB.shiftFiltration (radFilt q ρ μ x hBm hBc hρ) s) P r :)

theorem measurable_radW (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (hρ : -2 < ρ) (t : ℝ≥0) :
    Measurable[radFilt q ρ μ x hBm hBc hρ t] fun ω => (radProc q ρ μ w x B ω).W t := by
  have ha : 0 < (ρ + 2) / 2 := by linarith
  set F := radFilt q ρ μ x hBm hBc hρ
  have hBad : ∀ t, Measurable[F t] (B t) := adapted_radFilt hBm hBc hρ
  have hG : Measurable[F t] fun ω => gapPath q ρ μ x B ω t := gLim_measurable F hBad hBc ha t
  have hC : Measurable[F t] fun ω => cotInt (gapPath q ρ μ x B ω) t :=
    measurable_cotInt_gLim F hBad hBc ha le_rfl
  have hfin := measurableSet_radFilt (q := q) (μ := μ) (x := x) hBm hBc hρ t
  simp only [radProc_W]
  exact Measurable.ite hfin ((measurable_const.add hC).sub hG) measurable_const

theorem measurable_radV (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (hρ : -2 < ρ) (t : ℝ≥0) :
    Measurable[radFilt q ρ μ x hBm hBc hρ t] fun ω => (radProc q ρ μ w x B ω).V 0 t := by
  have ha : 0 < (ρ + 2) / 2 := by linarith
  set F := radFilt q ρ μ x hBm hBc hρ
  have hBad : ∀ t, Measurable[F t] (B t) := adapted_radFilt hBm hBc hρ
  have hC : Measurable[F t] fun ω => cotInt (gapPath q ρ μ x B ω) t :=
    measurable_cotInt_gLim F hBad hBc ha le_rfl
  have hfin := measurableSet_radFilt (q := q) (μ := μ) (x := x) hBm hBc hρ t
  simp only [radProc_V, if_true]
  exact Measurable.ite hfin (measurable_const.add hC) measurable_const

theorem measurable_wS (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (hρ : -2 < ρ) (s r : ℝ≥0) :
    Measurable[𝓗 q ρ μ x hBm hBc hρ P s r] (wS q ρ μ w x B s r) :=
  (measurable_radW hBm hBc hρ (s + r)).mono (le_𝓗 hBm hBc hρ s r) le_rfl

theorem measurable_gS (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω))
    (hρ : -2 < ρ) (s r : ℝ≥0) :
    Measurable[𝓗 q ρ μ x hBm hBc hρ P s r] (gS q ρ μ w x B s r) :=
  ((measurable_radV hBm hBc hρ (s + r)).sub (measurable_radW hBm hBc hρ (s + r))).mono
    (le_𝓗 hBm hBc hρ s r) le_rfl

theorem isFilteredBrownianReal_βS [IsProbabilityMeasure P] (hB : IsBrownianReal B P)
    (hBm : ∀ r, Measurable (B r)) (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ)
    (hx : x ∈ Icc 0 (2 * π)) (s : ℝ≥0) :
    IsFilteredBrownianReal (𝓗 q ρ μ x hBm hBc hρ P s) (βS B s) P :=
  Ito.isFilteredBrownianReal_usualAugmentation
    (LP.LP4HB.isFilteredBrownianReal_shift
      (isFilteredBrownianReal_radFilt (q := q) (μ := μ) hB hBm hBc hρ hx) s)

/-- The good event of the construction. -/
def GoodE (q ρ μ x : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  Fin q ρ μ x B ω ∧ ∀ t : ℝ≥0, gLim ((ρ + 2) / 2) (q * μ) (-Real.sqrt q) x B t ω =
    x + B t ω * -Real.sqrt q + ∫ r in (0 : ℝ)..t,
      ((ρ + 2) / 2 * Real.cot (gLim ((ρ + 2) / 2) (q * μ) (-Real.sqrt q) x B r.toNNReal ω / 2)
        - q * μ)

theorem ae_goodE (hB : IsBrownianReal B P) (hBm : ∀ r, Measurable (B r))
    (hBc : ∀ ω, Continuous (B · ω)) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) :
    ∀ᵐ ω ∂P, GoodE q ρ μ x B ω :=
  ae_fin_eq hB hBm hBc hρ hx

/-- The radial driver formula on the good event. -/
theorem radW_eq {ω : Ω} (hq : 0 < q) (hρ : -2 < ρ) (hBc : ∀ ω, Continuous (B · ω))
    (h : GoodE q ρ μ x B ω) (t : ℝ≥0) :
    (radProc q ρ μ w x B ω).W t = w + Real.sqrt q * B t ω + q * μ * t -
      ρ / 2 * cotInt (gapPath q ρ μ x B ω) t := by
  have hg := goodGap_gapPath (μ := μ) hBc hρ h.1 h.2
  rw [radProc_W, if_pos h.1, hg.2.2.2 t]
  ring

/-- **The driver equation after `s`.** -/
theorem goodPath_of_goodE {ω : Ω} (hq : 0 < q) (hρ : -2 < ρ) (hBc : ∀ ω, Continuous (B · ω))
    (h : GoodE q ρ μ x B ω) (s : ℝ≥0) :
    GoodPath q μ ρ (ChartProc.rp (wS q ρ μ w x B s) ω) (ChartProc.rp (gS q ρ μ w x B s) ω)
      (ChartProc.rp (βS B s) ω) := by
  have hg := goodGap_gapPath (μ := μ) hBc hρ h.1 h.2
  set G := gapPath q ρ μ x B ω
  have hci : ∀ t : ℝ≥0, IntervalIntegrable (fun u : ℝ => Real.cot (G u.toNNReal / 2)) volume 0 t :=
    fun t => GapContraction.intervalIntegrable_cot hg.1 (hg.2.2.1 t)
  have hkg : ∀ r : ℝ, kg (ChartProc.rp (gS q ρ μ w x B s) ω) r =
      Real.cot (G (s + r.toNNReal) / 2) := fun r => by
    simp only [kg, ChartProc.rp, gS_eq_of_fin h.1]; rfl
  have hgi : ∀ r, 0 ≤ r → IntervalIntegrable (kg (ChartProc.rp (gS q ρ μ w x B s) ω)) volume 0 r :=
    fun r hr => by
      have := intervalIntegrable_shift (f := fun u => Real.cot (G u / 2)) s hr (by
        have h2 := hci (s + r.toNNReal)
        simpa [Real.coe_toNNReal r hr] using h2)
      exact (intervalIntegrable_congr fun v _ => (hkg v).symm).1 this
  refine ⟨fun r hr => ?_, hgi⟩
  simp only [ChartProc.rp, wS, βS]
  rw [radW_eq hq hρ hBc h, radW_eq hq hρ hBc h]
  have hsplit : cotInt G (s + r.toNNReal) = cotInt G s +
      ∫ v in (0 : ℝ)..r, kg (ChartProc.rp (gS q ρ μ w x B s) ω) v := by
    rw [cotInt_split hci s hr]
    congr 1
    exact intervalIntegral.integral_congr fun v _ => (hkg v).symm
  simp only [Real.toNNReal_zero, add_zero]
  rw [hsplit, NNReal.coe_add, Real.coe_toNNReal r hr]
  change _ = w + Real.sqrt q * B s ω + q * μ * s - ρ / 2 * cotInt G s + _ + _ - _
  ring

/-- **The gap hypotheses of the window after `s`.** -/
theorem gapOn_of_goodE {ω : Ω} (hq : 0 < q) (hρ : -2 < ρ) (hBc : ∀ ω, Continuous (B · ω))
    (h : GoodE q ρ μ x B ω) (s : ℝ≥0) {T : ℝ} (hT : 0 ≤ T) :
    GapOn (ChartProc.rp (wS q ρ μ w x B s) ω) (ChartProc.rp (gS q ρ μ w x B s) ω) T := by
  have hg := goodGap_gapPath (μ := μ) hBc hρ h.1 h.2
  set G := gapPath q ρ μ x B ω
  have hgv : ∀ r : ℝ, ChartProc.rp (gS q ρ μ w x B s) ω r = G (s + r.toNNReal) := fun r => by
    simp only [ChartProc.rp, gS_eq_of_fin h.1]; rfl
  have hGP := goodPath_of_goodE (w := w) hq hρ hBc h s
  have hsT : ((s + T.toNNReal : ℝ≥0) : ℝ) = s + T := by
    rw [NNReal.coe_add, Real.coe_toNNReal T hT]
  refine ⟨ChartProc.continuous_rp (continuous_gS hBc hρ s) ω, fun r => ?_, fun r hr => ?_, ?_, ?_, ?_⟩
  · rw [hgv]; exact hg.2.1 _
  · -- g = V₀ - W with V₀ = w + x + cotInt G, so g r - g 0 = -(w r - w 0) + ∫ kg
    have e1 : ∀ v : ℝ, ChartProc.rp (gS q ρ μ w x B s) ω v =
        w + x + cotInt G (s + v.toNNReal) - ChartProc.rp (wS q ρ μ w x B s) ω v := fun v => by
      simp only [ChartProc.rp, gS, wS, radProc_V, if_pos h.1, if_true]
      rfl
    have hsplit : cotInt G (s + r.toNNReal) = cotInt G s +
        ∫ v in (0 : ℝ)..r, kg (ChartProc.rp (gS q ρ μ w x B s) ω) v := by
      have hci : ∀ t : ℝ≥0, IntervalIntegrable (fun u : ℝ => Real.cot (G u.toNNReal / 2)) volume 0 t :=
        fun t => GapContraction.intervalIntegrable_cot hg.1 (hg.2.2.1 t)
      rw [cotInt_split hci s hr.1]
      congr 1
      refine intervalIntegral.integral_congr fun v _ => ?_
      simp only [kg, hgv]
    rw [e1, e1 0, hsplit]
    simp only [Real.toNNReal_zero, add_zero]
    ring
  · -- almost every time is not a collision
    have hae := (hg.2.2.1 (s + T.toNNReal)).1
    rw [hsT] at hae
    have h2 := ae_shift (p := fun u => G u.toNNReal ∈ Ioo 0 (2 * π)) s hT hae
    filter_upwards [h2] with v hv hvT
    rw [hgv]
    have := hv hvT
    rwa [Real.toNNReal_add hvT.1 s.coe_nonneg, Real.toNNReal_coe, add_comm] at this
  · exact hGP.gi T hT
  · have hc := intervalIntegrable_csc hg.1 (hg.2.2.1 (s + T.toNNReal))
    rw [hsT] at hc
    have := intervalIntegrable_shift (f := fun u => (Real.sin (G u / 2))⁻¹) s hT
      (by simpa [hsT] using hc)
    refine (intervalIntegrable_congr fun v _ => ?_).1 this
    simp only [hgv]

end Proc

end IGBlueprint.Lib.ChartRad
