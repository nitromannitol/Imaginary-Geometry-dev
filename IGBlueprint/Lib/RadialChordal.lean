import IGBlueprint.Lib.RadWinC
import IGBlueprint.Lib.RadSew
import IGBlueprint.Lib.GapContraction
import InteractingSLE.Spec.Dimension.TraceBridge
import InteractingSLE.Spec.Supplement.SB2CfHull

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.RadialChordal

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.SW.IsWindow (chart)
open QuantumZipper (Hbar)

/-! # The chordal chart of a radial evolution of a circle word

The deterministic part of the radial-to-chordal coordinate change for a general `CircleWord`,
built on the one-pole Schramm–Wilson chart of `SchrammWilson` and `RadWin*`.

* `markFlow_of_solves`: along a solution of the radial word equation (`Radial.solves`), every mark
  `V_i` moves by the radial flow `V' = cot((V - W)/2)` as long as it keeps off the driver;
  `markFlow_shift` reads this after a time `s` (the evolution `r.rest s`).
* `markFlow_rest_of_solves`: the same on `[s, s + T]` for any time `s` (a stopping time read
  pathwise), with separation asked only after `s`.
* `exists_chart`: one mark taken as the pole gives a window with any initial scale `A₀` and
  chordal driver started at `0`; the target `0` sits at `C₀ + A₀ i` (`mob_zero`).
* `forcePt`: every other mark `V_j`, kept off the pole and off the driver, is the real point
  `x_j = A cot((θ - V_j)/2) + C` of the chart (`chart_cis`). In chordal time it solves the
  integrated chordal force-point equation `x_j(v) = x_j(0) + ∫₀ᵛ 2/(x_j - Ŵ)` with `Ŵ` the chordal
  driver (`forcePt_chordal`).
* Trace transfer: given a continuous chordal trace `η` of the window driver, the radial tips up to
  `t` are the inverse chart of `η` up to `u t` (`radialTip_image`); if `η` is injective then so is
  the radial tip (`injOn_radialTip`), and if `η` lies in the open half-plane after time `0` then
  the radial tip lies in the open disk after time `0` (`radialTip_mem_D`).
* `window_trace`: a generating trace (lifetime `⊤`) of a chordal driver that agrees with the
  window driver up to the chordal horizon is a continuous chordal trace of the window;
  `word_chart` packages the chart of a whole word after a time `s`. `radial_of_chordal` collects the transfer: a simple chordal trace in the open half-plane (the
  form of Leo's `Zhan.IsIntegratedSLEEvolution.ae_simple_trace`) gives an injective radial tip,
  in the open disk after time `0`, equal to the inverse chart of the chordal trace, with the
  radial chain generated on the window. -/

/-! ### Marks move by the radial flow -/

/-- A mark angle `V` moved by the radial flow of the driver `W` on `[0, T]`. -/
def MarkFlow (W : Angle) (T : ℝ) (V : ℝ → ℝ) : Prop :=
  ∀ s ∈ Icc 0 T, HasDerivWithinAt V (Real.cot ((V s - W s.toNNReal) / 2)) (Icc 0 T) s

theorem sin_add_int_mul_pi_ne {x : ℝ} (hx : Real.sin x ≠ 0) (n : ℤ) :
    Real.sin (x + n * π) ≠ 0 := by
  rw [Real.sin_add_int_mul_pi]
  exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) hx

theorem cot_add_int_mul_pi (x : ℝ) (n : ℤ) : Real.cot (x + n * π) = Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_add_int_mul_pi,
    Real.cos_add_int_mul_pi]
  rcases (Int.even_or_odd n) with h | h
  · rw [h.neg_one_zpow, one_mul, one_mul]
  · rw [h.neg_one_zpow, neg_one_mul, neg_one_mul, neg_div_neg_eq]

/-- The gap of a mark is its angle to the driver up to whole turns. -/
theorem gap_half (r : Radial) (a : CircleWord) (i : a.Idx) (t : ℝ≥0) :
    r.gap a i t / 2 = (r.V i.val t - r.W t) / 2 + (a.turns i : ℝ) * π := by
  simp only [Radial.gap, CircleWord.offset]
  ring

/-- **Marks of a solution move by the radial flow**, up to the lifetime and while they keep off
the driver. -/
theorem markFlow_of_solves {r : Radial} {q μ : ℝ} {a : CircleWord} {B : Angle}
    (h : r.solves q μ a B) (i : a.Idx) {T : ℝ≥0} (hT : (T : ℝ≥0∞) ≤ r.life)
    (hsep : ∀ s ∈ Icc (0 : ℝ) T, Real.sin ((r.V i.val s.toNNReal - r.W s.toNNReal) / 2) ≠ 0) :
    MarkFlow r.W T (fun s => r.V i.val s.toNNReal) := by
  have hWc : Continuous r.W := h.1.1
  have hVc : Continuous (r.V i.val) := h.1.2.1 i.val
  set f : ℝ → ℝ := fun x => Real.cot (r.gap a i x.toNNReal / 2) with hf
  have hfc : ContinuousOn f (Icc 0 (T : ℝ)) := by
    have hg : Continuous fun x : ℝ => r.gap a i x.toNNReal / 2 :=
      (((hVc.comp continuous_real_toNNReal).add continuous_const).sub
        (hWc.comp continuous_real_toNNReal)).div_const 2
    have e : f = fun x => Real.cos (r.gap a i x.toNNReal / 2) / Real.sin (r.gap a i x.toNNReal / 2) :=
      funext fun x => Real.cot_eq_cos_div_sin _
    rw [e]
    refine (Real.continuous_cos.comp hg).continuousOn.div (Real.continuous_sin.comp hg).continuousOn
      fun x hx => ?_
    show Real.sin (r.gap a i x.toNNReal / 2) ≠ 0
    rw [gap_half]
    exact sin_add_int_mul_pi_ne (hsep x hx) _
  have hV : ∀ x ∈ Icc (0 : ℝ) T, r.V i.val x.toNNReal = a.v i + ∫ y in (0 : ℝ)..x, f y := by
    intro x hx
    have hxT : ((x.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ r.life := by
      refine le_trans ?_ hT
      exact_mod_cast (Real.toNNReal_le_iff_le_coe.2 hx.2)
    rw [((h.2 x.toNNReal hxT).2.2.1 i).2, cotInt, Real.coe_toNNReal x hx.1]
  intro s hs
  have hd := (hasDerivWithinAt_integral_Icc hfc hs).const_add (a.v i)
  have hd' := hd.congr_of_mem (fun x hx => hV x hx) hs
  refine hd'.congr_deriv ?_
  show Real.cot (r.gap a i s.toNNReal / 2) = _
  rw [gap_half, cot_add_int_mul_pi]

/-- A mark flow read after a time `s`. -/
theorem markFlow_shift {W : Angle} {V : ℝ → ℝ} {s : ℝ≥0} {T : ℝ}
    (h : MarkFlow W (s + T) V) : MarkFlow (shiftW W s) T (fun t => V (s + t)) := by
  intro t ht
  have hst : (s : ℝ) + t ∈ Icc 0 ((s : ℝ) + T) :=
    ⟨by linarith [s.coe_nonneg, ht.1], by linarith [ht.2]⟩
  have hmaps : MapsTo (fun x : ℝ => (s : ℝ) + x) (Icc 0 T) (Icc 0 ((s : ℝ) + T)) :=
    fun x hx => ⟨by linarith [s.coe_nonneg, hx.1], by linarith [hx.2]⟩
  have hd := (h _ hst).comp t (((hasDerivAt_id t).const_add (s : ℝ)).hasDerivWithinAt) hmaps
  refine hd.congr_deriv ?_
  simp only [mul_one, shiftW]
  rw [RadSew.toNNReal_add ht.1]

/-! ### The chart of a word with a mark at the pole -/

/-- **The chart.** A mark kept off the driver, taken as the pole, gives a window with initial scale
`A₀` whose chordal driver starts at `0`. -/
theorem exists_chart {W : Angle} {T : ℝ} (hT : 0 ≤ T)
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 T)) {θ : ℝ → ℝ} (hθ : MarkFlow W T θ)
    (hsep : ∀ s ∈ Icc 0 T, Real.sin ((θ s - W s.toNNReal) / 2) ≠ 0) {A₀ : ℝ} (hA₀ : 0 < A₀) :
    ∃ A C u : ℝ → ℝ, IsWindow W T θ A C u ∧ A 0 = A₀ ∧
      C 0 = -(A₀ * Real.cot ((θ 0 - W 0) / 2)) ∧ chordDriver A C θ W u T 0 = 0 := by
  obtain ⟨A, C, u, hw, hA, hC⟩ := exists_window hT hW hθ hsep hA₀ (-(A₀ * Real.cot ((θ 0 - W 0) / 2)))
  refine ⟨A, C, u, hw, hA, hC, ?_⟩
  rw [hw.chordDriver_zero, wch, zc, hA, hC]
  simp

/-- The chart sends the center of the disk to `C + A i`. -/
theorem mob_zero (A C : ℝ) {p : ℂ} (hp : p ≠ 0) : mob A C p 0 = C + A * I := by
  unfold mob
  rw [add_zero, sub_zero, mul_div_assoc, div_self hp, mul_one]
  ring

/-! ### Chordal force points -/

/-- The chart position of a mark `V` seen from the pole `θ`. -/
def forcePt (A C θ V : ℝ → ℝ) (t : ℝ) : ℝ := A t * Real.cot ((θ t - V t) / 2) + C t

/-- The force point in chordal time. -/
def chordForce (A C θ V u : ℝ → ℝ) (T : ℝ) (v : ℝ) : ℝ := forcePt A C θ V (invClock u T v)

theorem chart_cis {A C θ V : ℝ → ℝ} {t : ℝ} (hs : Real.sin ((θ t - V t) / 2) ≠ 0) :
    chart A C θ (fun r => cis (V r)) t = forcePt A C θ V t := by
  simp only [chart, forcePt, mob_eq, cay_cis hs]
  push_cast
  ring

/-- At time `0` the force point sits at `A₀ (cot((θ₀ - V₀)/2) - cot((θ₀ - W₀)/2))` relative to the
driver. -/
theorem forcePt_zero {A C θ V : ℝ → ℝ} {W : Angle} {A₀ : ℝ} (hA : A 0 = A₀)
    (hC : C 0 = -(A₀ * Real.cot ((θ 0 - W 0) / 2))) :
    forcePt A C θ V 0 = A₀ * (Real.cot ((θ 0 - V 0) / 2) - Real.cot ((θ 0 - W 0) / 2)) := by
  rw [forcePt, hA, hC]
  ring

theorem cot_neg_half (x y : ℝ) : Real.cot ((x - y) / 2) = -Real.cot ((y - x) / 2) := by
  rw [show (x - y) / 2 = -((y - x) / 2) by ring, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.cos_neg, Real.sin_neg, div_neg]

theorem sin_neg_half_ne {x y : ℝ} (h : Real.sin ((x - y) / 2) ≠ 0) : Real.sin ((y - x) / 2) ≠ 0 := by
  rw [show (y - x) / 2 = -((x - y) / 2) by ring, Real.sin_neg]
  exact neg_ne_zero.2 h

section Force

variable {W : Angle} {T : ℝ} {θ A C u : ℝ → ℝ} {V : ℝ → ℝ}

theorem cis_markFlow (hV : MarkFlow W T V)
    (hVW : ∀ s ∈ Icc 0 T, Real.sin ((V s - W s.toNNReal) / 2) ≠ 0) :
    ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun r => cis (V r)) (radField W s (cis (V s))) (Icc 0 T) s := by
  intro s hs
  have hd := hV s hs
  rw [cot_neg_half] at hd
  exact cis_flow_hasDerivWithinAt hd (hVW s hs)

theorem cis_pole_ne (hpV : ∀ s ∈ Icc 0 T, Real.sin ((θ s - V s) / 2) ≠ 0) :
    ∀ s ∈ Icc 0 T, cis (θ s) - cis (V s) ≠ 0 := fun s hs =>
  cis_sub_ne (hpV s hs)

theorem cis_driver_ne (hVW : ∀ s ∈ Icc 0 T, Real.sin ((V s - W s.toNNReal) / 2) ≠ 0) :
    ∀ s ∈ Icc 0 T, cis (W s.toNNReal) - cis (V s) ≠ 0 := fun s hs =>
  cis_sub_ne (sin_neg_half_ne (hVW s hs))

variable (hw : IsWindow W T θ A C u) (hV : MarkFlow W T V)
  (hpV : ∀ s ∈ Icc 0 T, Real.sin ((θ s - V s) / 2) ≠ 0)
  (hVW : ∀ s ∈ Icc 0 T, Real.sin ((V s - W s.toNNReal) / 2) ≠ 0)
include hw hV hpV hVW

/-- **The force-point equation in radial time.** -/
theorem forcePt_integral {s : ℝ} (hs : s ∈ Icc 0 T) :
    forcePt A C θ V s - forcePt A C θ V 0 =
      ∫ r in (0 : ℝ)..s, udot A θ W r * 2 / (forcePt A C θ V r - wch A C θ W r) := by
  have h := hw.chart_integral (cis_markFlow hV hVW) (cis_pole_ne hpV)
    (cis_driver_ne hVW) hs
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hw.nonneg⟩
  rw [chart_cis (hpV s hs), chart_cis (hpV 0 h0)] at h
  have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs.2
  have e : ∫ r in (0 : ℝ)..s, (udot A θ W r : ℂ) * 2 /
      (chart A C θ (fun r => cis (V r)) r - wch A C θ W r) =
      ∫ r in (0 : ℝ)..s, ((udot A θ W r * 2 / (forcePt A C θ V r - wch A C θ W r) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hs.1] at hr
    rw [chart_cis (hpV r (hsub hr))]
    push_cast
    ring
  rw [e, intervalIntegral.integral_ofReal] at h
  exact_mod_cast h

/-- **The force-point equation in chordal time.** Along the chordal clock the force point
`x = chordForce` solves `x v = x 0 + ∫₀ᵛ 2/(x - Ŵ)` with `Ŵ = chordDriver`, up to the chordal
horizon `u T`. -/
theorem forcePt_chordal {v : ℝ} (hv : v ∈ Icc 0 (u T)) :
    chordForce A C θ V u T v - chordForce A C θ V u T 0 =
      ∫ r in (0 : ℝ)..v, 2 / (chordForce A C θ V u T r - chordDriver A C θ W u T r) := by
  have hT := hw.nonneg
  have hc := hw.continuousOn_u
  have hm := hw.strictMonoOn_u
  have h0 := hw.u_zero
  have h := hw.chart_chordal_integral (cis_markFlow hV hVW) (cis_pole_ne hpV)
    (cis_driver_ne hVW) hv
  have hmaps : ∀ r ∈ Icc 0 (u T), invClock u T r ∈ Icc 0 T := fun r hr =>
    (invClock_spec hT hc h0 hr).1
  have hz : invClock u T 0 = 0 := by
    have := invClock_clock hT hc hm h0 (left_mem_Icc.2 hT)
    rwa [h0] at this
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  rw [chart_cis (hpV _ (hmaps v hv)), chart_cis (hpV 0 h0T)] at h
  have hsub : Icc 0 v ⊆ Icc 0 (u T) := Icc_subset_Icc le_rfl hv.2
  have e : ∫ r in (0 : ℝ)..v, 2 / (chart A C θ (fun r => cis (V r)) (invClock u T r) -
      wch A C θ W (invClock u T r)) =
      ∫ r in (0 : ℝ)..v, ((2 / (chordForce A C θ V u T r - chordDriver A C θ W u T r) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hv.1] at hr
    have hr' := hmaps r (hsub hr)
    rw [chart_cis (hpV _ hr'), chordForce, chordDriver, min_eq_right hr'.2, max_eq_right hr'.1]
    push_cast
    ring
  rw [e, intervalIntegral.integral_ofReal] at h
  rw [chordForce, chordForce, hz]
  exact_mod_cast h

end Force

/-! ### The radial trace is the inverse chart of the chordal trace -/

theorem q_add_I_ne' {A C : ℝ} (hA : 0 < A) {w : ℂ} (hw : 0 ≤ w.im) : (w - C) / A + I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  rw [Complex.add_im, im_q, Complex.I_im, Complex.zero_im] at this
  have : 0 ≤ w.im / A := div_nonneg hw hA.le
  linarith

/-- The inverse chart is injective on the closed half-plane. -/
theorem injOn_mobInv {A C : ℝ} (hA : 0 < A) {p : ℂ} (hp : p ≠ 0) :
    InjOn (mobInv A C p) Hbar := by
  intro w₁ h₁ w₂ h₂ h
  have e₁ := mob_mobInv (C := C) hA.ne' hp (q_add_I_ne' hA h₁)
  have e₂ := mob_mobInv (C := C) hA.ne' hp (q_add_I_ne' hA h₂)
  rw [← e₁, ← e₂, h]

theorem u_image {W : Angle} {T : ℝ} {θ A C u : ℝ → ℝ} (hw : IsWindow W T θ A C u) {t : ℝ}
    (ht : t ∈ Icc 0 T) : u '' Icc 0 t = Icc 0 (u t) := by
  have hwt := hw.restrict ht
  refine Subset.antisymm ?_ (surjOn_clock ht.1 hwt.continuousOn_u hw.u_zero)
  rintro _ ⟨s, hs, rfl⟩
  exact clock_mem ht.1 hwt.strictMonoOn_u hw.u_zero hs

namespace IsWindow

variable {W : Angle} {T : ℝ} {θ A C u : ℝ → ℝ} (hw : IsWindow W T θ A C u)
  (hc0 : chordDriver A C θ W u T 0 = 0) {η : ℝ → ℂ}
  (hη : InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ W u T) (u T) η)
  (hηc : ContinuousOn η (Icc 0 (u T)))
include hw hc0 hη hηc

/-- **The radial trace up to `t` is the inverse chart of the chordal trace up to `u t`.** -/
theorem radialTip_image {t : ℝ≥0} (ht : (t : ℝ) ≤ T) :
    radialTip W '' {s : ℝ≥0 | s ≤ t} =
      mobInv (A 0) (C 0) (cis (θ 0)) '' (η '' Icc 0 (u t)) := by
  have htm : (t : ℝ) ∈ Icc 0 T := ⟨t.coe_nonneg, ht⟩
  rw [← u_image hw htm, image_image, image_image]
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s, ⟨s.coe_nonneg, hs⟩, ?_⟩
    rw [hw.radialTip_eq hc0 hη hηc (le_trans (NNReal.coe_le_coe.2 hs) ht)]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s.toNNReal, Real.toNNReal_le_iff_le_coe.2 hs.2, ?_⟩
    have hsT : ((s.toNNReal : ℝ≥0) : ℝ) ≤ T := by
      rw [Real.coe_toNNReal s hs.1]; exact hs.2.trans ht
    rw [hw.radialTip_eq hc0 hη hηc hsT, Real.coe_toNNReal s hs.1]

/-- **Simplicity transfers.** An injective chordal trace gives an injective radial tip. -/
theorem injOn_radialTip (hinj : InjOn η (Icc 0 (u T))) :
    InjOn (radialTip W) {t : ℝ≥0 | (t : ℝ) ≤ T} := by
  intro s hs t ht h
  have hsm : (s : ℝ) ∈ Icc 0 T := ⟨s.coe_nonneg, hs⟩
  have htm : (t : ℝ) ∈ Icc 0 T := ⟨t.coe_nonneg, ht⟩
  rw [hw.radialTip_eq hc0 hη hηc hs, hw.radialTip_eq hc0 hη hηc ht] at h
  have hA := hw.A0_pos hc0
  have hp : cis (θ 0) ≠ 0 := cis_ne_zero _
  have hus := hw.u_mem hsm
  have hut := hw.u_mem htm
  have h1 := injOn_mobInv hA hp (hw.trace_mem_Hbar hc0 hη hηc hus) (hw.trace_mem_Hbar hc0 hη hηc hut) h
  have h2 := hinj hus hut h1
  exact NNReal.coe_injective (hw.strictMonoOn_u.injOn hsm htm h2)

/-- A chordal trace in the open half-plane after time `0` gives a radial tip in the open disk after
time `0`. -/
theorem radialTip_mem_D (hH : ∀ v ∈ Ioc 0 (u T), η v ∈ QuantumZipper.H) {t : ℝ≥0} (ht0 : 0 < t)
    (ht : (t : ℝ) ≤ T) : radialTip W t ∈ D := by
  have htm : (t : ℝ) ∈ Icc 0 T := ⟨t.coe_nonneg, ht⟩
  rw [hw.radialTip_eq hc0 hη hηc ht]
  have hpos : 0 < u t := by
    have := hw.strictMonoOn_u ⟨le_rfl, hw.nonneg⟩ htm (NNReal.coe_pos.2 ht0)
    rwa [hw.u_zero] at this
  have hH' := hH (u t) ⟨hpos, (hw.u_mem htm).2⟩
  have := norm_mobInv_lt (C := C 0) (hw.A0_pos hc0) (norm_cis (θ 0)) hH'
  simpa [D, Metric.mem_ball, dist_zero_right] using this

end IsWindow

/-! ### From a generating trace of the chordal driver -/

/-- **The window trace from a generating trace.** A generating trace with infinite lifetime of a
driver agreeing with the window driver up to the chordal horizon is a continuous Loewner trace of
the window driver. -/
theorem window_trace {W : Angle} {T : ℝ} {θ A C u : ℝ → ℝ} (hw : IsWindow W T θ A C u)
    {Wc : ℝ≥0 → ℝ} (hWc : ∀ v : ℝ≥0, (v : ℝ) ≤ u T → Wc v = chordDriver A C θ W u T v)
    {η : ℝ≥0 → ℂ} (hη : InteractingSLE.IsGeneratingTrace Wc ⊤ η) :
    InteractingSLE.IsLoewnerTraceLT (chordDriver A C θ W u T) (u T) (fun s => η s.toNNReal) ∧
      ContinuousOn (fun s : ℝ => η s.toNNReal) (Icc 0 (u T)) := by
  have hT := hw.nonneg
  have huT : 0 ≤ u T := (clock_mem hT hw.strictMonoOn_u hw.u_zero (right_mem_Icc.2 hT)).1
  have h1 : u T < u T + 1 := by linarith
  have hL := hη.isLoewnerTraceLT (t₂ := u T + 1) ENNReal.ofReal_lt_top
  refine ⟨⟨hL.1, hL.2.1.mono fun s hs => ⟨hs.1, hs.2.trans h1⟩, fun t ht htT => ?_⟩,
    hL.2.1.mono fun s hs => ⟨hs.1, hs.2.trans_lt h1⟩⟩
  rw [← hL.2.2 t ht (htT.trans h1)]
  refine InteractingSLE.Theorem14.SB.Cf.fwdHull_congr ht htT fun r hr => ?_
  have hr2 : r ∈ Icc (0 : ℝ) (u T + 1) := ⟨hr.1, hr.2.trans h1.le⟩
  rw [InteractingSLE.frozenDrive_eq hr2]
  have hrc : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr.1
  rw [hWc r.toNNReal (by rw [hrc]; exact hr.2), hrc]

/-- **Radial simplicity from chordal simplicity.** On a window whose chordal driver starts at `0`,
a simple generating trace in the open half-plane of a driver agreeing with the window driver gives:
the radial tip is injective on the window, lies in the open disk after time `0`, is the inverse
chart of the chordal trace, and the radial chain is generated on the window. -/
theorem radial_of_chordal {W : Angle} {T : ℝ} {θ A C u : ℝ → ℝ} (hw : IsWindow W T θ A C u)
    (hc0 : chordDriver A C θ W u T 0 = 0)
    {Wc : ℝ≥0 → ℝ} (hWc : ∀ v : ℝ≥0, (v : ℝ) ≤ u T → Wc v = chordDriver A C θ W u T v)
    {η : ℝ≥0 → ℂ} (hη : InteractingSLE.IsGeneratingTrace Wc ⊤ η) (hinj : Function.Injective η)
    (hH : ∀ t, 0 < t → η t ∈ QuantumZipper.H) :
    InjOn (radialTip W) {t : ℝ≥0 | (t : ℝ) ≤ T} ∧
      (∀ t : ℝ≥0, 0 < t → (t : ℝ) ≤ T → radialTip W t ∈ D) ∧
      (∀ t : ℝ≥0, (t : ℝ) ≤ T →
        radialTip W t = mobInv (A 0) (C 0) (cis (θ 0)) (η (u t).toNNReal)) ∧
      (0 < T → ∀ t : ℝ≥0, (t : ℝ) ≤ T → diskGenerated W t) := by
  obtain ⟨hL, hLc⟩ := window_trace hw hWc hη
  refine ⟨IsWindow.injOn_radialTip hw hc0 hL hLc ?_,
    fun t ht0 ht => IsWindow.radialTip_mem_D hw hc0 hL hLc ?_ ht0 ht,
    fun t ht => hw.radialTip_eq hc0 hL hLc ht,
    fun hT t ht => hw.diskGenerated_of_window hc0 hL hLc hT ht⟩
  · intro s hs s' hs' h
    exact (Real.toNNReal_eq_toNNReal_iff hs.1 hs'.1).1 (hinj h)
  · intro v hv
    exact hH _ (Real.toNNReal_pos.2 hv.1)

/-! ### After a time `s` -/

/-- **Marks of a solution move by the radial flow after a time `s`**, up to the lifetime and while
they keep off the driver after `s`. -/
theorem markFlow_rest_of_solves {r : Radial} {q μ : ℝ} {a : CircleWord} {B : Angle}
    (h : r.solves q μ a B) (i : a.Idx) {s T : ℝ≥0} (hT : ((s + T : ℝ≥0) : ℝ≥0∞) ≤ r.life)
    (hsep : ∀ x ∈ Icc (0 : ℝ) T,
      Real.sin ((r.V i.val (s + x.toNNReal) - r.W (s + x.toNNReal)) / 2) ≠ 0) :
    MarkFlow (shiftW r.W s) T (fun x => r.V i.val (s + x.toNNReal)) := by
  have hWc : Continuous r.W := h.1.1
  have hVc : Continuous (r.V i.val) := h.1.2.1 i.val
  have hGc : Continuous (r.gap a i) := (hVc.add continuous_const).sub hWc
  set f : ℝ → ℝ := fun y => Real.cot (r.gap a i y.toNNReal / 2) with hf
  have hfi : IntervalIntegrable f MeasureTheory.volume 0 ((s + T : ℝ≥0) : ℝ) :=
    GapContraction.intervalIntegrable_cot hGc ((h.2 _ hT).2.2.1 i).1
  have hsT : ((s + T : ℝ≥0) : ℝ) = s + T := NNReal.coe_add s T
  rw [hsT] at hfi
  set g : ℝ → ℝ := fun y => f (y + s) with hg
  have hgx : ∀ y ∈ Icc (0 : ℝ) T, (y + s).toNNReal = s + y.toNNReal := fun y hy => by
    rw [add_comm, RadSew.toNNReal_add hy.1]
  have hgc : ContinuousOn g (Icc 0 (T : ℝ)) := by
    have hc : Continuous fun y : ℝ => r.gap a i ((y : ℝ) + (s : ℝ)).toNNReal / 2 :=
      (hGc.comp (continuous_real_toNNReal.comp (continuous_id.add continuous_const))).div_const 2
    have e : g = fun y : ℝ => Real.cos (r.gap a i ((y : ℝ) + (s : ℝ)).toNNReal / 2) /
        Real.sin (r.gap a i ((y : ℝ) + (s : ℝ)).toNNReal / 2) := funext fun y => Real.cot_eq_cos_div_sin _
    rw [e]
    refine (Real.continuous_cos.comp hc).continuousOn.div (Real.continuous_sin.comp hc).continuousOn
      fun y hy => ?_
    show Real.sin (r.gap a i ((y : ℝ) + (s : ℝ)).toNNReal / 2) ≠ 0
    rw [hgx y hy, gap_half]
    exact sin_add_int_mul_pi_ne (hsep y hy) _
  have hV : ∀ y ∈ Icc (0 : ℝ) T, r.V i.val (s + y.toNNReal) =
      a.v i + ((∫ z in (0 : ℝ)..s, f z) + ∫ z in (0 : ℝ)..y, g z) := by
    intro y hy
    have hyT : ((s + y.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ r.life := by
      refine le_trans ?_ hT
      exact_mod_cast add_le_add (le_refl s) (Real.toNNReal_le_iff_le_coe.2 hy.2)
    have hsy : ((s + y.toNNReal : ℝ≥0) : ℝ) = s + y := by
      rw [NNReal.coe_add, Real.coe_toNNReal y hy.1]
    rw [((h.2 _ hyT).2.2.1 i).2, cotInt, hsy]
    have h1 : IntervalIntegrable f MeasureTheory.volume 0 s :=
      hfi.mono_set (by
        rw [uIcc_of_le s.coe_nonneg, uIcc_of_le (by linarith [s.coe_nonneg, T.coe_nonneg])]
        exact Icc_subset_Icc le_rfl (by linarith [T.coe_nonneg]))
    have h2 : IntervalIntegrable f MeasureTheory.volume s (s + y) :=
      hfi.mono_set (by
        rw [uIcc_of_le (by linarith [hy.1]), uIcc_of_le (by linarith [s.coe_nonneg, T.coe_nonneg])]
        exact Icc_subset_Icc s.coe_nonneg (by linarith [hy.2]))
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    congr 2
    rw [hg, intervalIntegral.integral_comp_add_right f (s : ℝ), zero_add, add_comm]
  intro x hx
  have hd := (hasDerivWithinAt_integral_Icc hgc hx).const_add (a.v i + ∫ z in (0 : ℝ)..s, f z)
  have hd' : HasDerivWithinAt (fun y : ℝ => r.V i.val (s + y.toNNReal)) (g x) (Icc 0 (T : ℝ)) x :=
    hd.congr_of_mem (fun y hy => by rw [hV y hy, add_assoc]) hx
  refine hd'.congr_deriv ?_
  show Real.cot (r.gap a i ((x : ℝ) + (s : ℝ)).toNNReal / 2) = _
  rw [hgx x hx, gap_half, cot_add_int_mul_pi]
  rfl

/-- **The chart of a word after a time `s`.** With mark `k` as the pole and every mark kept off
the driver on `[s, s + T]`, the evolution after `s` has a window with initial scale `A₀` and
chordal driver started at `0`, and every mark kept off the pole is a chordal force point. -/
theorem word_chart {r : Radial} {q μ : ℝ} {a : CircleWord} {B : Angle}
    (h : r.solves q μ a B) {s T : ℝ≥0} (hT : ((s + T : ℝ≥0) : ℝ≥0∞) ≤ r.life) (k : a.Idx)
    (hsep : ∀ j : a.Idx, ∀ x ∈ Icc (0 : ℝ) T,
      Real.sin ((r.V j.val (s + x.toNNReal) - r.W (s + x.toNNReal)) / 2) ≠ 0)
    {A₀ : ℝ} (hA₀ : 0 < A₀) :
    ∃ A C u : ℝ → ℝ,
      IsWindow (shiftW r.W s) T (fun x => r.V k.val (s + x.toNNReal)) A C u ∧ A 0 = A₀ ∧
      chordDriver A C (fun x => r.V k.val (s + x.toNNReal)) (shiftW r.W s) u T 0 = 0 ∧
      ∀ j : a.Idx, (∀ x ∈ Icc (0 : ℝ) T,
          Real.sin ((r.V k.val (s + x.toNNReal) - r.V j.val (s + x.toNNReal)) / 2) ≠ 0) →
        ∀ v ∈ Icc 0 (u T),
          chordForce A C (fun x => r.V k.val (s + x.toNNReal))
              (fun x => r.V j.val (s + x.toNNReal)) u T v -
            chordForce A C (fun x => r.V k.val (s + x.toNNReal))
              (fun x => r.V j.val (s + x.toNNReal)) u T 0 =
          ∫ w in (0 : ℝ)..v, 2 / (chordForce A C (fun x => r.V k.val (s + x.toNNReal))
              (fun x => r.V j.val (s + x.toNNReal)) u T w -
            chordDriver A C (fun x => r.V k.val (s + x.toNNReal)) (shiftW r.W s) u T w) := by
  have hWc : ContinuousOn (fun x : ℝ => shiftW r.W s x.toNNReal) (Icc 0 (T : ℝ)) :=
    (h.1.1.comp (continuous_const.add continuous_real_toNNReal)).continuousOn
  have hflow : ∀ j : a.Idx, MarkFlow (shiftW r.W s) T (fun x => r.V j.val (s + x.toNNReal)) :=
    fun j => markFlow_rest_of_solves h j hT (hsep j)
  obtain ⟨A, C, u, hw, hA, -, hc0⟩ := exists_chart T.coe_nonneg hWc (hflow k) (hsep k) hA₀
  exact ⟨A, C, u, hw, hA, hc0, fun j hpj v hv => forcePt_chordal hw (hflow j) hpj (hsep j) hv⟩

end IGBlueprint.Lib.RadialChordal
