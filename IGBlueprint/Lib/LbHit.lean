import IGBlueprint.Lib.LbGen
import IGBlueprint.Lib.NmHit
import IGBlueprint.Lib.GapContraction
import IGBlueprint.Lib.GapPath
import InteractingSLE.Spec.ZhanGT4.A1AsmG0

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Exponential tails for the gap to stay on one side of a level

Abstract setting (`LbHyp`): a filtered Brownian motion `B`, a continuous adapted process `X` in
`[0, 2π]` and a time-`0` event `G` on which `X` has no collision time and solves
`X_t = x + e B_t + ∫₀ᵗ (κ cot(X/2) - m)`. For a side `s = ±1` and a level `b₂ ∈ (0, 2π)` with
`s (x - b₂) ≤ 0`, the observable `e^{θt}(A - e^{λ s X})` (`LbGen.lyΦ`) stopped when `X` reaches
`b₂`, `|B|` reaches `n` or `∫|cot(X/2)|` reaches `n` is a supermartingale, so
`P(G, s (X - b₂) < 0 on [0, T]) ≤ A e^{-θ T}` (`measure_stay_le`), with constants depending only
on `κ, m, e, s, b₂`. -/

namespace IGBlueprint.Lib.LbHit

open InteractingSLE IGBlueprint.Lib.LbGen

/-- A continuous primitive from local integrability. -/
theorem continuous_prim {f : ℝ → ℝ} (h : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable f volume 0 T) :
    Continuous fun t : ℝ≥0 => ∫ u in (0 : ℝ)..t, f u := by
  rw [continuous_iff_continuousAt]
  intro t0
  have hT : (0 : ℝ) ≤ t0 + 1 := by positivity
  have hI : IntegrableOn f (uIcc 0 ((t0 : ℝ) + 1)) volume := by
    rw [uIcc_of_le hT]; exact (integrableOn_Icc_iff_integrableOn_Ioc enorm_ne_top).2 (h _ hT).1
  have hc := intervalIntegral.continuousOn_primitive_interval hI
  rw [uIcc_of_le hT] at hc
  have hw := hc (t0 : ℝ) ⟨t0.coe_nonneg, by linarith⟩
  have hmap : Tendsto (fun t : ℝ≥0 => (t : ℝ)) (𝓝 t0) (𝓝[Icc 0 (t0 + 1)] (t0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨NNReal.continuous_coe.continuousAt, ?_⟩
    have : ∀ᶠ t : ℝ≥0 in 𝓝 t0, (t : ℝ) < t0 + 1 :=
      (NNReal.continuous_coe.continuousAt).eventually (Iio_mem_nhds (by linarith))
    filter_upwards [this] with t ht
    exact ⟨t.coe_nonneg, ht.le⟩
  exact hw.tendsto.comp hmap

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The hypotheses on the gap. -/
structure LbHyp (𝓗 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (κ m e x : ℝ)
    (X B : ℝ≥0 → Ω → ℝ) (G : Set Ω) : Prop where
  hB : IsFilteredBrownianReal 𝓗 B P
  hBc : ∀ ω, Continuous (B · ω)
  hB0 : ∀ ω, B 0 ω = 0
  hG : MeasurableSet[𝓗 0] G
  hXm : ∀ t, Measurable[𝓗 t] (X t)
  hXc : ∀ ω, Continuous (X · ω)
  hXI : ∀ ω t, X t ω ∈ Icc 0 (2 * π)
  hnc : ∀ ω ∈ G, ∀ t, noCollisionTime (X · ω) t
  heq : ∀ ω ∈ G, ∀ t : ℝ≥0,
    X t ω = x + e * B t ω + ∫ u in (0 : ℝ)..t, (κ * Real.cot (X u.toNNReal ω / 2) - m)
  hκ : 0 ≤ κ
  hx : x ∈ Icc 0 (2 * π)

variable {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {κ m e x : ℝ} {X B : ℝ≥0 → Ω → ℝ}
  {G : Set Ω}

section Defs

open Classical

/-- The running integral of `|cot(X/2)|`. -/
def Ic (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ u in (0 : ℝ)..t, |Real.cot (X u.toNNReal ω / 2)|

/-- The localizing level. -/
def phiL (X B : ℝ≥0 → Ω → ℝ) (G : Set Ω) (s b2 n : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ G then max (s * (X t ω - b2)) (max (|B t ω| - n) (Ic X t ω - n)) else -1

/-- The localizing time. -/
def sigL (X B : ℝ≥0 → Ω → ℝ) (G : Set Ω) (s b2 n : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  if ω ∈ G then hittingBtwn (phiL X B G s b2 n) (Ici 0) 0 T ω else 0

/-- The finite-variation state, frozen off `G`. -/
def ΛL (e x : ℝ) (X B : ℝ≥0 → Ω → ℝ) (G : Set Ω) (t : ℝ≥0) (ω : Ω) : ℝ × ℝ :=
  if ω ∈ G then (X t ω - e * B t ω, (t : ℝ)) else (x, 0)

/-- Its density. -/
def lamL (κ m : ℝ) (X : ℝ≥0 → Ω → ℝ) (G : Set Ω) (u : ℝ) (ω : Ω) : ℝ × ℝ :=
  if ω ∈ G then (κ * Real.cot (X u.toNNReal ω / 2) - m, 1) else 0

end Defs

/-- The compact set of the localization. -/
def Kc (e n T : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | |p.1.1| ≤ 2 * π + |e| * n ∧ |p.1.2| ≤ T ∧ |p.2| ≤ n}

theorem isCompact_Kc (e n T : ℝ) (hn : 0 ≤ n) (hT : 0 ≤ T) : IsCompact (Kc e n T) := by
  have hcl : IsClosed (Kc e n T) := by
    have c1 : IsClosed {p : (ℝ × ℝ) × ℝ | |p.1.1| ≤ 2 * π + |e| * n} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have c2 : IsClosed {p : (ℝ × ℝ) × ℝ | |p.1.2| ≤ T} := isClosed_le (by fun_prop) (by fun_prop)
    have c3 : IsClosed {p : (ℝ × ℝ) × ℝ | |p.2| ≤ n} := isClosed_le (by fun_prop) (by fun_prop)
    exact c1.inter (c2.inter c3)
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  refine (Metric.isBounded_closedBall (x := (0 : (ℝ × ℝ) × ℝ))
    (r := 2 * π + |e| * n + T + n)).subset fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := hp
  have hpi := Real.pi_pos
  have hen : 0 ≤ |e| * n := mul_nonneg (abs_nonneg e) hn
  rw [Metric.mem_closedBall, dist_zero_right]
  refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨?_, ?_⟩, ?_⟩ <;> rw [Real.norm_eq_abs] <;>
    linarith

namespace LbHyp

variable (h : LbHyp 𝓗 P κ m e x X B G)
include h

theorem intervalIntegrable_cot {ω : Ω} (hω : ω ∈ G) (T : ℝ) (hT : 0 ≤ T) :
    IntervalIntegrable (fun u : ℝ => Real.cot (X u.toNNReal ω / 2)) volume 0 T := by
  have := GapContraction.intervalIntegrable_cot (h.hXc ω) (h.hnc ω hω T.toNNReal)
  rwa [Real.coe_toNNReal T hT] at this

theorem continuous_Ic {ω : Ω} (hω : ω ∈ G) : Continuous (Ic X · ω) :=
  continuous_prim fun T hT => (h.intervalIntegrable_cot hω T hT).abs

theorem measurable_Ic (t : ℝ≥0) : Measurable[𝓗 t] (Ic X t) := by
  have hp : IsStronglyProgressive 𝓗 X :=
    StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (h.hXm t).stronglyMeasurable)
      h.hXc
  have hF : Measurable fun y : ℝ => |Real.cot (y / 2)| :=
    continuous_abs.measurable.comp (GapContraction.measurable_cot'.comp (measurable_id.div_const 2))
  have hq : IsStronglyProgressive 𝓗 fun t ω => |Real.cot (X t ω / 2)| := fun i =>
    (hF.comp (hp i).measurable).stronglyMeasurable
  exact InteractingSLE.ZhanGT4.A1Asm.measurable_integral_of_progressive hq t

theorem continuous_phiL (s b2 n : ℝ) (ω : Ω) : Continuous (phiL X B G s b2 n · ω) := by
  by_cases hω : ω ∈ G
  · simp only [phiL, if_pos hω]
    exact (continuous_const.mul ((h.hXc ω).sub continuous_const)).max
      (((h.hBc ω).abs.sub continuous_const).max ((h.continuous_Ic hω).sub continuous_const))
  · simp only [phiL, if_neg hω]
    exact continuous_const

theorem measurable_phiL (s b2 n : ℝ) (t : ℝ≥0) : Measurable[𝓗 t] (phiL X B G s b2 n t) := by
  have hGt : MeasurableSet[𝓗 t] G := 𝓗.mono zero_le _ h.hG
  refine Measurable.ite hGt ?_ measurable_const
  exact (measurable_const.mul ((h.hXm t).sub measurable_const)).max
    (((continuous_abs.measurable.comp (h.hB.2.1 t)).sub measurable_const).max
      ((h.measurable_Ic t).sub measurable_const))

theorem isStoppingTime_sigL (s b2 n : ℝ) (T : ℝ≥0) :
    IsStoppingTime 𝓗 fun ω => (sigL X B G s b2 n T ω : WithTop ℝ≥0) := by
  have hH := QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed (𝓕 := 𝓗)
    (U := phiL X B G s b2 n) (h.measurable_phiL s b2 n) (h.continuous_phiL s b2 n)
    (isClosed_Ici (a := (0 : ℝ))) T
  intro t
  have hGt : MeasurableSet[𝓗 t] G := 𝓗.mono zero_le _ h.hG
  have e1 : {ω | (sigL X B G s b2 n T ω : WithTop ℝ≥0) ≤ t} =
      (G ∩ {ω | ((hittingBtwn (phiL X B G s b2 n) (Ici 0) 0 T ω : ℝ≥0) : WithTop ℝ≥0) ≤ t}) ∪
        Gᶜ := by
    ext ω
    by_cases hω : ω ∈ G
    · simp only [sigL, hω, if_true, mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff,
        not_true, or_false, true_and]
    · simp only [sigL, hω, if_false, mem_setOf_eq, mem_union, mem_compl_iff, not_false_eq_true,
        or_true, mem_inter_iff, false_and, iff_true]
      exact WithTop.coe_le_coe.2 zero_le
  rw [e1]
  exact (hGt.inter (hH t)).union hGt.compl

theorem sigL_le (s b2 n : ℝ) (T : ℝ≥0) (ω : Ω) : sigL X B G s b2 n T ω ≤ T := by
  unfold sigL
  split_ifs
  · exact hittingBtwn_le _
  · exact zero_le

theorem phiL_zero {s b2 n : ℝ} (hxs : s * (x - b2) ≤ 0) (hn : 0 ≤ n) (ω : Ω) :
    phiL X B G s b2 n 0 ω ≤ 0 := by
  by_cases hω : ω ∈ G
  · have hX0 := h.heq ω hω 0
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero, h.hB0, mul_zero] at hX0
    simp only [phiL, if_pos hω, Ic, NNReal.coe_zero, intervalIntegral.integral_same, hX0, h.hB0,
      abs_zero, zero_sub, max_le_iff]
    exact ⟨hxs, by linarith, by linarith⟩
  · simp only [phiL, if_neg hω]; norm_num

/-- Before the localizing time, the level is nonpositive. -/
theorem phiL_le {s b2 n : ℝ} (hxs : s * (x - b2) ≤ 0) (hn : 0 ≤ n) {T : ℝ≥0} {ω : Ω}
    (hω : ω ∈ G) {t : ℝ≥0} (ht : t ≤ sigL X B G s b2 n T ω) :
    s * (X t ω - b2) ≤ 0 ∧ |B t ω| ≤ n ∧ Ic X t ω ≤ n := by
  simp only [sigL, if_pos hω] at ht
  have h1 := ChartIto.le_zero_of_le_hitting (h.continuous_phiL s b2 n ω)
    (h.phiL_zero hxs hn ω) ht
  simp only [phiL, if_pos hω, max_le_iff] at h1
  exact ⟨h1.1, by linarith [h1.2.1], by linarith [h1.2.2]⟩

theorem sigL_zero_of_not {s b2 n : ℝ} {T : ℝ≥0} {ω : Ω} (hω : ω ∉ G) :
    sigL X B G s b2 n T ω = 0 := by
  simp only [sigL, if_neg hω]

/-- The state equation. -/
theorem ΛL_eq {ω : Ω} (hω : ω ∈ G) (t : ℝ≥0) :
    ΛL e x X B G t ω = ΛL e x X B G 0 ω + ∫ u in (0 : ℝ)..t, lamL κ m X G u ω := by
  have i1 : IntervalIntegrable (fun u : ℝ => κ * Real.cot (X u.toNNReal ω / 2) - m) volume 0 t :=
    ((h.intervalIntegrable_cot hω t t.coe_nonneg).const_mul κ).sub intervalIntegrable_const
  have i2 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 t := intervalIntegrable_const
  have hpair : ∫ u in (0 : ℝ)..t, lamL κ m X G u ω =
      (∫ u in (0 : ℝ)..t, (κ * Real.cot (X u.toNNReal ω / 2) - m), ∫ _ in (0 : ℝ)..t, (1 : ℝ)) := by
    simp only [lamL, if_pos hω, intervalIntegral.integral_of_le t.coe_nonneg]
    rw [integral_pair i1.1 i2.1]
  rw [hpair]
  have et := h.heq ω hω t
  have e0 := h.heq ω hω 0
  simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero, h.hB0, mul_zero] at e0
  simp only [ΛL, if_pos hω, NNReal.coe_zero, h.hB0, mul_zero, sub_zero, e0,
    intervalIntegral.integral_const, smul_eq_mul, mul_one, Prod.mk_add_mk, zero_add]
  rw [et]
  congr 1
  ring

theorem norm_lamL_le {ω : Ω} (u : ℝ) :
    ‖lamL κ m X G u ω‖ ≤ κ * |Real.cot (X u.toNNReal ω / 2)| + (|m| + 1) := by
  by_cases hω : ω ∈ G
  · simp only [lamL, if_pos hω, Prod.norm_def, Real.norm_eq_abs, abs_one]
    have hk := h.hκ
    refine max_le ?_ ?_
    · calc |κ * Real.cot (X u.toNNReal ω / 2) - m|
          ≤ |κ * Real.cot (X u.toNNReal ω / 2)| + |m| := abs_sub _ _
        _ = κ * |Real.cot (X u.toNNReal ω / 2)| + |m| := by rw [abs_mul, abs_of_nonneg hk]
        _ ≤ _ := by linarith
    · have := mul_nonneg hk (abs_nonneg (Real.cot (X u.toNNReal ω / 2)))
      linarith [abs_nonneg m]
  · simp only [lamL, if_neg hω, norm_zero]
    have := mul_nonneg h.hκ (abs_nonneg (Real.cot (X u.toNNReal ω / 2)))
    linarith [abs_nonneg m]

end LbHyp

/-! ### The constants -/

/-- The drift bound on the side `s` of `b₂`. -/
def dS (κ m s b2 : ℝ) : ℝ := s * (κ * Real.cot (b2 / 2) - m)

/-- The exponent. -/
def lyLam (κ m e s b2 : ℝ) : ℝ := 2 * (|dS κ m s b2| + 1) / e ^ 2

/-- The level constant. -/
def lyA (κ m e s b2 : ℝ) : ℝ := Real.exp (2 * π * lyLam κ m e s b2) + 1

/-- The rate. -/
def lyθ (κ m e s b2 : ℝ) : ℝ :=
  lyLam κ m e s b2 * Real.exp (-(2 * π * lyLam κ m e s b2)) / lyA κ m e s b2

theorem lyLam_pos {κ m e s b2 : ℝ} (he : e ≠ 0) : 0 < lyLam κ m e s b2 := by
  unfold lyLam; positivity

theorem lyA_pos (κ m e s b2 : ℝ) : 0 < lyA κ m e s b2 := by unfold lyA; positivity

theorem lyθ_pos {κ m e s b2 : ℝ} (he : e ≠ 0) : 0 < lyθ κ m e s b2 := by
  have := lyLam_pos (κ := κ) (m := m) (s := s) (b2 := b2) he
  have := lyA_pos κ m e s b2
  unfold lyθ; positivity

/-- On the side `s` of `b₂`, the drift satisfies `s D ≥ dS`. -/
theorem dS_le {κ m s b2 y : ℝ} (hκ : 0 ≤ κ) (hs : s = 1 ∨ s = -1) (hb2 : b2 ∈ Ioo 0 (2 * π))
    (hy : y ∈ Ioo 0 (2 * π)) (hside : s * (y - b2) ≤ 0) :
    dS κ m s b2 ≤ s * (κ * Real.cot (y / 2) - m) := by
  unfold dS
  rcases hs with rfl | rfl
  · have hle : y ≤ b2 := by linarith
    have := GapPath.antitoneOn_cot_half' hy hb2 hle
    nlinarith
  · have hle : b2 ≤ y := by linarith
    have := GapPath.antitoneOn_cot_half' hb2 hy hle
    nlinarith

theorem one_le_side {κ m e s b2 D : ℝ} (he : e ≠ 0) (hD : dS κ m s b2 ≤ s * D) :
    1 ≤ s * D + lyLam κ m e s b2 * e ^ 2 / 2 := by
  have he2 : 0 < e ^ 2 := by positivity
  have : lyLam κ m e s b2 * e ^ 2 / 2 = |dS κ m s b2| + 1 := by
    unfold lyLam; field_simp
  rw [this]
  linarith [neg_abs_le (dS κ m s b2)]

end IGBlueprint.Lib.LbHit
