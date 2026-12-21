import IGBlueprint.Lib.N27_3PairRealize
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N2_8
import IGBlueprint.Lib.N5_2ClockRead
import IGBlueprint.Lib.N5_2J
import IGBlueprint.Lib.N5_2S
import IGBlueprint.Lib.N5_2W

/-!
# Node 27.3 — Exact Canonical-Clock Conversion & Merge/Crossing First-Contact Reduction (`N27_3GateAllRegimes`)

Strict standard-only helper module (zero `sorry`s) providing the exact canonical-clock
bijection between `completedTrace η ζ` clock times `r ∈ [0, 1)` and capacity times `u < ζ`
(via `N5_2.capacityClock` and `N4_3Rep.sec` / `Phi_surj`), and connecting `InteractingSLE`'s
`Seal.Final.IsFlowLine_merges` (Regime 2, `Δ = 0`) and
`AuditFix.StrongCross.strongCrossStatement_holds` (Regime 3, `-πχ < Δ < 0`)
to `N27_3GatePairRule.rule_of_merge_signed` and `rule_of_strongCross_signed`:

1. `ae_injOn_pos_of_isFlowLine`: for `flowing k` (`0 < k < 4`) and any `ready` word,
   an `IsFlowLine` is a.s. injective on `{t | (t : ℝ≥0∞) ≤ ζ}` with `0 < ζ`.
2. `capClock` / `capOfRun`: exact order-preserving inverse pair between `{u : ℝ≥0 | (u : ℝ≥0∞) < ζ}`
   and `Ico (0 : ℝ) 1` for any `Regular η ζ` with `InjOn η {u | u ≤ ζ}` and `0 < ζ`,
   giving `(completedTrace η ζ).run (capClock η ζ u) = pt (η u)` and
   `value ((completedTrace η ζ).run r) = η (capOfRun η ζ hL r)` for ALL `r ∈ Ico 0 1`!
3. `part_ct_pos_eq`: exact evaluation of `((completedTrace η ζ).part 0 τ).run r` via
   `N1_1.part_run`.
4. `merge_agree_to_passage_phi`: converts `AgreeAsCurvesAfter η₁ ζ₁ u₁ η₂ ζ₂ u₂` into the
   exact `u ∈ Ioo s 1`, `v ∈ Ioo t 1`, and strictly monotone continuous `φ : Icc s u → Icc t v`
   satisfying `b.pos (φ x) = a.pos x`, ready for `rule_of_merge_signed`.
5. `merge_no_earlier_pos_contact_of_firstAt`: under `AgreeAsCurvesAfter` at every interior contact
   and injectivity of `η₁`, any `a.firstAt b T s t` (`a.gateArc T`, `b.gateArc t`) forces `η₂`
   to miss the ENTIRE flow line `η₁` prior to `capOfRun η₂ ⊤ hL₂ t`.
6. `cross_firstAt_eq_isFirstContact`: under `IsFirstContact η₁ ζ₁ η₂ ζ₂ s₀ t₀`, any
   `a.firstAt b T s t` (`a.gateArc T`, `b.gateArc t`) forces `(s₀, t₀) = (capOfRun₁ s, capOfRun₂ t)`.
7. `strongCross_to_no_subarc`: converts the `noCommonOutgoingArc` conclusion of
   `StrongCross.strongCrossStatement_holds` directly into the `hno_sub` hypothesis of
   `rule_of_strongCross_signed`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open InteractingSLE

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-! ## Section 1: Almost-sure injectivity & positive lifetime for ready flowing `IsFlowLine`s -/

/-- For `flowing k` (`0 < k < 4`) and a `ready` word `b.word k x θ`, any `IsFlowLine` is
almost surely injective up to its lifetime `ζ` and has strictly positive lifetime `0 < ζ`. -/
theorem ae_injOn_pos_of_isFlowLine {Ω : Type} [MeasurableSpace Ω] {k : ℝ} (hk : flowing k)
    {b : Steps} {x θ : ℝ} (hw : (b.word k x θ).ready)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∀ᵐ ω ∂P, InjOn (η ω) {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω} ∧ 0 < ζ ω := by
  obtain ⟨h', F, W, VL, VR, B, -, hC, hgen⟩ := hF
  have hS := N5_2.signed_flow hC hgen
  have haux := Theorem15.aux25Statement k hk.1 hk.2 (b.word k x θ).xL (b.word k x θ).xR
    (b.word k x θ).ρL (b.word k x θ).ρR hw.1 P F _ _ _ B _ hS.2.1.1
  filter_upwards [haux, hgen, hS.2.1.1.2.2.2.2] with ω hω hg hp
  refine ⟨?_, pos_iff_ne_zero.2 fun h0 => hw.2 (hp.isForcePath.threshold_of_eq_zero h0)⟩
  have hinj := hω (fun t => η ω t - (x : ℂ)) hg
  intro t₁ ht₁ t₂ ht₂ he
  exact hinj ht₁ ht₂ (by dsimp only; rw [he])

/-! ## Section 2: Exact canonical-clock bijection `capClock` ↔ `capOfRun` -/

/-- Canonical clock time in `[0, 1]` corresponding to capacity time `u : ℝ≥0`. -/
def capClock (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) (u : ℝ≥0) : ℝ :=
  (N5_2.capacityClock η ζ u : ℝ)

theorem capClock_mem (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) (u : ℝ≥0) : capClock η ζ u ∈ unitInterval :=
  (N5_2.capacityClock η ζ u).2

theorem capClock_mono (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) : Monotone (capClock η ζ) :=
  fun _ _ h => N5_2.capacityClock_mono η ζ h

theorem capClock_zero {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    (hL : 0 < Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) 1) :
    capClock η ζ 0 = 0 := by
  unfold capClock N5_2.capacityClock
  have hpsi0 : N1_2.psi (0 : ℝ≥0) = 0 := by unfold N1_2.psi; simp
  have hu0 : (⟨N1_2.psi (0 : ℝ≥0), (by unfold N1_2.psi; positivity), (N1_2.psi_lt_one (0 : ℝ≥0).coe_nonneg).le⟩ : unitInterval) = 0 :=
    Subtype.ext hpsi0
  rw [hu0, N4_3Rep.Phi_zero _ hL]; rfl

theorem capClock_continuous {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    (hL : 0 < Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) 1) :
    Continuous (capClock η ζ) := by
  unfold capClock N5_2.capacityClock
  have hpsi : Continuous (fun u : ℝ≥0 => (⟨N1_2.psi (u : ℝ),
      (by unfold N1_2.psi; positivity), (N1_2.psi_lt_one u.coe_nonneg).le⟩ : unitInterval)) := by
    refine Continuous.subtype_mk ?_ _
    unfold N1_2.psi
    exact NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe) fun u => by positivity
  exact continuous_subtype_val.comp ((N4_3Rep.Phi_continuous _ hL).comp hpsi)

theorem capClock_run {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hreg : N5_2.Regular η ζ)
    (hL : 0 < Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) 1) {u : ℝ≥0} (hu : (u : ℝ≥0∞) ≤ ζ) :
    value ((completedTrace η ζ).run (capClock η ζ u)) = η u := by
  change value ((completedTrace η ζ).run (N5_2.capacityClock η ζ u)) = η u
  rw [N5_2.capacityClock_run hreg hL hu]; rfl

theorem capClock_strictMonoOn {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hreg : N5_2.Regular η ζ)
    (hi : InjOn η {u | (u : ℝ≥0∞) ≤ ζ})
    (hL : 0 < Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) 1) :
    StrictMonoOn (capClock η ζ) {u : ℝ≥0 | (u : ℝ≥0∞) ≤ ζ} := by
  intro u₁ hu₁ u₂ hu₂ hlt
  refine lt_of_le_of_ne (capClock_mono η ζ hlt.le) fun he => ?_
  have hv : η u₁ = η u₂ := by
    rw [← capClock_run hreg hL hu₁, ← capClock_run hreg hL hu₂, he]
  exact hlt.ne (hi hu₁ hu₂ hv)

theorem capClock_lt_one {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hreg : N5_2.Regular η ζ)
    (hi : InjOn η {u | (u : ℝ≥0∞) ≤ ζ}) (hpos : 0 < ζ) {u : ℝ≥0} (hu : (u : ℝ≥0∞) ≤ ζ) :
    capClock η ζ u < 1 ↔ (u : ℝ≥0∞) < ζ :=
  N5_2.capacityClock_lt_one hreg hi hpos hu

theorem capClock_mem_Ioo {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hreg : N5_2.Regular η ζ)
    (hi : InjOn η {u | (u : ℝ≥0∞) ≤ ζ}) (hpos : 0 < ζ) {u : ℝ≥0} (hu0 : 0 < u) (huζ : (u : ℝ≥0∞) < ζ) :
    capClock η ζ u ∈ Ioo (0 : ℝ) 1 := by
  have hL := N5_2.ct_capacity_positive hreg hi hpos
  refine ⟨?_, (capClock_lt_one hreg hi hpos huζ.le).2 huζ⟩
  rw [← capClock_zero hL]
  exact capClock_strictMonoOn hreg hi hL (zero_le _) huζ.le hu0

/-- Exact inverse of `capClock η ζ` on `Ico (0 : ℝ) 1`, defined via `N4_3Rep.sec`. -/
def capOfRun (η : ℝ≥0 → ℂ) (ζ : ℝ≥0∞)
    (hL : 0 < Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) 1) (r : ℝ) : ℝ≥0 :=
  if hr : r ∈ Ico (0 : ℝ) 1 then
    let w := N4_3Rep.sec (N5_2.rawOf (N5_2.ctFun η ζ)) hL ⟨r, hr.1, hr.2.le⟩
    ((w : ℝ) / (1 - (w : ℝ))).toNNReal
  else 0

private theorem sec_lt_one {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    (hL : 0 < Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) 1)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    ((N4_3Rep.sec (N5_2.rawOf (N5_2.ctFun η ζ)) hL ⟨r, hr.1, hr.2.le⟩ : unitInterval) : ℝ) < 1 := by
  set w := N4_3Rep.sec (N5_2.rawOf (N5_2.ctFun η ζ)) hL ⟨r, hr.1, hr.2.le⟩
  refine lt_of_le_of_ne w.2.2 fun he => ?_
  have h1 : w = 1 := Subtype.ext he
  have hsec := N4_3Rep.Phi_sec (N5_2.rawOf (N5_2.ctFun η ζ)) hL ⟨r, hr.1, hr.2.le⟩
  rw [h1, N4_3Rep.Phi_one _ hL] at hsec
  have := congrArg Subtype.val hsec; simp at this; linarith [hr.2]

private theorem psi_capOfRun {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    (hL : 0 < Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) 1)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    N1_2.psi (capOfRun η ζ hL r : ℝ) =
      (N4_3Rep.sec (N5_2.rawOf (N5_2.ctFun η ζ)) hL ⟨r, hr.1, hr.2.le⟩ : ℝ) := by
  set w := N4_3Rep.sec (N5_2.rawOf (N5_2.ctFun η ζ)) hL ⟨r, hr.1, hr.2.le⟩
  have hw1 : (w : ℝ) < 1 := sec_lt_one hL hr
  have hden : 0 < 1 - (w : ℝ) := sub_pos.2 hw1
  have hnn : 0 ≤ (w : ℝ) / (1 - (w : ℝ)) := div_nonneg w.2.1 hden.le
  simp only [capOfRun, dif_pos hr]
  unfold N1_2.psi
  rw [Real.coe_toNNReal _ hnn]
  field_simp [hden.ne']; ring

theorem capClock_capOfRun {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    (hL : 0 < Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) 1)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    capClock η ζ (capOfRun η ζ hL r) = r := by
  unfold capClock N5_2.capacityClock
  have hsub : (⟨N1_2.psi (capOfRun η ζ hL r : ℝ), (by unfold N1_2.psi; positivity),
      (N1_2.psi_lt_one (capOfRun η ζ hL r).coe_nonneg).le⟩ : unitInterval) =
      N4_3Rep.sec (N5_2.rawOf (N5_2.ctFun η ζ)) hL ⟨r, hr.1, hr.2.le⟩ :=
    Subtype.ext (psi_capOfRun hL hr)
  rw [hsub, N4_3Rep.Phi_sec]

theorem capOfRun_strictMonoOn {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞}
    (hL : 0 < Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) 1) :
    StrictMonoOn (capOfRun η ζ hL) (Ico (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  by_contra hle; push_neg at hle
  have hmono := capClock_mono η ζ hle
  rw [capClock_capOfRun hL hr₁, capClock_capOfRun hL hr₂] at hmono
  linarith

theorem capOfRun_lt_life {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hreg : N5_2.Regular η ζ)
    (hi : InjOn η {u | (u : ℝ≥0∞) ≤ ζ}) (hpos : 0 < ζ)
    (hL : 0 < Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) 1)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    (capOfRun η ζ hL r : ℝ≥0∞) < ζ := by
  by_contra hle; push_neg at hle
  have hζfin : ζ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  have hle_nn : ζ.toNNReal ≤ capOfRun η ζ hL r :=
    ENNReal.coe_le_coe.1 (by rwa [ENNReal.coe_toNNReal hζfin])
  have h1 : ¬ capClock η ζ ζ.toNNReal < 1 := by
    rw [capClock_lt_one hreg hi hpos ENNReal.coe_toNNReal_le_self, ENNReal.coe_toNNReal hζfin]
    exact lt_irrefl _
  have h2 : 1 ≤ capClock η ζ ζ.toNNReal := not_lt.1 h1
  have h3 := h2.trans (capClock_mono η ζ hle_nn)
  rw [capClock_capOfRun hL hr] at h3
  linarith [hr.2]

theorem capOfRun_capClock {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hreg : N5_2.Regular η ζ)
    (hi : InjOn η {u | (u : ℝ≥0∞) ≤ ζ}) (hpos : 0 < ζ)
    (hL : 0 < Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) 1)
    {u : ℝ≥0} (hu : (u : ℝ≥0∞) < ζ) :
    capOfRun η ζ hL (capClock η ζ u) = u := by
  have hmem : capClock η ζ u ∈ Ico (0 : ℝ) 1 :=
    ⟨(capClock_mem η ζ u).1, (capClock_lt_one hreg hi hpos hu.le).2 hu⟩
  have hlt := capOfRun_lt_life hreg hi hpos hL hmem
  have heq : capClock η ζ (capOfRun η ζ hL (capClock η ζ u)) = capClock η ζ u :=
    capClock_capOfRun hL hmem
  exact (capClock_strictMonoOn hreg hi hL).injOn hlt.le hu.le heq

theorem capOfRun_zero {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hreg : N5_2.Regular η ζ)
    (hi : InjOn η {u | (u : ℝ≥0∞) ≤ ζ}) (hpos : 0 < ζ)
    (hL : 0 < Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) 1) :
    capOfRun η ζ hL 0 = 0 := by
  rw [← capClock_zero hL]; exact capOfRun_capClock hreg hi hpos hL hpos

theorem capOfRun_pos_of_pos {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hreg : N5_2.Regular η ζ)
    (hi : InjOn η {u | (u : ℝ≥0∞) ≤ ζ}) (hpos : 0 < ζ)
    (hL : 0 < Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) 1)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < capOfRun η ζ hL r := by
  rw [← capOfRun_zero hreg hi hpos hL]
  exact capOfRun_strictMonoOn hL ⟨le_rfl, zero_lt_one⟩ ⟨hr.1.le, hr.2⟩ hr.1

/-- For ANY `r ∈ [0, 1)` on a simple `completedTrace η ζ`, `(completedTrace η ζ).run r` is finite
and equals `pt (η (capOfRun η ζ hL r))`! -/
theorem completedTrace_run_eq {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hreg : N5_2.Regular η ζ)
    (hi : InjOn η {u | (u : ℝ≥0∞) ≤ ζ}) (hpos : 0 < ζ)
    (hL : 0 < Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) 1)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    (completedTrace η ζ).run r = pt (η (capOfRun η ζ hL r)) := by
  have hlt := capOfRun_lt_life hreg hi hpos hL hr
  have hr_eq : r = (N5_2.capacityClock η ζ (capOfRun η ζ hL r) : ℝ) := (capClock_capOfRun hL hr).symm
  rw [hr_eq, N5_2.capacityClock_run hreg hL hlt.le]

theorem completedTrace_val_of_lt {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hreg : N5_2.Regular η ζ)
    (hi : InjOn η {u | (u : ℝ≥0∞) ≤ ζ}) (hpos : 0 < ζ)
    (hL : 0 < Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    value ((completedTrace η ζ).run r) = η (capOfRun η ζ hL r) := by
  rw [completedTrace_run_eq hreg hi hpos hL ⟨hr0, hr1⟩]; rfl

theorem completedTrace_run_ne_pole {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hreg : N5_2.Regular η ζ)
    (hi : InjOn η {u | (u : ℝ≥0∞) ≤ ζ}) (hpos : 0 < ζ)
    (hL : 0 < Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) 1)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    (completedTrace η ζ).run r ≠ pole := by
  rw [completedTrace_run_eq hreg hi hpos hL hr]; exact OnePoint.coe_ne_infty _

theorem part_ct_pos_eq {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hreg : N5_2.Regular η ζ)
    (hi : InjOn η {u | (u : ℝ≥0∞) ≤ ζ}) (hpos : 0 < ζ)
    (hL : 0 < Curve.clock (N5_2.rawOf (N5_2.ctFun η ζ)) 1)
    {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    value (((completedTrace η ζ).part 0 τ).run r) = η (capOfRun η ζ hL (τ * r)) := by
  rw [N1_1.part_run (completedTrace η ζ) ⟨hτ.1.le, hτ.2⟩ ⟨hr0, hr1.le⟩]
  exact completedTrace_val_of_lt hreg hi hpos hL (mul_nonneg hτ.1.le hr0) (by nlinarith [hτ.2])

/-! ## Section 3: `AgreeAsCurvesAfter` → strict monotone continuous `φ` for `rule_of_merge_signed` -/

/-- Converts `AgreeAsCurvesAfter η₁ ζ₁ (capOfRun₁ s) η₂ ζ₂ (capOfRun₂ t)` into `u ∈ Ioo s 1`,
`v ∈ Ioo t 1`, and a strictly monotone continuous `φ : ℝ → ℝ` on `Icc s u` mapping `[s, u]`
onto `[t, v]` with `b.pos (φ x) = a.pos x` — the exact input required by `rule_of_merge_signed`! -/
theorem merge_agree_to_passage_phi {k α β : ℝ} {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞}
    (hreg₁ : N5_2.Regular η₁ ζ₁) (hreg₂ : N5_2.Regular η₂ ζ₂)
    (hi₁ : InjOn η₁ {u | (u : ℝ≥0∞) ≤ ζ₁}) (hi₂ : InjOn η₂ {u | (u : ℝ≥0∞) ≤ ζ₂})
    (hpos₁ : 0 < ζ₁) (hpos₂ : 0 < ζ₂)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hag : AgreeAsCurvesAfter η₁ ζ₁ (capOfRun η₁ ζ₁ (N5_2.ct_capacity_positive hreg₁ hi₁ hpos₁) s)
      η₂ ζ₂ (capOfRun η₂ ζ₂ (N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂) t)) :
    let a := boundaryPassage k α (completedTrace η₁ ζ₁)
    let b := boundaryPassage k β (completedTrace η₂ ζ₂)
    ∃ u ∈ a.I, ∃ v ∈ b.I, s < u ∧ t < v ∧
      ∃ φ : ℝ → ℝ, φ s = t ∧ φ u = v ∧
        StrictMonoOn φ (Icc s u) ∧ ContinuousOn φ (Icc s u) ∧
        ∀ x ∈ Icc s u, b.pos (φ x) = a.pos x := by
  intro a b
  have hL₁ := N5_2.ct_capacity_positive hreg₁ hi₁ hpos₁
  have hL₂ := N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂
  let u_s : ℝ≥0 := capOfRun η₁ ζ₁ hL₁ s
  let v_t : ℝ≥0 := capOfRun η₂ ζ₂ hL₂ t
  have hsζ : (u_s : ℝ≥0∞) < ζ₁ := capOfRun_lt_life hreg₁ hi₁ hpos₁ hL₁ ⟨hs.1.le, hs.2⟩
  have htζ : (v_t : ℝ≥0∞) < ζ₂ := capOfRun_lt_life hreg₂ hi₂ hpos₂ hL₂ ⟨ht.1.le, ht.2⟩
  obtain ⟨a_end, c_end, hsa, haζ, htc, hcζ, hend, e, heq⟩ := hag
  have hsa_lt : (u_s : ℝ≥0∞) < a_end := by
    rcases hend with rfl | rfl
    · exact hsζ
    · by_contra hle
      have heq_a : a_end = (u_s : ℝ≥0∞) := le_antisymm (not_lt.1 hle) hsa
      obtain ⟨w, hwt, hwζ⟩ := ENNReal.exists_between htζ
      rcases ENNReal.lt_iff_exists_coe.1 (lt_of_lt_of_le hwζ le_top) with ⟨w', hw', _⟩
      subst hw'
      have hw_gt : v_t < w' := ENNReal.coe_lt_coe.1 hwt
      have h1 : e.symm ⟨v_t, ⟨le_rfl, htc⟩⟩ = e.symm ⟨w', ⟨hw_gt.le, hwζ.le⟩⟩ := by
        apply Subtype.ext
        have hle1 : ((e.symm ⟨v_t, ⟨le_rfl, htc⟩⟩).1 : ℝ≥0∞) ≤ u_s :=
          heq_a ▸ (e.symm ⟨v_t, ⟨le_rfl, htc⟩⟩).2.2
        have hle2 : ((e.symm ⟨w', ⟨hw_gt.le, hwζ.le⟩⟩).1 : ℝ≥0∞) ≤ u_s :=
          heq_a ▸ (e.symm ⟨w', ⟨hw_gt.le, hwζ.le⟩⟩).2.2
        exact (le_antisymm (ENNReal.coe_le_coe.1 hle1) (e.symm _).2.1).trans
          (le_antisymm (ENNReal.coe_le_coe.1 hle2) (e.symm _).2.1).symm
      exact hw_gt.ne (congrArg Subtype.val (e.symm.injective h1))
  obtain ⟨u₀_e, hu₀_1, hu₀_2⟩ := ENNReal.exists_between hsa_lt
  rcases ENNReal.lt_iff_exists_coe.1 (lt_of_lt_of_le hu₀_2 le_top) with ⟨u₀, rfl, _⟩
  have hs_lt_u₀ : u_s < u₀ := ENNReal.coe_lt_coe.1 hu₀_1
  have hu₀_lt_ζ₁ : (u₀ : ℝ≥0∞) < ζ₁ := lt_of_lt_of_le hu₀_2 haζ
  let u_sub : {w : ℝ≥0 // u_s ≤ w ∧ (w : ℝ≥0∞) ≤ a_end} := ⟨u₀, hs_lt_u₀.le, hu₀_2.le⟩
  let s_sub : {w : ℝ≥0 // u_s ≤ w ∧ (w : ℝ≥0∞) ≤ a_end} := ⟨u_s, le_rfl, hsa⟩
  have hes_eq : (e s_sub).1 = v_t := by
    refine le_antisymm ?_ (e s_sub).2.1
    have hinv : s_sub ≤ e.symm ⟨v_t, ⟨le_rfl, htc⟩⟩ := (e.symm ⟨v_t, ⟨le_rfl, htc⟩⟩).2.1
    simpa using e.monotone hinv
  let v₀ : ℝ≥0 := (e u_sub).1
  have ht_lt_v₀ : v_t < v₀ := by rw [← hes_eq]; exact e.strictMono hs_lt_u₀
  let u₁ : ℝ≥0 := (u_s + u₀) / 2
  have hs_lt_u₁ : u_s < u₁ := by
    change u_s < (u_s + u₀) / 2
    rw [← NNReal.coe_lt_coe]; push_cast; linarith [show (u_s : ℝ) < (u₀ : ℝ) from hs_lt_u₀]
  have hu₁_lt_u₀ : u₁ < u₀ := by
    change (u_s + u₀) / 2 < u₀
    rw [← NNReal.coe_lt_coe]; push_cast; linarith [show (u_s : ℝ) < (u₀ : ℝ) from hs_lt_u₀]
  have hu₁_lt_ζ₁ : (u₁ : ℝ≥0∞) < ζ₁ := (ENNReal.coe_lt_coe.2 hu₁_lt_u₀).trans hu₀_lt_ζ₁
  let u₁_sub : {w : ℝ≥0 // u_s ≤ w ∧ (w : ℝ≥0∞) ≤ a_end} :=
    ⟨u₁, hs_lt_u₁.le, (ENNReal.coe_le_coe.2 hu₁_lt_u₀.le).trans hu₀_2.le⟩
  let v₁ : ℝ≥0 := (e u₁_sub).1
  have ht_lt_v₁ : v_t < v₁ := by rw [← hes_eq]; exact e.strictMono hs_lt_u₁
  have hv₁_lt_v₀ : v₁ < v₀ := e.strictMono hu₁_lt_u₀
  have hv₁_lt_ζ₂ : (v₁ : ℝ≥0∞) < ζ₂ :=
    lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hv₁_lt_v₀) ((e u_sub).2.2.trans hcζ)
  let u : ℝ := capClock η₁ ζ₁ u₁
  let v : ℝ := capClock η₂ ζ₂ v₁
  have hsu : s < u := by
    rw [← capClock_capOfRun hL₁ ⟨hs.1.le, hs.2⟩]
    exact capClock_strictMonoOn hreg₁ hi₁ hL₁ hsζ.le hu₁_lt_ζ₁.le hs_lt_u₁
  have htv : t < v := by
    rw [← capClock_capOfRun hL₂ ⟨ht.1.le, ht.2⟩]
    exact capClock_strictMonoOn hreg₂ hi₂ hL₂ htζ.le hv₁_lt_ζ₂.le ht_lt_v₁
  have hu_I : u ∈ a.I := ⟨hs.1.trans hsu, (capClock_lt_one hreg₁ hi₁ hpos₁ hu₁_lt_ζ₁.le).2 hu₁_lt_ζ₁⟩
  have hv_I : v ∈ b.I := ⟨ht.1.trans htv, (capClock_lt_one hreg₂ hi₂ hpos₂ hv₁_lt_ζ₂.le).2 hv₁_lt_ζ₂⟩
  have hcap_in : ∀ x ∈ Icc s u, u_s ≤ capOfRun η₁ ζ₁ hL₁ x ∧ (capOfRun η₁ ζ₁ hL₁ x : ℝ≥0∞) ≤ a_end := fun x hx =>
    have hx_I : x ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le.trans hx.1, hx.2.trans_lt hu_I.2⟩
    ⟨(capOfRun_strictMonoOn hL₁).monotoneOn ⟨hs.1.le, hs.2⟩ hx_I hx.1,
     (ENNReal.coe_le_coe.2 (capOfRun_capClock hreg₁ hi₁ hpos₁ hL₁ hu₁_lt_ζ₁ ▸
       (capOfRun_strictMonoOn hL₁).monotoneOn hx_I ⟨hu_I.1.le, hu_I.2⟩ hx.2)).trans
       ((ENNReal.coe_le_coe.2 hu₁_lt_u₀.le).trans hu₀_2.le)⟩
  let φ : ℝ → ℝ := fun x =>
    if hx : x ∈ Icc s u then capClock η₂ ζ₂ (e ⟨capOfRun η₁ ζ₁ hL₁ x, hcap_in x hx⟩).1 else t
  have hφs : φ s = t := by
    simp only [φ, dif_pos ⟨le_rfl, hsu.le⟩]
    change capClock η₂ ζ₂ (e s_sub).1 = t
    rw [hes_eq, capClock_capOfRun hL₂ ⟨ht.1.le, ht.2⟩]
  have hφu : φ u = v := by
    simp only [φ, dif_pos ⟨hsu.le, le_rfl⟩]
    have hsub_eq : (⟨capOfRun η₁ ζ₁ hL₁ u, hcap_in u ⟨hsu.le, le_rfl⟩⟩ :
        {w : ℝ≥0 // u_s ≤ w ∧ (w : ℝ≥0∞) ≤ a_end}) = u₁_sub :=
      Subtype.ext (capOfRun_capClock hreg₁ hi₁ hpos₁ hL₁ hu₁_lt_ζ₁)
    rw [hsub_eq]
  have hφ_mono : StrictMonoOn φ (Icc s u) := fun x₁ hx₁ x₂ hx₂ hlt => by
    simp only [φ, dif_pos hx₁, dif_pos hx₂]
    have h1 : x₁ ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le.trans hx₁.1, hx₁.2.trans_lt hu_I.2⟩
    have h2 : x₂ ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le.trans hx₂.1, hx₂.2.trans_lt hu_I.2⟩
    have hsub_lt : (⟨capOfRun η₁ ζ₁ hL₁ x₁, hcap_in x₁ hx₁⟩ : {w : ℝ≥0 // u_s ≤ w ∧ (w : ℝ≥0∞) ≤ a_end}) <
        ⟨capOfRun η₁ ζ₁ hL₁ x₂, hcap_in x₂ hx₂⟩ := capOfRun_strictMonoOn hL₁ h1 h2 hlt
    have he1_le : ((e ⟨capOfRun η₁ ζ₁ hL₁ x₁, hcap_in x₁ hx₁⟩).1 : ℝ≥0∞) ≤ ζ₂ :=
      (e _).2.2.trans hcζ
    have he2_le : ((e ⟨capOfRun η₁ ζ₁ hL₁ x₂, hcap_in x₂ hx₂⟩).1 : ℝ≥0∞) ≤ ζ₂ :=
      (e _).2.2.trans hcζ
    exact capClock_strictMonoOn hreg₂ hi₂ hL₂ he1_le he2_le (e.strictMono hsub_lt)
  have hφ_surj : Icc t v ⊆ φ '' Icc s u := fun y hy => by
    have hy_I : y ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le.trans hy.1, hy.2.trans_lt hv_I.2⟩
    have hty_lo : v_t ≤ capOfRun η₂ ζ₂ hL₂ y := (capOfRun_strictMonoOn hL₂).monotoneOn ⟨ht.1.le, ht.2⟩ hy_I hy.1
    have hty_hi : capOfRun η₂ ζ₂ hL₂ y ≤ v₁ :=
      capOfRun_capClock hreg₂ hi₂ hpos₂ hL₂ hv₁_lt_ζ₂ ▸
        (capOfRun_strictMonoOn hL₂).monotoneOn hy_I ⟨hv_I.1.le, hv_I.2⟩ hy.2
    let y_sub : {w : ℝ≥0 // v_t ≤ w ∧ (w : ℝ≥0∞) ≤ c_end} :=
      ⟨capOfRun η₂ ζ₂ hL₂ y, hty_lo, (ENNReal.coe_le_coe.2 hty_hi).trans (e u₁_sub).2.2⟩
    let x_sub := e.symm y_sub
    have hx_lo : u_s ≤ x_sub.1 := x_sub.2.1
    have hx_hi : x_sub.1 ≤ u₁ := e.le_iff_le.1 (by simpa [x_sub] using hty_hi)
    have hx_lt_ζ₁ : (x_sub.1 : ℝ≥0∞) < ζ₁ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hx_hi) hu₁_lt_ζ₁
    let x : ℝ := capClock η₁ ζ₁ x_sub.1
    have hx_mem : x ∈ Icc s u :=
      ⟨capClock_capOfRun hL₁ ⟨hs.1.le, hs.2⟩ ▸ capClock_mono η₁ ζ₁ hx_lo,
       capClock_mono η₁ ζ₁ hx_hi⟩
    refine ⟨x, hx_mem, ?_⟩
    simp only [φ, dif_pos hx_mem]
    have hsub_eq : (⟨capOfRun η₁ ζ₁ hL₁ x, hcap_in x hx_mem⟩ :
        {w : ℝ≥0 // u_s ≤ w ∧ (w : ℝ≥0∞) ≤ a_end}) = x_sub :=
      Subtype.ext (capOfRun_capClock hreg₁ hi₁ hpos₁ hL₁ hx_lt_ζ₁)
    rw [hsub_eq]
    have hy_eq : (e x_sub).1 = capOfRun η₂ ζ₂ hL₂ y := congrArg Subtype.val (e.apply_symm_apply y_sub)
    rw [hy_eq, capClock_capOfRun hL₂ hy_I]
  have hφ_cont : ContinuousOn φ (Icc s u) := by
    rw [continuousOn_iff_continuous_restrict]
    let f : Icc s u → Icc t v := fun x =>
      ⟨φ x.1, ⟨hφs ▸ hφ_mono.monotoneOn ⟨le_rfl, hsu.le⟩ x.2 x.2.1,
               hφu ▸ hφ_mono.monotoneOn x.2 ⟨hsu.le, le_rfl⟩ x.2.2⟩⟩
    have hf_iso : Icc s u ≃o Icc t v :=
      OrderIso.ofStrictMono f (fun x₁ x₂ hlt => hφ_mono x₁.2 x₂.2 hlt)
        (fun y => by obtain ⟨x, hx, hxy⟩ := hφ_surj y.2; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)
    exact continuous_subtype_val.comp hf_iso.continuous
  have hφ_pos : ∀ x ∈ Icc s u, b.pos (φ x) = a.pos x := fun x hx => by
    have hx_I : x ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le.trans hx.1, hx.2.trans_lt hu_I.2⟩
    have hφx_mem : φ x ∈ Icc t v :=
      ⟨hφs ▸ hφ_mono.monotoneOn ⟨le_rfl, hsu.le⟩ hx hx.1,
       hφu ▸ hφ_mono.monotoneOn hx ⟨hsu.le, le_rfl⟩ hx.2⟩
    have hφx_I : φ x ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le.trans hφx_mem.1, hφx_mem.2.trans_lt hv_I.2⟩
    have hle_u1 : (⟨capOfRun η₁ ζ₁ hL₁ x, hcap_in x hx⟩ :
        {w : ℝ≥0 // u_s ≤ w ∧ (w : ℝ≥0∞) ≤ a_end}) ≤ u₁_sub :=
      capOfRun_capClock hreg₁ hi₁ hpos₁ hL₁ hu₁_lt_ζ₁ ▸
        (capOfRun_strictMonoOn hL₁).monotoneOn hx_I ⟨hu_I.1.le, hu_I.2⟩ hx.2
    have hty_lt : ((e ⟨capOfRun η₁ ζ₁ hL₁ x, hcap_in x hx⟩).1 : ℝ≥0∞) < ζ₂ :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (e.monotone hle_u1)) hv₁_lt_ζ₂
    have hcap_φx : capOfRun η₂ ζ₂ hL₂ (φ x) = (e ⟨capOfRun η₁ ζ₁ hL₁ x, hcap_in x hx⟩).1 := by
      simp only [φ, dif_pos hx]
      exact capOfRun_capClock hreg₂ hi₂ hpos₂ hL₂ hty_lt
    change value ((completedTrace η₂ ζ₂).run (φ x)) = value ((completedTrace η₁ ζ₁).run x)
    rw [completedTrace_val_of_lt hreg₂ hi₂ hpos₂ hL₂ hφx_I.1 hφx_I.2,
      completedTrace_val_of_lt hreg₁ hi₁ hpos₁ hL₁ hx_I.1 hx_I.2, hcap_φx]
    exact heq ⟨capOfRun η₁ ζ₁ hL₁ x, hcap_in x hx⟩
  exact ⟨u, hu_I, v, hv_I, hsu, htv, φ, hφs, hφu, hφ_mono, hφ_cont, hφ_pos⟩

/-! ## Section 4: Merge & Crossing first-contact reductions -/

/-- For positive incoming times `0 < v < capOfRun η₂ ⊤ hL₂ t`, under `AgreeAsCurvesAfter`
at every interior contact, injectivity of `η₁, η₂`, and `η₁ 0 ∉ H` (from `N5_2.ae_start`),
any `firstAt` contact `(T, s, t)` on `(gateArc T, gateArc t)` forces `η₂` to miss the ENTIRE
flow line `η₁` prior to `capOfRun η₂ ⊤ hL₂ t`! -/
theorem merge_no_earlier_pos_contact_of_firstAt {k α β : ℝ} {η₁ η₂ : ℝ≥0 → ℂ}
    (hreg₁ : N5_2.Regular η₁ ⊤) (hreg₂ : N5_2.Regular η₂ ⊤)
    (hinj₁ : Function.Injective η₁) (hinj₂ : Function.Injective η₂)
    (hη₁0 : η₁ 0 ∉ QuantumZipper.H)
    (hmerge : ∀ u v : ℝ≥0, IsInteriorAvailableContact η₁ ⊤ η₂ ⊤ u v →
      AgreeAsCurvesAfter η₁ ⊤ u η₂ ⊤ v)
    {T s t : ℝ}
    (ha_gate : (boundaryPassage k α (completedTrace η₁ ⊤)).gateArc T)
    (hb_gate : (boundaryPassage k β (completedTrace η₂ ⊤)).gateArc t)
    (hfa : (boundaryPassage k α (completedTrace η₁ ⊤)).firstAt
      (boundaryPassage k β (completedTrace η₂ ⊤)) T s t) :
    ∀ u v : ℝ≥0, 0 < v →
      v < capOfRun η₂ ⊤ (N5_2.ct_capacity_positive hreg₂ (hinj₂.injOn _) WithTop.zero_lt_top) t →
      η₁ u ≠ η₂ v := by
  have hi₁ : InjOn η₁ {u | (u : ℝ≥0∞) ≤ ⊤} := hinj₁.injOn _
  have hi₂ : InjOn η₂ {u | (u : ℝ≥0∞) ≤ ⊤} := hinj₂.injOn _
  have hL₁ := N5_2.ct_capacity_positive hreg₁ hi₁ WithTop.zero_lt_top
  have hL₂ := N5_2.ct_capacity_positive hreg₂ hi₂ WithTop.zero_lt_top
  intro u v hv_pos hv_lt heq
  have hs0 : 0 < s := hfa.2.2.1.2.1.1.1
  have hs1 : s < 1 := hfa.2.1.trans ha_gate.2.1
  have ht0 : 0 < t := hb_gate.1
  have ht1 : t < 1 := hb_gate.2.1
  have hfv_Ioo : capClock η₂ ⊤ v ∈ Ioo (0 : ℝ) t :=
    ⟨(capClock_mem_Ioo hreg₂ hi₂ WithTop.zero_lt_top hv_pos ENNReal.coe_lt_top).1,
     capClock_capOfRun hL₂ ⟨ht0.le, ht1⟩ ▸
       capClock_strictMonoOn hreg₂ hi₂ hL₂ le_top le_top hv_lt⟩
  have hη₂v_H : η₂ v ∈ QuantumZipper.H := by
    have hval := capClock_run hreg₂ hL₂ (u := v) le_top
    have hmem := hb_gate.2.2.2 ⟨hfv_Ioo.1, hfv_Ioo.2.le⟩
    change value ((completedTrace η₂ ⊤).run (capClock η₂ ⊤ v)) ∈ H at hmem
    rwa [hval] at hmem
  have hic : IsInteriorAvailableContact η₁ ⊤ η₂ ⊤ u v :=
    ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top, heq, heq ▸ hη₂v_H⟩
  obtain ⟨a_end, c_end, hua, _, hvc, _, hend, e, heq_e⟩ := hmerge u v hic
  have hc_top : c_end = ⊤ := by
    rcases hend with rfl | rfl
    · by_contra hne
      rcases ENNReal.lt_iff_exists_coe.1 (lt_top_iff_ne_top.2 hne) with ⟨C, hC, _⟩
      subst hC
      have hbdd : Bornology.IsBounded (η₂ '' Icc v C) :=
        (isCompact_Icc.image_of_continuousOn (hreg₂.1.mono fun _ _ => le_top)).isBounded
      obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : ℂ)
      have htr : Tendsto (fun r : ℝ≥0 => ‖η₁ r‖) atTop atTop := by
        simpa [Filter.tendsto_atTop] using hreg₁.2
      obtain ⟨R, hR⟩ := (htr.eventually (Filter.eventually_gt_atTop M)).and (Filter.eventually_ge_atTop u) |>.exists
      have hmem : η₁ R ∈ η₂ '' Icc v C := by
        refine ⟨(e ⟨R, ⟨hR.2, le_top⟩⟩).1, ⟨(e _).2.1, ENNReal.coe_le_coe.1 (e _).2.2⟩, heq_e _⟩
      have hle : ‖η₁ R‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hmem
      linarith [hR.1]
    · rfl
  let t_sub : {w : ℝ≥0 // v ≤ w ∧ (w : ℝ≥0∞) ≤ c_end} := ⟨capOfRun η₂ ⊤ hL₂ t, hv_lt.le, hc_top ▸ le_top⟩
  let u' : ℝ≥0 := (e.symm t_sub).1
  have hu_lt_u' : u < u' := by
    have hv_sub : (⟨v, ⟨le_rfl, hvc⟩⟩ : {w : ℝ≥0 // v ≤ w ∧ (w : ℝ≥0∞) ≤ c_end}) < t_sub := hv_lt
    exact lt_of_le_of_lt (e.symm _).2.1 (e.symm.strictMono hv_sub)
  have hη₁_u' : η₁ u' = η₁ (capOfRun η₁ ⊤ hL₁ s) := by
    have h1 := heq_e (e.symm t_sub)
    simp only [OrderIso.apply_symm_apply] at h1
    have h2 : η₂ (capOfRun η₂ ⊤ hL₂ t) = η₁ (capOfRun η₁ ⊤ hL₁ s) := by
      have ha_s := completedTrace_val_of_lt hreg₁ hi₁ WithTop.zero_lt_top hL₁ hs0.le hs1
      have hb_t := completedTrace_val_of_lt hreg₂ hi₂ WithTop.zero_lt_top hL₂ ht0.le ht1
      have hpos : value ((completedTrace η₁ ⊤).run s) = value ((completedTrace η₂ ⊤).run t) := hfa.2.2.2.2.1
      rw [ha_s, hb_t] at hpos; exact hpos.symm
    exact h1.symm.trans h2
  have hu'_eq : u' = capOfRun η₁ ⊤ hL₁ s := hinj₁ hη₁_u'
  have hu_lt_s : u < capOfRun η₁ ⊤ hL₁ s := hu'_eq ▸ hu_lt_u'
  have hu_lt_T : u < capOfRun η₁ ⊤ hL₁ T :=
    hu_lt_s.trans (capOfRun_strictMonoOn hL₁ ⟨hs0.le, hs1⟩ ⟨ha_gate.1.le, ha_gate.2.1⟩ hfa.2.1)
  have hu_pos : 0 < u := by
    by_contra hu0; push_neg at hu0
    have h0 : u = 0 := le_antisymm hu0 (zero_le u)
    subst h0
    exact hη₁0 (heq.symm ▸ hη₂v_H)
  have hfu_I : capClock η₁ ⊤ u ∈ Ioo (0 : ℝ) 1 ∩ Iic T :=
    ⟨capClock_mem_Ioo hreg₁ hi₁ WithTop.zero_lt_top hu_pos ENNReal.coe_lt_top,
     (capClock_capOfRun hL₁ ⟨ha_gate.1.le, ha_gate.2.1⟩ ▸
       capClock_mono η₁ ⊤ hu_lt_T.le)⟩
  have hfv_I : capClock η₂ ⊤ v ∈ Ioo (0 : ℝ) 1 ∩ Iio t :=
    ⟨capClock_mem_Ioo hreg₂ hi₂ WithTop.zero_lt_top hv_pos ENNReal.coe_lt_top, hfv_Ioo.2⟩
  have hpos_eq : (boundaryPassage k α (completedTrace η₁ ⊤)).pos (capClock η₁ ⊤ u) =
      (boundaryPassage k β (completedTrace η₂ ⊤)).pos (capClock η₂ ⊤ v) := by
    change value ((completedTrace η₁ ⊤).run (capClock η₁ ⊤ u)) = value ((completedTrace η₂ ⊤).run (capClock η₂ ⊤ v))
    rw [capClock_run hreg₁ hL₁ le_top, capClock_run hreg₂ hL₂ le_top]
    exact heq
  exact Set.disjoint_left.1 hfa.2.2.2.2.2 ⟨capClock η₂ ⊤ v, hfv_I, rfl⟩ ⟨capClock η₁ ⊤ u, hfu_I, hpos_eq⟩

/-- In the crossing regime (`StrongCross`), any `IsFirstContact η₁ ζ₁ η₂ ζ₂ s₀ t₀`
at a `firstAt` contact `(T, s, t)` on `(gateArc T, gateArc t)` with distinct non-interior
starts (`η₁ 0 ∉ H`, `η₂ 0 ∉ H`, `η₁ 0 ≠ η₂ 0`) MUST coincide with `(capOfRun₁ s, capOfRun₂ t)`! -/
theorem cross_firstAt_eq_isFirstContact {k α β : ℝ} {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞}
    (hreg₁ : N5_2.Regular η₁ ζ₁) (hreg₂ : N5_2.Regular η₂ ζ₂)
    (hi₁ : InjOn η₁ {u | (u : ℝ≥0∞) ≤ ζ₁}) (hi₂ : InjOn η₂ {u | (u : ℝ≥0∞) ≤ ζ₂})
    (hpos₁ : 0 < ζ₁) (hpos₂ : 0 < ζ₂)
    (hη₁0 : η₁ 0 ∉ QuantumZipper.H) (hη₂0 : η₂ 0 ∉ QuantumZipper.H)
    (hstart_ne : η₁ 0 ≠ η₂ 0)
    {T s t : ℝ}
    (ha_gate : (boundaryPassage k α (completedTrace η₁ ζ₁)).gateArc T)
    (hb_gate : (boundaryPassage k β (completedTrace η₂ ζ₂)).gateArc t)
    (hfa : (boundaryPassage k α (completedTrace η₁ ζ₁)).firstAt
      (boundaryPassage k β (completedTrace η₂ ζ₂)) T s t)
    {s₀ t₀ : ℝ≥0} (hfc : IsFirstContact η₁ ζ₁ η₂ ζ₂ s₀ t₀) :
    s₀ = capOfRun η₁ ζ₁ (N5_2.ct_capacity_positive hreg₁ hi₁ hpos₁) s ∧
    t₀ = capOfRun η₂ ζ₂ (N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂) t := by
  have hL₁ := N5_2.ct_capacity_positive hreg₁ hi₁ hpos₁
  have hL₂ := N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂
  let u_s := capOfRun η₁ ζ₁ hL₁ s
  let v_t := capOfRun η₂ ζ₂ hL₂ t
  have hs0 : 0 < s := hfa.2.2.1.2.1.1.1
  have hs1 : s < 1 := hfa.2.1.trans ha_gate.2.1
  have ht0 : 0 < t := hb_gate.1
  have ht1 : t < 1 := hb_gate.2.1
  have hsζ : (u_s : ℝ≥0∞) < ζ₁ := capOfRun_lt_life hreg₁ hi₁ hpos₁ hL₁ ⟨hs0.le, hs1⟩
  have htζ : (v_t : ℝ≥0∞) < ζ₂ := capOfRun_lt_life hreg₂ hi₂ hpos₂ hL₂ ⟨ht0.le, ht1⟩
  have hst_eq : η₁ u_s = η₂ v_t := by
    have h1 := completedTrace_val_of_lt hreg₁ hi₁ hpos₁ hL₁ hs0.le hs1
    have h2 := completedTrace_val_of_lt hreg₂ hi₂ hpos₂ hL₂ ht0.le ht1
    have hpos : value ((completedTrace η₁ ζ₁).run s) = value ((completedTrace η₂ ζ₂).run t) := hfa.2.2.2.2.1
    rw [h1, h2] at hpos; exact hpos
  obtain ⟨hs₀_le, ht₀_le⟩ := hfc.2.2.2 u_s v_t hsζ.le htζ.le hst_eq
  have hs₀_lt_ζ₁ : (s₀ : ℝ≥0∞) < ζ₁ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs₀_le) hsζ
  have ht₀_lt_ζ₂ : (t₀ : ℝ≥0∞) < ζ₂ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht₀_le) htζ
  have hfs₀_le : capClock η₁ ζ₁ s₀ ≤ s := capClock_capOfRun hL₁ ⟨hs0.le, hs1⟩ ▸ capClock_mono η₁ ζ₁ hs₀_le
  have hft₀_le : capClock η₂ ζ₂ t₀ ≤ t := capClock_capOfRun hL₂ ⟨ht0.le, ht1⟩ ▸ capClock_mono η₂ ζ₂ ht₀_le
  have ht₀_eq : t₀ = v_t := by
    by_contra hne
    have ht₀_lt : t₀ < v_t := lt_of_le_of_ne ht₀_le hne
    by_cases ht₀_zero : t₀ = 0
    · subst ht₀_zero
      by_cases hs₀_zero : s₀ = 0
      · subst hs₀_zero; exact hstart_ne hfc.2.2.1
      · have hs₀_pos : 0 < s₀ := pos_iff_ne_zero.2 hs₀_zero
        have hmem := ha_gate.2.2.2 ⟨(capClock_mem_Ioo hreg₁ hi₁ hpos₁ hs₀_pos hs₀_lt_ζ₁).1, hfs₀_le.trans hfa.2.1.le⟩
        change value ((completedTrace η₁ ζ₁).run (capClock η₁ ζ₁ s₀)) ∈ H at hmem
        rw [capClock_run hreg₁ hL₁ hs₀_lt_ζ₁.le, hfc.2.2.1] at hmem
        exact hη₂0 hmem
    · have ht₀_pos : 0 < t₀ := pos_iff_ne_zero.2 ht₀_zero
      have hη₂_H : η₂ t₀ ∈ QuantumZipper.H := by
        have hmem := hb_gate.2.2.2 ⟨(capClock_mem_Ioo hreg₂ hi₂ hpos₂ ht₀_pos ht₀_lt_ζ₂).1, hft₀_le⟩
        change value ((completedTrace η₂ ζ₂).run (capClock η₂ ζ₂ t₀)) ∈ H at hmem
        rwa [capClock_run hreg₂ hL₂ ht₀_lt_ζ₂.le] at hmem
      have hs₀_pos : 0 < s₀ := by
        by_contra hle; have h0 : s₀ = 0 := le_antisymm (not_lt.1 hle) (zero_le _)
        subst h0; exact hη₁0 (hfc.2.2.1.symm ▸ hη₂_H)
      have hpos_eq : (boundaryPassage k α (completedTrace η₁ ζ₁)).pos (capClock η₁ ζ₁ s₀) =
          (boundaryPassage k β (completedTrace η₂ ζ₂)).pos (capClock η₂ ζ₂ t₀) := by
        change value ((completedTrace η₁ ζ₁).run (capClock η₁ ζ₁ s₀)) =
          value ((completedTrace η₂ ζ₂).run (capClock η₂ ζ₂ t₀))
        rw [capClock_run hreg₁ hL₁ hs₀_lt_ζ₁.le, capClock_run hreg₂ hL₂ ht₀_lt_ζ₂.le]
        exact hfc.2.2.1
      have hft₀_lt : capClock η₂ ζ₂ t₀ < t :=
        capClock_capOfRun hL₂ ⟨ht0.le, ht1⟩ ▸ capClock_strictMonoOn hreg₂ hi₂ hL₂ ht₀_lt_ζ₂.le htζ.le ht₀_lt
      exact Set.disjoint_left.1 hfa.2.2.2.2.2
        ⟨capClock η₂ ζ₂ t₀, ⟨capClock_mem_Ioo hreg₂ hi₂ hpos₂ ht₀_pos ht₀_lt_ζ₂, hft₀_lt⟩, rfl⟩
        ⟨capClock η₁ ζ₁ s₀, ⟨capClock_mem_Ioo hreg₁ hi₁ hpos₁ hs₀_pos hs₀_lt_ζ₁, hfs₀_le.trans hfa.2.1.le⟩, hpos_eq⟩
  refine ⟨?_, ht₀_eq⟩
  have hη₁_eq : η₁ s₀ = η₁ u_s := hfc.2.2.1.trans (by rw [ht₀_eq, hst_eq])
  exact hi₁ hs₀_lt_ζ₁.le hsζ.le hη₁_eq

/-- Converts `IsFirstContact` + `noCommonOutgoingArc` from `StrongCross.strongCrossStatement_holds`
directly into the `hno_sub` hypothesis of `rule_of_strongCross_signed`! -/
theorem strongCross_to_no_subarc {k α β : ℝ} {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞}
    (hreg₁ : N5_2.Regular η₁ ζ₁) (hreg₂ : N5_2.Regular η₂ ζ₂)
    (hi₁ : InjOn η₁ {u | (u : ℝ≥0∞) ≤ ζ₁}) (hi₂ : InjOn η₂ {u | (u : ℝ≥0∞) ≤ ζ₂})
    (hpos₁ : 0 < ζ₁) (hpos₂ : 0 < ζ₂)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hη₂_H : η₂ (capOfRun η₂ ζ₂ (N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂) t) ∈ QuantumZipper.H)
    (hfc : IsFirstContact η₁ ζ₁ η₂ ζ₂
      (capOfRun η₁ ζ₁ (N5_2.ct_capacity_positive hreg₁ hi₁ hpos₁) s)
      (capOfRun η₂ ζ₂ (N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂) t))
    (hno_out : ∀ c c' : ℝ≥0,
      capOfRun η₂ ζ₂ (N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂) t ≤ c → c < c' → (c' : ℝ≥0∞) ≤ ζ₂ →
      ¬ η₂ '' Ioo c c' ⊆ η₁ '' {u : ℝ≥0 |
        capOfRun η₁ ζ₁ (N5_2.ct_capacity_positive hreg₁ hi₁ hpos₁) s ≤ u ∧ (u : ℝ≥0∞) < ζ₁})
    (hζ₁_top : ζ₁ = ⊤) :
    ∀ ε > 0, ∀ δ > 0, ∃ q ∈ Ioo t (t + ε),
      (boundaryPassage k β (completedTrace η₂ ζ₂)).pos q ∉
        (boundaryPassage k α (completedTrace η₁ ζ₁)).pos '' Icc (s - δ) (s + δ) := by
  have hL₁ := N5_2.ct_capacity_positive hreg₁ hi₁ hpos₁
  have hL₂ := N5_2.ct_capacity_positive hreg₂ hi₂ hpos₂
  let u_s := capOfRun η₁ ζ₁ hL₁ s
  let v_t := capOfRun η₂ ζ₂ hL₂ t
  have htζ : (v_t : ℝ≥0∞) < ζ₂ := capOfRun_lt_life hreg₂ hi₂ hpos₂ hL₂ ⟨ht.1.le, ht.2⟩
  intro ε hε δ _
  obtain ⟨v_e, hv1, hv2⟩ := ENNReal.exists_between htζ
  rcases ENNReal.lt_iff_exists_coe.1 (lt_of_lt_of_le hv2 le_top) with ⟨v₀, rfl, _⟩
  have ht_lt_v₀ : v_t < v₀ := ENNReal.coe_lt_coe.1 hv1
  have hopen_H : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
  have hcont_t : ContinuousAt η₂ v_t :=
    (hreg₂.1 v_t htζ.le).continuousAt (Filter.mem_of_superset (Iio_mem_nhds ht_lt_v₀) fun u hu =>
      (ENNReal.coe_le_coe.2 hu.le).trans hv2.le)
  obtain ⟨ρ_H, hρ_H, hρ_H_sub⟩ := Metric.mem_nhds_iff.1 (hcont_t.preimage_mem_nhds (hopen_H.mem_nhds hη₂_H))
  let v' : ℝ≥0 := min v₀ (v_t + (ρ_H / 2).toNNReal)
  have ht_lt_v' : v_t < v' := lt_min ht_lt_v₀ (by
    rw [← NNReal.coe_lt_coe]; push_cast
    rw [Real.coe_toNNReal _ (half_pos hρ_H).le]; linarith)
  have hv'_le_v₀ : v' ≤ v₀ := min_le_left _ _
  have hv'_lt_ζ₂ : (v' : ℝ≥0∞) < ζ₂ := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hv'_le_v₀) hv2
  have hv'_H : ∀ v ∈ Ioo v_t v', η₂ v ∈ QuantumZipper.H := fun v hv =>
    hρ_H_sub (by
      rw [Metric.mem_ball, NNReal.dist_eq, abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 hv.1))]
      have hle : (v : ℝ) ≤ (v_t : ℝ) + ρ_H / 2 := by
        have := hv.2.le.trans (min_le_right v₀ _)
        rw [← NNReal.coe_le_coe] at this; push_cast at this
        rwa [Real.coe_toNNReal _ (half_pos hρ_H).le] at this
      linarith)
  let t' : ℝ := min (t + ε / 2) (capClock η₂ ζ₂ v')
  have htt' : t < t' :=
    lt_min (by linarith) (capClock_capOfRun hL₂ ⟨ht.1.le, ht.2⟩ ▸
      capClock_strictMonoOn hreg₂ hi₂ hL₂ htζ.le hv'_lt_ζ₂.le ht_lt_v')
  have ht'1 : t' < 1 := (min_le_right _ _).trans_lt ((capClock_lt_one hreg₂ hi₂ hpos₂ hv'_lt_ζ₂.le).2 hv'_lt_ζ₂)
  have ht'_le_v' : capOfRun η₂ ζ₂ hL₂ t' ≤ v' :=
    capOfRun_capClock hreg₂ hi₂ hpos₂ hL₂ hv'_lt_ζ₂ ▸
      (capOfRun_strictMonoOn hL₂).monotoneOn ⟨ht.1.le.trans htt'.le, ht'1⟩
        ⟨(capClock_mem η₂ ζ₂ v').1, (capClock_lt_one hreg₂ hi₂ hpos₂ hv'_lt_ζ₂.le).2 hv'_lt_ζ₂⟩
        (min_le_right _ _)
  have ht'_lt_ζ₂ : (capOfRun η₂ ζ₂ hL₂ t' : ℝ≥0∞) < ζ₂ :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (ht'_le_v'.trans hv'_le_v₀)) hv2
  have ht_lt_t' : v_t < capOfRun η₂ ζ₂ hL₂ t' :=
    capOfRun_strictMonoOn hL₂ ⟨ht.1.le, ht.2⟩ ⟨ht.1.le.trans htt'.le, ht'1⟩ htt'
  have hnot_sub := hno_out v_t (capOfRun η₂ ζ₂ hL₂ t') le_rfl ht_lt_t' ht'_lt_ζ₂.le
  rw [Set.not_subset] at hnot_sub
  obtain ⟨w, ⟨v, hv_Ioo, rfl⟩, hw_not⟩ := hnot_sub
  have hv_pos : 0 < v := lt_of_le_of_lt (zero_le _) hv_Ioo.1
  have hv_lt_ζ₂ : (v : ℝ≥0∞) < ζ₂ := lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hv_Ioo.2) ht'_lt_ζ₂.le
  let q : ℝ := capClock η₂ ζ₂ v
  have hq_Ioo : q ∈ Ioo t (t + ε) :=
    ⟨capClock_capOfRun hL₂ ⟨ht.1.le, ht.2⟩ ▸
        capClock_strictMonoOn hreg₂ hi₂ hL₂ htζ.le hv_lt_ζ₂.le hv_Ioo.1,
     (capClock_capOfRun hL₂ ⟨ht.1.le.trans htt'.le, ht'1⟩ ▸
        capClock_strictMonoOn hreg₂ hi₂ hL₂ hv_lt_ζ₂.le ht'_lt_ζ₂.le hv_Ioo.2).trans_le
       ((min_le_left _ _).trans (by linarith))⟩
  have hη₂v_H : η₂ v ∈ QuantumZipper.H := hv'_H v ⟨hv_Ioo.1, hv_Ioo.2.trans_le ht'_le_v'⟩
  refine ⟨q, hq_Ioo, ?_⟩
  rintro ⟨r, _, hr_eq⟩
  have hbq : (boundaryPassage k β (completedTrace η₂ ζ₂)).pos q = η₂ v :=
    capClock_run hreg₂ hL₂ hv_lt_ζ₂.le
  rw [hbq] at hr_eq
  by_cases hr0 : r < 0
  · have har : (boundaryPassage k α (completedTrace η₁ ζ₁)).pos r = η₁ 0 := by
      change value ((completedTrace η₁ ζ₁).run r) = η₁ 0
      have hrun : (completedTrace η₁ ζ₁).run r = (completedTrace η₁ ζ₁).run 0 := by
        unfold Curve.run; simp [hr0, not_le.2 hr0]
      rw [hrun, completedTrace_val_of_lt hreg₁ hi₁ hpos₁ hL₁ le_rfl zero_lt_one,
        capOfRun_zero hreg₁ hi₁ hpos₁ hL₁]
    rw [har] at hr_eq
    have hs_le0 := (hfc.2.2.2 0 v (hζ₁_top ▸ le_top) hv_lt_ζ₂.le hr_eq).1
    exact not_lt.2 hs_le0 (capOfRun_pos_of_pos hreg₁ hi₁ hpos₁ hL₁ hs)
  · push_neg at hr0
    by_cases hr1 : r < 1
    · have har : (boundaryPassage k α (completedTrace η₁ ζ₁)).pos r = η₁ (capOfRun η₁ ζ₁ hL₁ r) :=
        completedTrace_val_of_lt hreg₁ hi₁ hpos₁ hL₁ hr0 hr1
      rw [har] at hr_eq
      have hle := (hfc.2.2.2 (capOfRun η₁ ζ₁ hL₁ r) v (hζ₁_top ▸ le_top) hv_lt_ζ₂.le hr_eq).1
      exact hw_not ⟨capOfRun η₁ ζ₁ hL₁ r, ⟨hle, hζ₁_top ▸ ENNReal.coe_lt_top⟩, hr_eq⟩
    · have hrun1 : (completedTrace η₁ ζ₁).run r = (completedTrace η₁ ζ₁).run 1 := by
        unfold Curve.run
        by_cases h1 : r = 1
        · subst h1; rfl
        · have hgt : 1 < r := lt_of_le_of_ne (not_lt.1 hr1) (Ne.symm h1)
          simp [not_le.2 hgt, not_lt.2 (zero_le_one.trans hgt.le)]
      have hpole : (completedTrace η₁ ζ₁).run 1 = pole := by
        subst hζ₁_top; exact N5_2.ct_run_one hreg₁
      have har0 : (boundaryPassage k α (completedTrace η₁ ζ₁)).pos r = 0 := by
        change value ((completedTrace η₁ ζ₁).run r) = 0
        rw [hrun1, hpole]; rfl
      rw [har0] at hr_eq
      have him0 : (0 : ℂ).im > 0 := hr_eq ▸ hη₂v_H
      simp at him0

end IGBlueprint.Lib.N27_3
