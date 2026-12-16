import IGBlueprint.Lib.NmGen
import IGBlueprint.Lib.ChartItoB
import IGBlueprint.Lib.ChartInstA
import IGBlueprint.Lib.GapEst

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-! # The regularized `q = 2`, `ρ = 0` gap rarely reaches the level `ε`

For the regularized gap `X = gProc 1 (2μ) ε √2 x B` (the gap equation with `q = 2`, `ρ = 0`, the
drift clamped at `[ε, 2π - ε]`), stopped when `X` leaves `(ε, 2π - ε)` or `|B|` reaches `n`, the
observable `-log sin(X/2) - (μ² + 1/4) t` is a supermartingale (`NmGen.itoGen_nmΦ_le`, Leo's
`Ito.martingale_itoLocalized`). Markov's inequality gives
`-log sin(ε/2) · P(X leaves (ε, 2π - ε) before T, |B| < n on [0, T]) ≤ -log sin(x/2) + (μ² + 1/4) T`
(`measure_exit_le`). -/

namespace IGBlueprint.Lib.NmHit

open InteractingSLE IGBlueprint.Lib.NmGen IGBlueprint.Lib.GapPath IGBlueprint.Lib.GapEst

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

/-- The regularized gap with `q = 2`, `ρ = 0`. -/
abbrev Xr (μ ε x : ℝ) (B : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := gProc 1 (2 * μ) ε (Real.sqrt 2) x B

/-- The finite-variation state `(X - √2 B, t)`. -/
abbrev Λn (μ ε x : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ × ℝ :=
  (Xr μ ε x B t ω - Real.sqrt 2 * B t ω, (t : ℝ))

/-- Its density. -/
abbrev lamN (μ ε x : ℝ) (B : ℝ≥0 → Ω → ℝ) (s : ℝ) (ω : Ω) : ℝ × ℝ :=
  (gDrift 1 (2 * μ) ε (Xr μ ε x B s.toNNReal ω), 1)

/-- The exit level: nonpositive exactly when `X ∈ [ε, 2π - ε]` and `|B| ≤ n`. -/
def exL (μ ε x : ℝ) (B : ℝ≥0 → Ω → ℝ) (n : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  max (max (ε - Xr μ ε x B t ω) (Xr μ ε x B t ω - (2 * π - ε))) (|B t ω| - n)

/-- The exit time, capped at `T`. -/
def sg (μ ε x : ℝ) (B : ℝ≥0 → Ω → ℝ) (n : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  hittingBtwn (exL μ ε x B n) (Ici 0) 0 T ω

/-- The compact set of the localization. -/
def Kc (ε n T : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | |p.1.1| ≤ 2 * π + Real.sqrt 2 * n ∧ |p.1.2| ≤ T ∧ |p.2| ≤ n ∧
    p.1.1 + Real.sqrt 2 * p.2 ∈ Icc ε (2 * π - ε)}

theorem isCompact_Kc (ε n T : ℝ) (hn : 0 ≤ n) (hT : 0 ≤ T) : IsCompact (Kc ε n T) := by
  have hcl : IsClosed (Kc ε n T) := by
    have c1 : IsClosed {p : (ℝ × ℝ) × ℝ | |p.1.1| ≤ 2 * π + Real.sqrt 2 * n} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have c2 : IsClosed {p : (ℝ × ℝ) × ℝ | |p.1.2| ≤ T} := isClosed_le (by fun_prop) (by fun_prop)
    have c3 : IsClosed {p : (ℝ × ℝ) × ℝ | |p.2| ≤ n} := isClosed_le (by fun_prop) (by fun_prop)
    have c4 : IsClosed {p : (ℝ × ℝ) × ℝ | p.1.1 + Real.sqrt 2 * p.2 ∈ Icc ε (2 * π - ε)} :=
      isClosed_Icc.preimage (by fun_prop)
    exact c1.inter (c2.inter (c3.inter c4))
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  refine (Metric.isBounded_closedBall (x := (0 : (ℝ × ℝ) × ℝ))
    (r := 2 * π + Real.sqrt 2 * n + T + n)).subset fun p hp => ?_
  obtain ⟨h1, h2, h3, -⟩ := hp
  have hs := Real.sqrt_nonneg 2
  have hpi := Real.pi_pos
  have hsn : 0 ≤ Real.sqrt 2 * n := mul_nonneg hs hn
  rw [Metric.mem_closedBall, dist_zero_right]
  refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨?_, ?_⟩, ?_⟩ <;> rw [Real.norm_eq_abs] <;>
    linarith

theorem Kc_subset {ε : ℝ} (hε : 0 < ε) (n T : ℝ) : Kc ε n T ⊆ nmRegion := fun p hp => by
  have h := hp.2.2.2
  have h1 : 0 < (p.1.1 + Real.sqrt 2 * p.2) / 2 := by linarith [h.1]
  have h2 : (p.1.1 + Real.sqrt 2 * p.2) / 2 < π := by linarith [h.2]
  exact Real.sin_pos_of_pos_of_lt_pi h1 h2

variable {μ ε x : ℝ}

theorem continuous_Xr (hBc : ∀ ω, Continuous (B · ω)) (hε : 0 < ε) (hεπ : ε < π) (ω : Ω) :
    Continuous (Xr μ ε x B · ω) :=
  continuous_gProc hBc zero_le_one hε hεπ ω

theorem continuous_exL (hBc : ∀ ω, Continuous (B · ω)) (hε : 0 < ε) (hεπ : ε < π) (n : ℝ)
    (ω : Ω) : Continuous (exL μ ε x B n · ω) := by
  have hX := continuous_Xr (μ := μ) (x := x) hBc hε hεπ ω
  exact ((continuous_const.sub hX).max (hX.sub continuous_const)).max
    ((hBc ω).abs.sub continuous_const)

theorem measurable_exL (hBm : ∀ t, Measurable[𝓗 t] (B t)) (hBc : ∀ ω, Continuous (B · ω))
    (hε : 0 < ε) (hεπ : ε < π) (n : ℝ) (t : ℝ≥0) : Measurable[𝓗 t] (exL μ ε x B n t) := by
  have hX : Measurable[𝓗 t] (Xr μ ε x B t) :=
    gProc_measurable 𝓗 hBm hBc zero_le_one hε hεπ t
  exact ((measurable_const.sub hX).max (hX.sub measurable_const)).max
    ((continuous_abs.measurable.comp (hBm t)).sub measurable_const)

theorem isStoppingTime_sg (hBm : ∀ t, Measurable[𝓗 t] (B t)) (hBc : ∀ ω, Continuous (B · ω))
    (hε : 0 < ε) (hεπ : ε < π) (n : ℝ) (T : ℝ≥0) :
    IsStoppingTime 𝓗 fun ω => (sg μ ε x B n T ω : WithTop ℝ≥0) :=
  QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed (𝓕 := 𝓗)
    (U := exL μ ε x B n) (measurable_exL hBm hBc hε hεπ n) (continuous_exL hBc hε hεπ n)
    (isClosed_Ici (a := (0 : ℝ))) T

theorem sg_le (n : ℝ) (T : ℝ≥0) (ω : Ω) : sg μ ε x B n T ω ≤ T := hittingBtwn_le _

theorem exL_nonpos_iff {n : ℝ} {t : ℝ≥0} {ω : Ω} :
    exL μ ε x B n t ω ≤ 0 ↔ Xr μ ε x B t ω ∈ Icc ε (2 * π - ε) ∧ |B t ω| ≤ n := by
  simp only [exL, max_le_iff, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- Before the exit time, `X ∈ [ε, 2π - ε]` and `|B| ≤ n`. -/
theorem mem_of_le_sg (hBc : ∀ ω, Continuous (B · ω)) (hε : 0 < ε) (hεπ : ε < π) {n : ℝ}
    {T : ℝ≥0} {ω : Ω} (h0 : exL μ ε x B n 0 ω ≤ 0) {t : ℝ≥0} (ht : t ≤ sg μ ε x B n T ω) :
    Xr μ ε x B t ω ∈ Icc ε (2 * π - ε) ∧ |B t ω| ≤ n :=
  exL_nonpos_iff.1 (ChartIto.le_zero_of_le_hitting (continuous_exL hBc hε hεπ n ω) h0 ht)

theorem Xr_eq (hBc : ∀ ω, Continuous (B · ω)) (hε : 0 < ε) (hεπ : ε < π) (ω : Ω) (t : ℝ≥0) :
    Xr μ ε x B t ω - Real.sqrt 2 * B t ω =
      x + ∫ r in (0 : ℝ)..t, gDrift 1 (2 * μ) ε (Xr μ ε x B r.toNNReal ω) := by
  have h := gProc_integralEq (a := 1) (m := 2 * μ) (e := Real.sqrt 2) (x := x) hBc zero_le_one
    hε hεπ ω t
  rw [smul_eq_mul] at h
  show gProc 1 (2 * μ) ε (Real.sqrt 2) x B t ω - Real.sqrt 2 * B t ω = _
  rw [h]
  ring

theorem Λn_eq (hBc : ∀ ω, Continuous (B · ω)) (hε : 0 < ε) (hεπ : ε < π) (ω : Ω) (t : ℝ≥0) :
    Λn μ ε x B t ω = Λn μ ε x B 0 ω + ∫ s in (0 : ℝ)..t, lamN μ ε x B s ω := by
  have hc := continuous_gDrift_gProc (a := 1) (m := 2 * μ) (e := Real.sqrt 2) (x := x) hBc
    zero_le_one hε hεπ ω
  have i1 : IntervalIntegrable (fun s : ℝ => gDrift 1 (2 * μ) ε (Xr μ ε x B s.toNNReal ω))
    volume 0 t := hc.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 t := intervalIntegrable_const
  have hpair : ∫ s in (0 : ℝ)..t, lamN μ ε x B s ω =
      (∫ s in (0 : ℝ)..t, gDrift 1 (2 * μ) ε (Xr μ ε x B s.toNNReal ω),
        ∫ _ in (0 : ℝ)..t, (1 : ℝ)) := by
    simp only [lamN, intervalIntegral.integral_of_le t.coe_nonneg]
    rw [integral_pair i1.1 i2.1]
  rw [hpair]
  have e0 := Xr_eq (μ := μ) (x := x) hBc hε hεπ ω 0
  have et := Xr_eq (μ := μ) (x := x) hBc hε hεπ ω t
  simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at e0
  refine Prod.ext ?_ ?_
  · simp only [Λn, Prod.fst_add]
    rw [e0, et]
  · simp only [Λn, Prod.snd_add, NNReal.coe_zero, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one, zero_add]

theorem norm_lamN_le (hε : 0 < ε) (hεπ : ε < π) (s : ℝ) (ω : Ω) :
    ‖lamN μ ε x B s ω‖ ≤ dB 1 (2 * μ) ε + 1 := by
  have h := norm_gDrift_le (m := 2 * μ) zero_le_one hε hεπ (Xr μ ε x B s.toNNReal ω)
  have h0 := norm_nonneg (gDrift 1 (2 * μ) ε (Xr μ ε x B s.toNNReal ω))
  rw [Prod.norm_def]
  refine max_le (by linarith) ?_
  rw [norm_one]
  linarith

/-- The stopped observable minus its integrated generator. -/
def Mn (μ ε x : ℝ) (B : ℝ≥0 → Ω → ℝ) (n : ℝ) (T : ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  nmΦ (μ ^ 2 + 1 / 4) (Λn μ ε x B (min t (sg μ ε x B n T ω)) ω,
      B (min t (sg μ ε x B n T ω)) ω) -
    ∫ s in (0 : ℝ)..(min t (sg μ ε x B n T ω) : ℝ≥0),
      Ito.itoGen (nmΦ (μ ^ 2 + 1 / 4)) (Λn μ ε x B s.toNNReal ω, B s.toNNReal ω)
        (lamN μ ε x B s ω)

/-- **The localized supermartingale identity.** -/
theorem martingale_nm (hB : IsFilteredBrownianReal 𝓗 B P) (hBc : ∀ ω, Continuous (B · ω))
    (hε : 0 < ε) (hεπ : ε < π) {n : ℝ} (hn : 0 ≤ n) (T : ℝ≥0)
    (h0 : ∀ ω, exL μ ε x B n 0 ω ≤ 0) :
    Martingale (Mn μ ε x B n T) 𝓗 P := by
  have hBm : ∀ t, Measurable[𝓗 t] (B t) := fun t => hB.2.1 t
  have hσ := isStoppingTime_sg (μ := μ) (x := x) hBm hBc hε hεπ n T
  have hΛm : ∀ t, Measurable[𝓗 t] (Λn μ ε x B t) := fun t =>
    ((gProc_measurable 𝓗 hBm hBc zero_le_one hε hεπ t).sub
      (measurable_const.mul (hBm t))).prodMk measurable_const
  have hΛc : ∀ ω, Continuous (Λn μ ε x B · ω) := fun ω =>
    ((continuous_Xr hBc hε hεπ ω).sub (continuous_const.mul (hBc ω))).prodMk
      NNReal.continuous_coe
  have hlc : ∀ ω, Continuous (lamN μ ε x B · ω) := fun ω =>
    (continuous_gDrift_gProc hBc zero_le_one hε hεπ ω).prodMk continuous_const
  refine Ito.martingale_itoLocalized (E := ℝ × ℝ) hB hBc isOpen_nmRegion
    (contDiffOn_nmΦ (μ ^ 2 + 1 / 4)) (isCompact_Kc ε n T hn T.coe_nonneg)
    (Kc_subset hε n T) hσ (Λ := Λn μ ε x B) (lam := lamN μ ε x B)
    (Kb := (dB 1 (2 * μ) ε + 1) * T)
    (fun t => ChartIto.measurable_stopped hΛm hΛc hσ t)
    (fun ω => (hlc ω).intervalIntegrable _ _)
    (fun ω t _ => Λn_eq hBc hε hεπ ω t) (fun ω => ?_) (fun ω t ht => ?_)
  · have hσT := sg_le (μ := μ) (ε := ε) (x := x) (B := B) n T ω
    have hb := intervalIntegral.integral_mono_on (sg μ ε x B n T ω).coe_nonneg
      ((hlc ω).norm.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := dB 1 (2 * μ) ε + 1))
      (fun s _ => norm_lamN_le hε hεπ s ω)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hb
    have hd : 0 ≤ dB 1 (2 * μ) ε + 1 := le_trans (norm_nonneg _) (norm_lamN_le (μ := μ)
      (x := x) (B := B) hε hεπ 0 ω)
    have : ((sg μ ε x B n T ω : ℝ≥0) : ℝ) ≤ T := hσT
    nlinarith
  · obtain ⟨hX, hBn⟩ := mem_of_le_sg hBc hε hεπ (h0 ω) ht
    have hσT := sg_le (μ := μ) (ε := ε) (x := x) (B := B) n T ω
    have htT : (t : ℝ) ≤ T := le_trans (NNReal.coe_le_coe.2 ht) hσT
    have hs := Real.sqrt_nonneg 2
    have hb := abs_le.1 hBn
    refine ⟨?_, ?_, hBn, ?_⟩
    · rw [abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hb.1 hs,
        mul_le_mul_of_nonneg_left hb.2 hs, hX.1, hX.2, Real.pi_pos]
    · rw [abs_of_nonneg t.coe_nonneg]; exact htT
    · show Xr μ ε x B t ω - Real.sqrt 2 * B t ω + Real.sqrt 2 * B t ω ∈ Icc ε (2 * π - ε)
      rw [sub_add_cancel]; exact hX

theorem Xr_zero (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) (hε : 0 < ε)
    (hεπ : ε < π) (ω : Ω) : Xr μ ε x B 0 ω = x := by
  have h := Xr_eq (μ := μ) (x := x) hBc hε hεπ ω 0
  simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero, hB0, mul_zero,
    sub_zero] at h
  exact h

theorem Mn_zero (hB0 : ∀ ω, B 0 ω = 0) (hX0 : ∀ ω, Xr μ ε x B 0 ω = x) (n : ℝ) (T : ℝ≥0)
    (ω : Ω) : Mn μ ε x B n T 0 ω = -Real.log (Real.sin (x / 2)) := by
  have hm : min 0 (sg μ ε x B n T ω) = 0 := min_eq_left zero_le
  simp only [Mn, hm, NNReal.coe_zero, intervalIntegral.integral_same,
    sub_zero, nmΦ, Λn, hX0, hB0, mul_zero, add_zero]

/-- `-log sin` is nonnegative where `sin` is positive. -/
theorem neg_log_sin_nonneg {y : ℝ} (hy : 0 < Real.sin y) : 0 ≤ -Real.log (Real.sin y) :=
  neg_nonneg.2 (Real.log_nonpos hy.le (Real.sin_le_one y))

/-- **The observable at the exit time bounds the martingale at `T` from below.** -/
theorem Mn_ge (hBc : ∀ ω, Continuous (B · ω)) (hε : 0 < ε) (hεπ : ε < π) {n : ℝ} {T : ℝ≥0}
    {ω : Ω} (h0 : exL μ ε x B n 0 ω ≤ 0) :
    -Real.log (Real.sin (Xr μ ε x B (sg μ ε x B n T ω) ω / 2)) -
      (μ ^ 2 + 1 / 4) * (sg μ ε x B n T ω : ℝ) ≤ Mn μ ε x B n T T ω := by
  set σ := sg μ ε x B n T ω with hσ
  have hσT : σ ≤ T := sg_le n T ω
  have hI : ∫ s in (0 : ℝ)..(σ : ℝ), Ito.itoGen (nmΦ (μ ^ 2 + 1 / 4))
      (Λn μ ε x B s.toNNReal ω, B s.toNNReal ω) (lamN μ ε x B s ω) ≤ 0 := by
    rw [intervalIntegral.integral_of_le σ.coe_nonneg]
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsσ : s.toNNReal ≤ σ := Real.toNNReal_le_iff_le_coe.2 hs.2
    obtain ⟨hX, -⟩ := mem_of_le_sg hBc hε hεπ h0 hsσ
    have e : Xr μ ε x B s.toNNReal ω - Real.sqrt 2 * B s.toNNReal ω +
        Real.sqrt 2 * B s.toNNReal ω = Xr μ ε x B s.toNNReal ω := sub_add_cancel _ _
    have hsin : 0 < Real.sin ((Xr μ ε x B s.toNNReal ω - Real.sqrt 2 * B s.toNNReal ω +
        Real.sqrt 2 * B s.toNNReal ω) / 2) := by
      rw [e]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hX.1]) (by linarith [hX.2])
    have h := itoGen_nmΦ_le μ (τ := ((s.toNNReal : ℝ≥0) : ℝ)) hsin
    rw [e] at h
    show Ito.itoGen (nmΦ (μ ^ 2 + 1 / 4)) (Λn μ ε x B s.toNNReal ω, B s.toNNReal ω)
      (gDrift 1 (2 * μ) ε (Xr μ ε x B s.toNNReal ω), 1) ≤ 0
    rw [gDrift_of_mem hX, one_mul]
    exact h
  have hm : min T σ = σ := min_eq_right hσT
  simp only [Mn, ← hσ, hm]
  have e2 : nmΦ (μ ^ 2 + 1 / 4) (Λn μ ε x B σ ω, B σ ω) =
      -Real.log (Real.sin (Xr μ ε x B σ ω / 2)) - (μ ^ 2 + 1 / 4) * (σ : ℝ) := by
    simp only [nmΦ, Λn, sub_add_cancel]
  rw [e2]
  linarith

/-- **The exit estimate.** -/
theorem measure_exit_le [IsProbabilityMeasure P] (hB : IsFilteredBrownianReal 𝓗 B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω = 0) (hε : 0 < ε) (hεπ : ε < π)
    (hx : x ∈ Icc ε (2 * π - ε)) {n : ℝ} (hn : 0 ≤ n) (T : ℝ≥0) :
    -Real.log (Real.sin (ε / 2)) *
      P.real {ω | (∃ t ≤ T, Xr μ ε x B t ω ∉ Ioo ε (2 * π - ε)) ∧ ∀ t ≤ T, |B t ω| < n} ≤
    -Real.log (Real.sin (x / 2)) + (μ ^ 2 + 1 / 4) * T := by
  have hK : 0 ≤ μ ^ 2 + 1 / 4 := by positivity
  have hX0 := Xr_zero (μ := μ) (x := x) hBc hB0 hε hεπ
  have h0 : ∀ ω, exL μ ε x B n 0 ω ≤ 0 := fun ω =>
    exL_nonpos_iff.2 ⟨by rw [hX0]; exact hx, by rw [hB0, abs_zero]; exact hn⟩
  have hM := martingale_nm (μ := μ) hB hBc hε hεπ hn T h0
  have hint := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
  simp only [setIntegral_univ] at hint
  have e0 : (fun ω => Mn μ ε x B n T 0 ω) = fun _ => -Real.log (Real.sin (x / 2)) :=
    funext fun ω => Mn_zero hB0 hX0 n T ω
  rw [e0, integral_const, probReal_univ, one_smul] at hint
  set g : Ω → ℝ := fun ω => Mn μ ε x B n T T ω + (μ ^ 2 + 1 / 4) * T with hg
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => by
    have h := Mn_ge (T := T) hBc hε hεπ (h0 ω)
    obtain ⟨hX, -⟩ := mem_of_le_sg (T := T) hBc hε hεπ (h0 ω) le_rfl
    have hs : 0 < Real.sin (Xr μ ε x B (sg μ ε x B n T ω) ω / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hX.1]) (by linarith [hX.2])
    have hl := neg_log_sin_nonneg hs
    have hσT : ((sg μ ε x B n T ω : ℝ≥0) : ℝ) ≤ T := sg_le n T ω
    have := mul_le_mul_of_nonneg_left hσT hK
    simp only [hg]
    linarith
  have hgi : Integrable g P := (hM.integrable T).add (integrable_const _)
  have hgint : ∫ ω, g ω ∂P = -Real.log (Real.sin (x / 2)) + (μ ^ 2 + 1 / 4) * T := by
    simp only [hg]
    rw [integral_add (hM.integrable T) (integrable_const _), integral_const, probReal_univ,
      one_smul, ← hint]
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hg0) hgi
    (-Real.log (Real.sin (ε / 2)))
  rw [hgint] at hmk
  have hsε : 0 < Real.sin (ε / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hL := neg_log_sin_nonneg hsε
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _)) hL) hmk
  rintro ω ⟨⟨t, htT, hout⟩, hBn⟩
  simp only [mem_setOf_eq]
  set σ := sg μ ε x B n T ω with hσ
  have hσT : σ ≤ T := sg_le n T ω
  have hex : ∃ j ∈ Icc (0 : ℝ≥0) T, exL μ ε x B n j ω ∈ Ici (0 : ℝ) := by
    refine ⟨t, ⟨zero_le, htT⟩, ?_⟩
    simp only [mem_Ioo, not_and_or, not_lt] at hout
    simp only [mem_Ici, exL]
    rcases hout with h | h
    · exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hmem := ChartInst.hitting_mem_of_continuous (continuous_exL hBc hε hεπ n ω) hex
  have hmem' : 0 ≤ exL μ ε x B n σ ω := hmem
  obtain ⟨hX, -⟩ := mem_of_le_sg (T := T) hBc hε hεπ (h0 ω) le_rfl
  have hBσ := hBn σ hσT
  have hXb : Xr μ ε x B σ ω ≤ ε ∨ 2 * π - ε ≤ Xr μ ε x B σ ω := by
    by_contra hc
    push_neg at hc
    have : exL μ ε x B n σ ω < 0 := by
      simp only [exL, max_lt_iff]
      exact ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩, by linarith⟩
    linarith
  have hsin : Real.sin (Xr μ ε x B σ ω / 2) = Real.sin (ε / 2) := by
    rcases hXb with h | h
    · rw [le_antisymm h hX.1]
    · rw [le_antisymm hX.2 h, show (2 * π - ε) / 2 = π - ε / 2 by ring, Real.sin_pi_sub]
  have h := Mn_ge (T := T) hBc hε hεπ (h0 ω)
  rw [← hσ, hsin] at h
  have := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hσT) hK
  simp only [hg]
  linarith

end IGBlueprint.Lib.NmHit
