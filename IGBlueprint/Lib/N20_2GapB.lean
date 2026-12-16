import IGBlueprint.Lib.N20_2Gap

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Lemma force: the localized supermartingale bound

Under `LbHit.LbHyp`, the observable `e^{-ν A} h(X)` (`N20_2.ΦA` on the state `(X - e B, A)`)
stopped when `|B|` or `∫|cot(X/2)|` reaches `n`, when `X` leaves `[ℓ, 2π - ℓ]` or when the
observable reaches `y`, minus its integrated generator, is a martingale (`martingale_MA`).
Markov's inequality gives the bound at a fixed localization (`measure_n_le`). -/

namespace IGBlueprint.Lib.N20_2

open InteractingSLE IGBlueprint.Lib.LbHit

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {κ m e x : ℝ} {X B : ℝ≥0 → Ω → ℝ} {G : Set Ω}

section Defs

open Classical

/-- The localizing level. -/
def phiA (ν ℓ n y : ℝ) (h : ℝ → ℝ) (X B : ℝ≥0 → Ω → ℝ) (G : Set Ω) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ G then max (max (|B t ω| - n) (Ic X t ω - n))
    (max (max (ℓ - X t ω) (X t ω - (2 * π - ℓ)))
      (Real.exp (-(ν * Acl (Lv ℓ) X t ω)) * h (clampI ℓ (X t ω)) - y))
  else -1

/-- The localizing time. -/
def sigA (ν ℓ n y : ℝ) (h : ℝ → ℝ) (X B : ℝ≥0 → Ω → ℝ) (G : Set Ω) (T : ℝ≥0) (ω : Ω) :
    ℝ≥0 :=
  if ω ∈ G then hittingBtwn (phiA ν ℓ n y h X B G) (Ici 0) 0 T ω else 0

/-- The finite-variation state `(X - e B, A)`, frozen off `G`. -/
def ΛA (e x ℓ : ℝ) (X B : ℝ≥0 → Ω → ℝ) (G : Set Ω) (t : ℝ≥0) (ω : Ω) : ℝ × ℝ :=
  if ω ∈ G then (X t ω - e * B t ω, Acl (Lv ℓ) X t ω) else (x, 0)

/-- Its density. -/
def lamA (κ m ℓ : ℝ) (X : ℝ≥0 → Ω → ℝ) (G : Set Ω) (u : ℝ) (ω : Ω) : ℝ × ℝ :=
  if ω ∈ G then (κ * Real.cot (X u.toNNReal ω / 2) - m, clk (Lv ℓ) (X u.toNNReal ω)) else 0

end Defs

/-- The compact set of the localization. -/
def KA (e n T ℓ : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | |p.1.1| ≤ 2 * π + |e| * n ∧ |p.1.2| ≤ Lv ℓ * T ∧ |p.2| ≤ n ∧
    p.1.1 + e * p.2 ∈ Icc ℓ (2 * π - ℓ)}

theorem isCompact_KA (e n T ℓ : ℝ) : IsCompact (KA e n T ℓ) := by
  have hcl : IsClosed (KA e n T ℓ) := by
    have c1 : IsClosed {p : (ℝ × ℝ) × ℝ | |p.1.1| ≤ 2 * π + |e| * n} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have c2 : IsClosed {p : (ℝ × ℝ) × ℝ | |p.1.2| ≤ Lv ℓ * T} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have c3 : IsClosed {p : (ℝ × ℝ) × ℝ | |p.2| ≤ n} := isClosed_le (by fun_prop) (by fun_prop)
    have c4 : IsClosed {p : (ℝ × ℝ) × ℝ | p.1.1 + e * p.2 ∈ Icc ℓ (2 * π - ℓ)} :=
      isClosed_Icc.preimage (by fun_prop)
    exact c1.inter (c2.inter (c3.inter c4))
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  refine (Metric.isBounded_closedBall (x := (0 : (ℝ × ℝ) × ℝ))
    (r := 2 * π + |e| * n + Lv ℓ * T + n)).subset fun p hp => ?_
  obtain ⟨h1, h2, h3, -⟩ := hp
  have a1 := abs_nonneg p.1.1
  have a2 := abs_nonneg p.1.2
  have a3 := abs_nonneg p.2
  rw [Metric.mem_closedBall, dist_zero_right]
  refine norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨?_, ?_⟩, ?_⟩ <;> rw [Real.norm_eq_abs] <;>
    linarith

theorem KA_subset {e n T ℓ : ℝ} (hℓ : 0 < ℓ) :
    KA e n T ℓ ⊆ {p : (ℝ × ℝ) × ℝ | p.1.1 + e * p.2 ∈ Ioo 0 (2 * π)} := fun p hp =>
  ⟨by linarith [hp.2.2.2.1], by linarith [hp.2.2.2.2]⟩

/-- At the hitting time of `[0, ∞)` the level is nonnegative, if it is reached by `T`. -/
theorem nonneg_at_hitting {f : ℝ≥0 → Ω → ℝ} {ω : Ω} (hf : Continuous (f · ω)) {T j : ℝ≥0}
    (hj : j ≤ T) (hfj : 0 ≤ f j ω) : 0 ≤ f (hittingBtwn f (Ici 0) 0 T ω) ω := by
  have hex : ∃ j ∈ Icc (0 : ℝ≥0) T, f j ω ∈ Ici (0 : ℝ) := ⟨j, ⟨zero_le, hj⟩, hfj⟩
  rw [hittingBtwn, if_pos hex]
  have hcl : IsClosed (Icc (0 : ℝ≥0) T ∩ {i | f i ω ∈ Ici (0 : ℝ)}) :=
    isClosed_Icc.inter (isClosed_Ici.preimage hf)
  have hne : (Icc (0 : ℝ≥0) T ∩ {i | f i ω ∈ Ici (0 : ℝ)}).Nonempty := hex.imp fun j hj => hj
  have hbdd : BddBelow (Icc (0 : ℝ≥0) T ∩ {i | f i ω ∈ Ici (0 : ℝ)}) := ⟨0, fun _ _ => zero_le⟩
  exact (hcl.csInf_mem hne hbdd).2

end IGBlueprint.Lib.N20_2

namespace IGBlueprint.Lib.LbHit.LbHyp

open InteractingSLE IGBlueprint.Lib.N20_2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {κ m e x : ℝ} {X B : ℝ≥0 → Ω → ℝ} {G : Set Ω}

variable (hH : LbHyp 𝓗 P κ m e x X B G)
include hH

theorem intervalIntegrable_clk {L : ℝ} (hL : 0 ≤ L) (ω : Ω) (T : ℝ) :
    IntervalIntegrable (fun u : ℝ => clk L (X u.toNNReal ω)) volume 0 T := by
  have hc : Continuous fun u : ℝ => X u.toNNReal ω := (hH.hXc ω).comp continuous_real_toNNReal
  refine (intervalIntegrable_const (c := L)).mono_fun'
    ((measurable_clk L).comp hc.measurable).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  show ‖clk L (X u.toNNReal ω)‖ ≤ L
  rw [Real.norm_eq_abs, abs_of_nonneg (clk_nonneg hL _)]
  exact clk_le _ _

theorem continuous_Acl {L : ℝ} (hL : 0 ≤ L) (ω : Ω) : Continuous (Acl L X · ω) :=
  continuous_prim fun T _ => hH.intervalIntegrable_clk hL ω T

theorem measurable_Acl (L : ℝ) (t : ℝ≥0) : Measurable[𝓗 t] (Acl L X t) := by
  have hp : IsStronglyProgressive 𝓗 X :=
    StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (hH.hXm t).stronglyMeasurable)
      hH.hXc
  have hq : IsStronglyProgressive 𝓗 fun t ω => clk L (X t ω) := fun i =>
    ((measurable_clk L).comp (hp i).measurable).stronglyMeasurable
  exact InteractingSLE.ZhanGT4.A1Asm.measurable_integral_of_progressive hq t

variable {h : ℝ → ℝ}

theorem continuous_phiA (hh : ContinuousOn h (Ioo 0 (2 * π))) {ν ℓ n y : ℝ}
    (hℓ : ℓ ∈ Ioc 0 π) (ω : Ω) : Continuous (phiA ν ℓ n y h X B G · ω) := by
  by_cases hω : ω ∈ G
  · simp only [phiA, if_pos hω]
    have hcl : Continuous fun t : ℝ≥0 => h (clampI ℓ (X t ω)) := by
      refine hh.comp_continuous ((continuous_clampI ℓ).comp (hH.hXc ω)) fun t => ?_
      have := clampI_mem hℓ.2 (X t ω)
      exact ⟨by linarith [hℓ.1, this.1], by linarith [hℓ.1, this.2]⟩
    have hA := hH.continuous_Acl (Lv_nonneg ℓ) ω
    exact (((hH.hBc ω).abs.sub continuous_const).max ((hH.continuous_Ic hω).sub
      continuous_const)).max (((continuous_const.sub (hH.hXc ω)).max ((hH.hXc ω).sub
        continuous_const)).max
      (((Real.continuous_exp.comp ((continuous_const.mul hA).neg)).mul hcl).sub
        continuous_const))
  · simp only [phiA, if_neg hω]
    exact continuous_const

theorem measurable_phiA (hh : ContinuousOn h (Ioo 0 (2 * π))) {ν ℓ n y : ℝ}
    (hℓ : ℓ ∈ Ioc 0 π) (t : ℝ≥0) : Measurable[𝓗 t] (phiA ν ℓ n y h X B G t) := by
  have hGt : MeasurableSet[𝓗 t] G := 𝓗.mono zero_le _ hH.hG
  refine Measurable.ite hGt ?_ measurable_const
  have hcl : Continuous fun z : ℝ => h (clampI ℓ z) := by
    refine hh.comp_continuous (continuous_clampI ℓ) fun z => ?_
    have := clampI_mem hℓ.2 z
    exact ⟨by linarith [hℓ.1, this.1], by linarith [hℓ.1, this.2]⟩
  exact (((continuous_abs.measurable.comp (hH.hB.2.1 t)).sub measurable_const).max
    ((hH.measurable_Ic t).sub measurable_const)).max
    (((measurable_const.sub (hH.hXm t)).max ((hH.hXm t).sub measurable_const)).max
      (((Real.measurable_exp.comp ((measurable_const.mul (hH.measurable_Acl (Lv ℓ) t)).neg)).mul
        (hcl.measurable.comp (hH.hXm t))).sub measurable_const))

theorem isStoppingTime_sigA (hh : ContinuousOn h (Ioo 0 (2 * π))) {ν ℓ n y : ℝ}
    (hℓ : ℓ ∈ Ioc 0 π) (T : ℝ≥0) :
    IsStoppingTime 𝓗 fun ω => (sigA ν ℓ n y h X B G T ω : WithTop ℝ≥0) := by
  have hH' := QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed (𝓕 := 𝓗)
    (U := phiA ν ℓ n y h X B G) (hH.measurable_phiA hh hℓ) (hH.continuous_phiA hh hℓ)
    (isClosed_Ici (a := (0 : ℝ))) T
  intro t
  have hGt : MeasurableSet[𝓗 t] G := 𝓗.mono zero_le _ hH.hG
  have e1 : {ω | (sigA ν ℓ n y h X B G T ω : WithTop ℝ≥0) ≤ t} =
      (G ∩ {ω | ((hittingBtwn (phiA ν ℓ n y h X B G) (Ici 0) 0 T ω : ℝ≥0) :
        WithTop ℝ≥0) ≤ t}) ∪ Gᶜ := by
    ext ω
    by_cases hω : ω ∈ G
    · simp only [sigA, hω, if_true, mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff,
        not_true, or_false, true_and]
    · simp only [sigA, hω, if_false, mem_setOf_eq, mem_union, mem_compl_iff, not_false_eq_true,
        or_true, mem_inter_iff, false_and, iff_true]
      exact WithTop.coe_le_coe.2 zero_le
  rw [e1]
  exact (hGt.inter (hH' t)).union hGt.compl

omit hH in
theorem sigA_le (ν ℓ n y : ℝ) (T : ℝ≥0) (ω : Ω) : sigA ν ℓ n y h X B G T ω ≤ T := by
  unfold sigA
  split_ifs
  · exact hittingBtwn_le _
  · exact zero_le

omit hH in
theorem sigA_zero_of_not {ν ℓ n y : ℝ} {T : ℝ≥0} {ω : Ω} (hω : ω ∉ G) :
    sigA ν ℓ n y h X B G T ω = 0 := by
  simp only [sigA, if_neg hω]

theorem X_zero' {ω : Ω} (hω : ω ∈ G) : X 0 ω = x := by
  have hX0 := hH.heq ω hω 0
  simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero, hH.hB0, mul_zero] at hX0
  exact hX0

theorem phiA_zero {ν ℓ n y : ℝ} (hxℓ : x ∈ Icc ℓ (2 * π - ℓ)) (hy : h x ≤ y) (hn : 0 ≤ n)
    (ω : Ω) : phiA ν ℓ n y h X B G 0 ω ≤ 0 := by
  by_cases hω : ω ∈ G
  · simp only [phiA, if_pos hω, Ic, Acl, NNReal.coe_zero, intervalIntegral.integral_same,
      hH.X_zero' hω, hH.hB0, abs_zero, zero_sub, mul_zero, neg_zero, Real.exp_zero, one_mul,
      clampI_of_mem hxℓ, max_le_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hxℓ.1], by linarith [hxℓ.2]⟩,
      by linarith⟩
  · simp only [phiA, if_neg hω]; norm_num

/-- Before the localizing time everything is in range. -/
theorem phiA_le (hh : ContinuousOn h (Ioo 0 (2 * π))) {ν ℓ n y : ℝ} (hℓ : ℓ ∈ Ioc 0 π)
    (hxℓ : x ∈ Icc ℓ (2 * π - ℓ)) (hy : h x ≤ y) (hn : 0 ≤ n) {T : ℝ≥0} {ω : Ω}
    (hω : ω ∈ G) {t : ℝ≥0} (ht : t ≤ sigA ν ℓ n y h X B G T ω) :
    |B t ω| ≤ n ∧ Ic X t ω ≤ n ∧ X t ω ∈ Icc ℓ (2 * π - ℓ) ∧
      Real.exp (-(ν * Acl (Lv ℓ) X t ω)) * h (X t ω) ≤ y := by
  simp only [sigA, if_pos hω] at ht
  have h1 := ChartIto.le_zero_of_le_hitting (hH.continuous_phiA hh hℓ ω)
    (hH.phiA_zero hxℓ hy hn ω) ht
  simp only [phiA, if_pos hω, max_le_iff] at h1
  have hX : X t ω ∈ Icc ℓ (2 * π - ℓ) := ⟨by linarith [h1.2.1.1], by linarith [h1.2.1.2]⟩
  refine ⟨by linarith [h1.1.1], by linarith [h1.1.2], hX, ?_⟩
  have := h1.2.2
  rw [clampI_of_mem hX] at this
  linarith

/-- The state equation. -/
theorem ΛA_eq {ℓ : ℝ} {ω : Ω} (hω : ω ∈ G) (t : ℝ≥0) :
    ΛA e x ℓ X B G t ω = ΛA e x ℓ X B G 0 ω + ∫ u in (0 : ℝ)..t, lamA κ m ℓ X G u ω := by
  have i1 : IntervalIntegrable (fun u : ℝ => κ * Real.cot (X u.toNNReal ω / 2) - m) volume 0 t :=
    ((hH.intervalIntegrable_cot hω t t.coe_nonneg).const_mul κ).sub intervalIntegrable_const
  have i2 := hH.intervalIntegrable_clk (Lv_nonneg ℓ) ω t
  have hpair : ∫ u in (0 : ℝ)..t, lamA κ m ℓ X G u ω =
      (∫ u in (0 : ℝ)..t, (κ * Real.cot (X u.toNNReal ω / 2) - m),
        ∫ u in (0 : ℝ)..t, clk (Lv ℓ) (X u.toNNReal ω)) := by
    simp only [lamA, if_pos hω, intervalIntegral.integral_of_le t.coe_nonneg]
    rw [integral_pair i1.1 i2.1]
  rw [hpair]
  have et := hH.heq ω hω t
  have e0 := hH.X_zero' hω
  simp only [ΛA, if_pos hω, Acl, NNReal.coe_zero, hH.hB0, mul_zero, sub_zero, e0,
    intervalIntegral.integral_same, Prod.mk_add_mk, zero_add]
  rw [et]
  congr 1
  ring

theorem norm_lamA_le {ℓ : ℝ} {ω : Ω} (u : ℝ) :
    ‖lamA κ m ℓ X G u ω‖ ≤ κ * |Real.cot (X u.toNNReal ω / 2)| + (|m| + Lv ℓ) := by
  have hk := hH.hκ
  have hc := mul_nonneg hk (abs_nonneg (Real.cot (X u.toNNReal ω / 2)))
  have hL := Lv_nonneg ℓ
  by_cases hω : ω ∈ G
  · simp only [lamA, if_pos hω, Prod.norm_def, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · calc |κ * Real.cot (X u.toNNReal ω / 2) - m|
          ≤ |κ * Real.cot (X u.toNNReal ω / 2)| + |m| := abs_sub _ _
        _ = κ * |Real.cot (X u.toNNReal ω / 2)| + |m| := by rw [abs_mul, abs_of_nonneg hk]
        _ ≤ _ := by linarith
    · rw [abs_of_nonneg (clk_nonneg hL _)]
      linarith [clk_le (Lv ℓ) (X u.toNNReal ω), abs_nonneg m]
  · simp only [lamA, if_neg hω, norm_zero]
    linarith [abs_nonneg m]

theorem intervalIntegrable_lamA {ℓ : ℝ} (ω : Ω) (T' : ℝ) (hT' : 0 ≤ T') :
    IntervalIntegrable (lamA κ m ℓ X G · ω) volume 0 T' := by
  by_cases hω : ω ∈ G
  · simp only [lamA, hω, if_true]
    have i1 : IntervalIntegrable (fun u : ℝ => κ * Real.cot (X u.toNNReal ω / 2) - m)
        volume 0 T' :=
      ((hH.intervalIntegrable_cot hω T' hT').const_mul κ).sub intervalIntegrable_const
    have i2 := hH.intervalIntegrable_clk (Lv_nonneg ℓ) ω T'
    exact ⟨i1.1.prodMk i2.1, i1.2.prodMk i2.2⟩
  · simp only [lamA, hω, if_false]
    exact intervalIntegrable_const

end IGBlueprint.Lib.LbHit.LbHyp
