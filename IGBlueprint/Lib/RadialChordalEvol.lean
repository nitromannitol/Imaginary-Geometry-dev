import IGBlueprint.Lib.RadialChordalLaw

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

/-! # The chart of a circle word as an `SLE_q(ρ)` evolution with several marks

Along one path (`WordPath`): the chart of a word with left marks `gL`, right marks `gR`, a pole
force term `c Z`, the natural weight `ρ' = c + Σ ρL + Σ ρR ≠ 0` and an inverse clock `τ`.
Read in the clock, the chart driver and the chart marks form Leo's `Sec2.IsSLEPathUpTo` for the
word `(ρL, ρR)` (`WordPath.isSLEPathUpTo`). This holds as long as every set of marks next to the
driver on one side has total weight `> -2`.
- Each mark alone is a `ClockPath` of weight `0` (`WordPath.cpL`, `cpR`). This gives its
  continuity, side, flow, integrability and null collision set.
- The drift of the driver comes from `RadialChordalLaw.W_clock`; the extra drift vanishes for the
  natural weight.
- The order of the marks comes from `Vh_le_Vh`.

On `Ω` (`WinHypG.isSLEEvolutionUpTo`): under `WinHypG` with the proxy gap of the force sum, the
chart driver and the chart marks in the window clock form `Sec2.IsSLEEvolutionUpTo` up to the
clock at the exit stop. -/

namespace IGBlueprint.Lib.RadialChordalLaw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartIto
  IGBlueprint.Lib.ChartGen IGBlueprint.Lib.ChartInst

/-- The data of a word path in the chart, with an inverse clock. -/
structure WordPath (q ρ' c ε y0 A0 : ℝ) (w F : ℝ → ℝ) (T : ℝ) (τ : ℝ → ℝ) (b : ℝ≥0 → ℝ)
    {nL nR : ℕ} (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (gL : Fin nL → ℝ → ℝ)
    (gR : Fin nR → ℝ → ℝ) : Prop where
  hw : Continuous w
  hε : 0 < ε
  hεπ : ε < π
  hT : 0 ≤ T
  hA0 : 0 < A0
  hρ : ρ' ≠ 0
  natural : ρ' = c + ∑ i, ρL i + ∑ i, ρR i
  force : ∀ r ∈ Icc 0 T, F r = c * Zp ε y0 w r + ∑ i, ρL i * kg (gL i) r +
    ∑ i, ρR i * kg (gR i) r
  gapL : ∀ i, GapOn w (gL i) T
  gapR : ∀ i, GapOn w (gR i) T
  inside : Inside ε y0 w T
  sideL : ∀ i, Real.sin (bb ε y0 w (gL i) 0) < 0
  sideR : ∀ i, 0 < Real.sin (bb ε y0 w (gR i) 0)
  ordL : ∀ r ∈ Icc 0 T, Antitone fun i => gL i r
  ordR : ∀ r ∈ Icc 0 T, Monotone fun i => gR i r
  inv : IsInvClock A0 ε y0 w T τ
  cont : ContinuousOn τ (Icc 0 (up A0 ε y0 w T))
  drive : ∀ s : ℝ≥0, (s : ℝ) ≤ up A0 ε y0 w T →
    Real.sqrt q * b s = Wh A0 ε y0 w (τ s) - Rp ρ' ε y0 A0 w (gArt ρ' F) (τ s)

/-- The driving path of a single mark of weight `0`. -/
def bOne (ε y0 A0 : ℝ) (w g τ : ℝ → ℝ) (s : ℝ≥0) : ℝ :=
  Wh A0 ε y0 w (τ s) - Rp 0 ε y0 A0 w g (τ s)

/-- Prefix sums of the weights on one side: every set of marks next to the driver has total
weight `> -2`. -/
def PrefixOK {n : ℕ} (ρs : Fin n → ℝ) : Prop :=
  ∀ S : Finset (Fin n), IsLowerSet (S : Set (Fin n)) → -2 < ∑ i ∈ S, ρs i

namespace WordPath

variable {q ρ' c ε y0 A0 T : ℝ} {w F τ : ℝ → ℝ} {b : ℝ≥0 → ℝ} {nL nR : ℕ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {gL : Fin nL → ℝ → ℝ} {gR : Fin nR → ℝ → ℝ}

variable (h : WordPath q ρ' c ε y0 A0 w F T τ b ρL ρR gL gR)
include h

/-- One mark alone, as a `ClockPath` of weight `0`. -/
theorem clockPath_of {g : ℝ → ℝ} (hG : GapOn w g T) (h0 : Real.sin (bb ε y0 w g 0) ≠ 0) :
    ClockPath 1 0 ε y0 A0 w g T τ (bOne ε y0 A0 w g τ) where
  hw := h.hw
  hε := h.hε
  hεπ := h.hεπ
  hT := h.hT
  hA0 := h.hA0
  gap := hG
  inside := h.inside
  sin0 := h0
  inv := h.inv
  cont := h.cont
  drive := fun s _ => by simp [bOne]

theorem cpL (i : Fin nL) : ClockPath 1 0 ε y0 A0 w (gL i) T τ (bOne ε y0 A0 w (gL i) τ) :=
  h.clockPath_of (h.gapL i) (h.sideL i).ne

theorem cpR (i : Fin nR) : ClockPath 1 0 ε y0 A0 w (gR i) T τ (bOne ε y0 A0 w (gR i) τ) :=
  h.clockPath_of (h.gapR i) (h.sideR i).ne'

theorem tau_zero : τ 0 = 0 := by
  have e := h.inv.up_eq h.hw h.hε h.hεπ h.hA0 (x := 0) ⟨le_rfl, h.hT⟩
  rwa [up_zero] at e

theorem mem_of_lt {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ENNReal.ofReal (up A0 ε y0 w T)) :
    (t : ℝ) ≤ up A0 ε y0 w T := (lt_of_coe_lt_ofReal ht).le

theorem tau_mem {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ENNReal.ofReal (up A0 ε y0 w T)) :
    τ t ∈ Icc 0 T := (h.inv t ⟨t.coe_nonneg, h.mem_of_lt ht⟩).1

theorem continuousOn_clock {G : ℝ → ℝ} (hG : ContinuousOn G (Icc 0 T)) :
    ContinuousOn (fun t : ℝ≥0 => G (τ t))
      {t : ℝ≥0 | (t : ℝ≥0∞) < ENNReal.ofReal (up A0 ε y0 w T)} := by
  have hsub : MapsTo (fun t : ℝ≥0 => (t : ℝ))
      {t : ℝ≥0 | (t : ℝ≥0∞) < ENNReal.ofReal (up A0 ε y0 w T)} (Icc 0 (up A0 ε y0 w T)) :=
    fun t ht => ⟨t.coe_nonneg, h.mem_of_lt ht⟩
  exact (hG.comp h.cont fun v hv => (h.inv v hv).1).comp NNReal.continuous_coe.continuousOn hsub

theorem continuousOn_Wh : ContinuousOn (Wh A0 ε y0 w) (Icc 0 T) :=
  ((continuousOn_Ap h.hw h.hε h.hεπ h.hT).mul (continuousOn_Zp h.hw h.hε h.hεπ h.hT)).add
    fun r hr => (hasDerivWithinAt_Cp h.hw h.hε h.hεπ h.hT hr).continuousWithinAt

theorem gap_sub_le {g₁ g₂ : ℝ → ℝ} (h₁ : GapOn w g₁ T) (h₂ : GapOn w g₂ T) (r : ℝ) :
    g₂ r - g₁ r ≤ 2 * π := by
  linarith [(h₁.range r).1, (h₂.range r).2]

/-- The force sum over all marks, as a sum over `Fin nL ⊕ Fin nR`. -/
theorem force' : ∀ r ∈ Icc 0 T, F r = c * Zp ε y0 w r +
    ∑ j : Fin nL ⊕ Fin nR, Sum.elim ρL ρR j * kg (Sum.elim gL gR j) r := fun r hr => by
  rw [h.force r hr, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

theorem w_eq' {s : ℝ≥0} (hs : (s : ℝ) ≤ up A0 ε y0 w T) :
    Wh A0 ε y0 w (τ s) = Real.sqrt q * b s +
      (∑ i, ∫ v in (0 : ℝ)..s, ρL i / (Wh A0 ε y0 w (τ v) - Vh A0 ε y0 w (gL i) (τ v))) +
      (∑ i, ∫ v in (0 : ℝ)..s, ρR i / (Wh A0 ε y0 w (τ v) - Vh A0 ε y0 w (gR i) (τ v))) := by
  have hW := W_clock (ρs := Sum.elim ρL ρR) (gs := Sum.elim gL gR) (c := c) h.hw h.hε h.hεπ
    h.hT h.hA0 h.hρ h.force' (fun j => by cases j <;> simp [h.gapL, h.gapR]) h.inside
    (fun j => by cases j with
      | inl i => exact (h.sideL i).ne
      | inr i => exact (h.sideR i).ne') h.inv h.drive hs
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hW
  simp only [Sum.elim_inl, Sum.elim_inr] at hW
  have hz : ρ' - c - (∑ i, ρL i + ∑ i, ρR i) = 0 := by linarith [h.natural]
  rw [hW, hz]
  ring

theorem not_threshold {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ENNReal.ofReal (up A0 ε y0 w T))
    (hpL : PrefixOK ρL) (hpR : PrefixOK ρR) :
    ¬ ForceWord.ThresholdCondition ρL ρR (Wh A0 ε y0 w (τ t))
      (fun i => Vh A0 ε y0 w (gL i) (τ t)) (fun i => Vh A0 ε y0 w (gR i) (τ t)) := by
  have hm := h.tau_mem ht
  unfold ForceWord.ThresholdCondition
  rw [not_or, not_le, not_le]
  constructor
  · refine hpL _ fun i j hji hi => ?_
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_setOf_eq] at hi ⊢
    have h1 := Vh_le_Vh (A0 := A0) (g₁ := gL i) (g₂ := gL j) h.hA0
      (mul_pos_of_neg_of_neg (sin_bb_neg h.hw h.hε h.hεπ h.hT (h.gapL i) h.inside (h.sideL i) hm)
        (sin_bb_neg h.hw h.hε h.hεπ h.hT (h.gapL j) h.inside (h.sideL j) hm))
      (h.ordL _ hm hji) (gap_sub_le h (h.gapL i) (h.gapL j) _)
    have h2 := (h.cpL j).Vh_le_Wh (h.sideL j) hm
    linarith
  · refine hpR _ fun i j hji hi => ?_
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_setOf_eq] at hi ⊢
    have h1 := Vh_le_Vh (A0 := A0) (g₁ := gR j) (g₂ := gR i) h.hA0
      (mul_pos (sin_bb_pos h.hw h.hε h.hεπ h.hT (h.gapR j) h.inside (h.sideR j) hm)
        (sin_bb_pos h.hw h.hε h.hεπ h.hT (h.gapR i) h.inside (h.sideR i) hm))
      (h.ordR _ hm hji) (gap_sub_le h (h.gapR j) (h.gapR i) _)
    have h2 := (h.cpR j).Wh_le_Vh (h.sideR j) hm
    linarith

/-- **A word path in the chart is an `SLE_q(ρ)` path of the word.** -/
theorem isSLEPathUpTo (hpL : PrefixOK ρL) (hpR : PrefixOK ρR) :
    Sec2.IsSLEPathUpTo q (fun i => Vh A0 ε y0 w (gL i) 0) (fun i => Vh A0 ε y0 w (gR i) 0) ρL ρR
      (fun t => Wh A0 ε y0 w (τ t)) (fun i t => Vh A0 ε y0 w (gL i) (τ t))
      (fun i t => Vh A0 ε y0 w (gR i) (τ t)) b (ENNReal.ofReal (up A0 ε y0 w T)) where
  w_zero := by simp [h.tau_zero, Wh_zero]
  vL_zero := fun i => by simp [h.tau_zero]
  vR_zero := fun i => by simp [h.tau_zero]
  continuousOn_w := h.continuousOn_clock h.continuousOn_Wh
  continuousOn_vL := fun i => h.continuousOn_clock (h.cpL i).continuousOn_Vh
  continuousOn_vR := fun i => h.continuousOn_clock (h.cpR i).continuousOn_Vh
  antitone_vL := fun ht i j hij => by
    have hm := h.tau_mem ht
    exact Vh_le_Vh h.hA0
      (mul_pos_of_neg_of_neg (sin_bb_neg h.hw h.hε h.hεπ h.hT (h.gapL j) h.inside (h.sideL j) hm)
        (sin_bb_neg h.hw h.hε h.hεπ h.hT (h.gapL i) h.inside (h.sideL i) hm))
      (h.ordL _ hm hij) (gap_sub_le h (h.gapL j) (h.gapL i) _)
  vL_le_w := fun ht i => (h.cpL i).Vh_le_Wh (h.sideL i) (h.tau_mem ht)
  w_le_vR := fun ht i => (h.cpR i).Wh_le_Vh (h.sideR i) (h.tau_mem ht)
  monotone_vR := fun ht i j hij => by
    have hm := h.tau_mem ht
    exact Vh_le_Vh h.hA0
      (mul_pos (sin_bb_pos h.hw h.hε h.hεπ h.hT (h.gapR i) h.inside (h.sideR i) hm)
        (sin_bb_pos h.hw h.hε h.hεπ h.hT (h.gapR j) h.inside (h.sideR j) hm))
      (h.ordR _ hm hij) (gap_sub_le h (h.gapR i) (h.gapR j) _)
  integrable_gapL := fun {t} ht i => intervalIntegrable_toNNReal
    (F := fun r => (Wh A0 ε y0 w (τ r) - Vh A0 ε y0 w (gL i) (τ r))⁻¹) t.coe_nonneg
    ((h.cpL i).integrable_gap (h.mem_of_lt ht))
  integrable_gapR := fun {t} ht i => intervalIntegrable_toNNReal
    (F := fun r => (Wh A0 ε y0 w (τ r) - Vh A0 ε y0 w (gR i) (τ r))⁻¹) t.coe_nonneg
    ((h.cpR i).integrable_gap (h.mem_of_lt ht))
  w_eq := fun {t} ht => by
    have e1 : ∀ i, ∫ s in (0 : ℝ)..t,
        ρL i / (Wh A0 ε y0 w (τ (s.toNNReal : ℝ)) - Vh A0 ε y0 w (gL i) (τ (s.toNNReal : ℝ))) =
        ∫ s in (0 : ℝ)..t, ρL i / (Wh A0 ε y0 w (τ s) - Vh A0 ε y0 w (gL i) (τ s)) := fun i =>
      integral_toNNReal (F := fun r => ρL i / (Wh A0 ε y0 w (τ r) - Vh A0 ε y0 w (gL i) (τ r)))
        t.coe_nonneg
    have e2 : ∀ i, ∫ s in (0 : ℝ)..t,
        ρR i / (Wh A0 ε y0 w (τ (s.toNNReal : ℝ)) - Vh A0 ε y0 w (gR i) (τ (s.toNNReal : ℝ))) =
        ∫ s in (0 : ℝ)..t, ρR i / (Wh A0 ε y0 w (τ s) - Vh A0 ε y0 w (gR i) (τ s)) := fun i =>
      integral_toNNReal (F := fun r => ρR i / (Wh A0 ε y0 w (τ r) - Vh A0 ε y0 w (gR i) (τ r)))
        t.coe_nonneg
    beta_reduce
    simp only [e1, e2]
    exact h.w_eq' (h.mem_of_lt ht)
  vL_eq := fun {t} ht i => by
    rw [integral_toNNReal (F := fun r => 2 / (Vh A0 ε y0 w (gL i) (τ r) - Wh A0 ε y0 w (τ r)))
      t.coe_nonneg]
    exact (h.cpL i).V_eq (h.mem_of_lt ht)
  vR_eq := fun {t} ht i => by
    rw [integral_toNNReal (F := fun r => 2 / (Vh A0 ε y0 w (gR i) (τ r) - Wh A0 ε y0 w (τ r)))
      t.coe_nonneg]
    exact (h.cpR i).V_eq (h.mem_of_lt ht)
  volume_collisionL := fun i =>
    measure_mono_null (h.cpL i).collision_sub (h.cpL i).volume_collision
  volume_collisionR := fun i =>
    measure_mono_null (h.cpR i).collision_sub (h.cpR i).volume_collision
  not_threshold := fun ht => h.not_threshold ht hpL hpR

end WordPath

/-! ### On `Ω` -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A chart mark in the window clock, for a mark gap process `gm`. -/
def VEm (q ρ : ℝ) (p : Prm) (cap : ℝ≥0) (a0 : Ω → ℝ) (w g βt : ℝ≥0 → Ω → ℝ) (G : Set Ω)
    (gm : ℝ≥0 → Ω → ℝ) (v : ℝ≥0) (ω : Ω) : ℝ :=
  Vh (a0 ω) p.ε (ChartProc.y0 p w ω) (rp w ω) (rp gm ω) (tauW q ρ p cap a0 w g βt G v ω)

namespace WinHypG

variable {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0}
  {a0 : Ω → ℝ} {w g β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω}

variable (h : WinHypG 𝓗 P q μ ρ p cap a0 w g β βt m G)
include h

theorem invClock_eq (v : ℝ≥0) (ω : Ω) :
    ZhanGT4.invClock (clkW q ρ p cap a0 w g βt G) v ω = tauW q ρ p cap a0 w g βt G v ω :=
  (ZhanGT4.invClock_eq_coe h.continuous_clkW h.clkW_zero (cL_pos h.hm) h.clkW_lb v ω).1

theorem tauW_lt_iff {ω : Ω} (hω : ω ∈ G) (v : ℝ≥0) :
    tauW q ρ p cap a0 w g βt G v ω < S2 p w G cap ω ↔ (v : ℝ) < ut p a0 w (S2 p w G cap ω) ω := by
  rw [← h.clkW_S2 hω, ← (h.clkW_strictMono ω).lt_iff_lt, h.clkW_tauW]

/-- Values of continuous adapted processes at the inverse clock are measurable in the
time-changed filtration. -/
theorem measurable_at_tau {Y : ℝ≥0 → Ω → ℝ} (hYc : ∀ ω, Continuous (Y · ω))
    (hYm : ∀ t, Measurable[𝓗 t] (Y t)) (v : ℝ≥0) :
    Measurable[Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono v]
      fun ω => Y (tauW q ρ p cap a0 w g βt G v ω) ω := by
  have e : ZhanGT4.invClock (clkW q ρ p cap a0 w g βt G) v =
      fun ω => ((tauW q ρ p cap a0 w g βt G v ω : ℝ≥0) : WithTop ℝ≥0) :=
    funext fun ω => h.invClock_eq v ω
  have hT : IsStoppingTime 𝓗 fun ω => ((tauW q ρ p cap a0 w g βt G v ω : ℝ≥0) : WithTop ℝ≥0) :=
    e ▸ h.isStoppingTime_invClk v
  have hm := (Sec6.Prop65.stronglyMeasurable_comp_stoppingTime hYc hYm hT).measurable
  refine hm.mono ?_ le_rfl
  intro s hs
  rw [Zhan.Retarget.timeChangeFilt_apply, IsStoppingTime.measurableSet]
  rw [IsStoppingTime.measurableSet] at hs
  simp only [e]
  exact hs

theorem measurableSet_G_tc (v : ℝ≥0) :
    MeasurableSet[Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono v] G := by
  rw [Zhan.Retarget.timeChangeFilt_apply, IsStoppingTime.measurableSet]
  refine ⟨(le_iSup (fun t => (𝓗 t : MeasurableSpace Ω)) 0) G h.hG, fun i => ?_⟩
  exact (𝓗.mono (bot_le : (0 : ℝ≥0) ≤ i) _ h.hG).inter (h.isStoppingTime_invClk v i)

theorem measurableSet_lt_τE (v : ℝ≥0) :
    MeasurableSet[Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono v]
      {ω | (v : ℝ≥0∞) < τE p cap a0 w G ω} := by
  have hS := IsStoppingTime.measurableSet_stopping_time_le h.isStoppingTime_S2
    (h.isStoppingTime_invClk v)
  have e : {ω | (v : ℝ≥0∞) < τE p cap a0 w G ω} =
      G ∩ {ω | ((S2 p w G cap ω : ℝ≥0) : WithTop ℝ≥0) ≤
        ZhanGT4.invClock (clkW q ρ p cap a0 w g βt G) v ω}ᶜ := by
    ext ω
    simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff, h.invClock_eq, WithTop.coe_le_coe,
      not_le]
    by_cases hω : ω ∈ G
    · simp only [τE, hω, if_true, true_and]
      rw [h.tauW_lt_iff hω, ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top]
      simp
    · simp [τE, hω]
  rw [e]
  exact (h.measurableSet_G_tc v).inter hS.compl

theorem adaptedBefore_of {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ v, Measurable[Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono v]
      (X v)) :
    AdaptedBefore (Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono)
      (τE p cap a0 w G) X := fun v A hA =>
  (h.measurableSet_lt_τE v).inter (hX v hA)

theorem measurable_WE (v : ℝ≥0) :
    Measurable[Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono v]
      (WE q ρ p cap a0 w g βt G v) := by
  have hA := h.measurable_at_tau (continuous_At h.hwc h.hε h.hεπ) h.measurable_A v
  have hZ := h.measurable_at_tau (continuous_Zt h.hwc h.hε h.hεπ)
    (measurable_Zt h.hwm h.hwc h.hε h.hεπ) v
  have hC := h.measurable_at_tau (continuous_Ct h.hwc h.hε h.hεπ)
    (measurable_Ct h.hwm h.hwc h.ha h.hε h.hεπ) v
  exact (hA.mul hZ).add hC

theorem measurable_VEm {gm : ℝ≥0 → Ω → ℝ} (hgm : StronglyAdapted 𝓗 gm)
    (hgc : ∀ ω, Continuous (gm · ω)) (v : ℝ≥0) :
    Measurable[Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono v]
      (VEm q ρ p cap a0 w g βt G gm v) := by
  have hA := h.measurable_at_tau (continuous_At h.hwc h.hε h.hεπ) h.measurable_A v
  have hY := h.measurable_at_tau (continuous_Yt h.hwc h.hε h.hεπ)
    (measurable_Yt h.hwm h.hwc h.hε h.hεπ) v
  have hg := h.measurable_at_tau hgc (fun t => (hgm t).measurable) v
  have hC := h.measurable_at_tau (continuous_Ct h.hwc h.hε h.hεπ)
    (measurable_Ct h.hwm h.hwc h.ha h.hε h.hεπ) v
  have e : VEm q ρ p cap a0 w g βt G gm v = fun ω =>
      At p a0 w (tauW q ρ p cap a0 w g βt G v ω) ω *
        Real.cot ((Yt p w (tauW q ρ p cap a0 w g βt G v ω) ω -
          gm (tauW q ρ p cap a0 w g βt G v ω) ω) / 2) +
      Ct p a0 w (tauW q ρ p cap a0 w g βt G v ω) ω := by
    funext ω
    simp only [VEm, Vh, bb, At, Ct, Yt, rp, Real.toNNReal_coe]
  rw [e]
  exact (hA.mul (measurable_cot.comp ((hY.sub hg).div_const 2))).add hC

omit h in
theorem τE_of_mem {ω : Ω} (hω : ω ∈ G) :
    τE p cap a0 w G ω =
      ENNReal.ofReal (up (a0 ω) p.ε (ChartProc.y0 p w ω) (rp w ω) (S2 p w G cap ω)) := by
  simp only [τE, hω, if_true]; rfl

end WinHypG

/-- **The chart of a circle word is an `SLE_q(ρ)` evolution of the word** in the window clock, up
to the clock at the exit stop. Assumptions:
- `WinHypG` for the proxy gap of the force sum `Fp` with the natural weight `ρ'`;
- on the time-0 event: the force sum is `c Z + Σ ρL cot(gL/2) + Σ ρR cot(gR/2)`, the gaps solve
  the gap equation, the sides are fixed, the gaps are ordered, and the chart marks start at
  `xL`, `xR`;
- the prefix sums of the weights next to the driver are `> -2`. -/
theorem WinHypG.isSLEEvolutionUpTo {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {q μ ρ' c : ℝ}
    {p : Prm} {cap : ℝ≥0} {a0 : Ω → ℝ} {w Fp β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω}
    {nL nR : ℕ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    (h : WinHypG 𝓗 P q μ ρ' p cap a0 w (gArtP ρ' Fp) β βt m G) (hρ : ρ' ≠ 0)
    (hnat : ρ' = c + ∑ i, ρL i + ∑ i, ρR i) (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (gL : Fin nL → ℝ≥0 → Ω → ℝ) (gR : Fin nR → ℝ≥0 → Ω → ℝ)
    (hgLm : ∀ i, StronglyAdapted 𝓗 (gL i)) (hgLc : ∀ i ω, Continuous (gL i · ω))
    (hgRm : ∀ i, StronglyAdapted 𝓗 (gR i)) (hgRc : ∀ i ω, Continuous (gR i · ω))
    (hforce : ∀ ω ∈ G, ∀ r ∈ Icc 0 (S2 p w G cap ω : ℝ), rp Fp ω r =
      c * Zp p.ε (ChartProc.y0 p w ω) (rp w ω) r + ∑ i, ρL i * kg (rp (gL i) ω) r +
        ∑ i, ρR i * kg (rp (gR i) ω) r)
    (hgapL : ∀ ω ∈ G, ∀ i, GapOn (rp w ω) (rp (gL i) ω) (S2 p w G cap ω))
    (hgapR : ∀ ω ∈ G, ∀ i, GapOn (rp w ω) (rp (gR i) ω) (S2 p w G cap ω))
    (hsideL : ∀ ω ∈ G, ∀ i, Real.sin (bb p.ε (ChartProc.y0 p w ω) (rp w ω) (rp (gL i) ω) 0) < 0)
    (hsideR : ∀ ω ∈ G, ∀ i, 0 < Real.sin (bb p.ε (ChartProc.y0 p w ω) (rp w ω) (rp (gR i) ω) 0))
    (hordL : ∀ ω ∈ G, ∀ r ∈ Icc 0 (S2 p w G cap ω : ℝ), Antitone fun i => rp (gL i) ω r)
    (hordR : ∀ ω ∈ G, ∀ r ∈ Icc 0 (S2 p w G cap ω : ℝ), Monotone fun i => rp (gR i) ω r)
    {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    (hxL : ∀ ω ∈ G, ∀ i, Vh (a0 ω) p.ε (ChartProc.y0 p w ω) (rp w ω) (rp (gL i) ω) 0 = xL i)
    (hxR : ∀ ω ∈ G, ∀ i, Vh (a0 ω) p.ε (ChartProc.y0 p w ω) (rp w ω) (rp (gR i) ω) 0 = xR i)
    (hpL : PrefixOK ρL) (hpR : PrefixOK ρR) :
    Sec2.IsSLEEvolutionUpTo q xL xR ρL ρR P
      (Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono)
      (WE q ρ' p cap a0 w (gArtP ρ' Fp) βt G)
      (fun i => VEm q ρ' p cap a0 w (gArtP ρ' Fp) βt G (gL i))
      (fun i => VEm q ρ' p cap a0 w (gArtP ρ' Fp) βt G (gR i))
      (BE q ρ' p cap a0 w (gArtP ρ' Fp) βt G) (τE p cap a0 w G) where
  brownian := h.isFilteredBrownianReal_XW
  adapted_W := h.adaptedBefore_of h.measurable_WE
  adapted_VL := fun i => h.adaptedBefore_of (h.measurable_VEm (hgLm i) (hgLc i))
  adapted_VR := fun i => h.adaptedBefore_of (h.measurable_VEm (hgRm i) (hgRc i))
  ae_path := by
    filter_upwards [hPG] with ω hω
    have hwp : WordPath q ρ' c p.ε (ChartProc.y0 p w ω) (a0 ω) (rp w ω) (rp Fp ω)
        (S2 p w G cap ω) (fun v => (tauW q ρ' p cap a0 w (gArtP ρ' Fp) βt G v.toNNReal ω : ℝ))
        (fun s => BE q ρ' p cap a0 w (gArtP ρ' Fp) βt G s ω) ρL ρR
        (fun i => rp (gL i) ω) (fun i => rp (gR i) ω) :=
      { hw := continuous_rp h.hwc ω,
        hε := h.hε,
        hεπ := h.hεπ,
        hT := (S2 p w G cap ω).coe_nonneg,
        hA0 := h.a0_pos hω,
        hρ := hρ,
        natural := hnat,
        force := hforce ω hω,
        gapL := hgapL ω hω,
        gapR := hgapR ω hω,
        inside := h.inside hω,
        sideL := hsideL ω hω,
        sideR := hsideR ω hω,
        ordL := hordL ω hω,
        ordR := hordR ω hω,
        inv := h.inv hω,
        cont := (NNReal.continuous_coe.comp
          ((h.continuous_tauW ω).comp continuous_real_toNNReal)).continuousOn,
        drive := fun s hs => by
          simpa only [Real.toNNReal_coe, rp_gArtP] using h.drive hω s hs }
    have hpath := hwp.isSLEPathUpTo hpL hpR
    have eL : (fun i => Vh (a0 ω) p.ε (ChartProc.y0 p w ω) (rp w ω) (rp (gL i) ω) 0) = xL :=
      funext (hxL ω hω)
    have eR : (fun i => Vh (a0 ω) p.ε (ChartProc.y0 p w ω) (rp w ω) (rp (gR i) ω) 0) = xR :=
      funext (hxR ω hω)
    rw [eL, eR, ← WinHypG.τE_of_mem hω] at hpath
    simp only [Real.toNNReal_coe] at hpath
    exact hpath

end IGBlueprint.Lib.RadialChordalLaw
