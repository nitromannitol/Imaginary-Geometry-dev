import IGBlueprint.Lib.N1_1Life
import IGBlueprint.Lib.N1_1SGap
import IGBlueprint.Lib.N1_1Det

/-!
# Node 1.1, step 5b: the s-clock gap read in physical time

On a curve with a good s-clock (`ClockOK`), the inverse s-clock `sInvT` has derivative `X²` at
every positive s-time, where `X = VE − WE` is the gap. Hence the physical time
`∫₀ˢ (x e^Y)²` of the log-gap `Y` is `sInvT s` itself (`physT_logGap`). So at the inverse `τ t`
of the physical time, `x e^{Y(τ t)} = VE t − WE t`. With `gap_of_sclock`, this gives the gap
equation of `GapData` in physical time on curves without explosion (`gap_phys`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

section Clock

variable {E : Set Curve} {x : ℝ} {c : Curve}

/-- The density `1/X²` as a real function. -/
def hDen (E : Set Curve) (x : ℝ) (c : Curve) (t : ℝ) : ℝ := (gapR E x c t ^ 2)⁻¹

theorem measurable_hDen (E : Set Curve) (x : ℝ) (c : Curve) : Measurable (hDen E x c) :=
  ((continuous_gapR E x c).measurable.pow_const 2).inv

theorem continuousAt_hDen {t : ℝ} (ht : gapR E x c t ≠ 0) : ContinuousAt (hDen E x c) t :=
  ((continuous_gapR E x c).continuousAt.pow 2).inv₀ (pow_ne_zero 2 ht)

/-- Every finite s-time is reached at a finite capacity time. -/
theorem exists_reach (hC : ClockOK E x c) (σ : ℝ≥0) : ∃ T, 0 ≤ T ∧ (σ : ℝ≥0∞) ≤ sT E x c T := by
  obtain ⟨u, hu, hσu⟩ := (hC.2 σ ENNReal.coe_ne_top).1
  refine ⟨max (capClock (cf c) (u / (1 - u))) 0, le_max_right _ _, ?_⟩
  rw [sclk_eq_sT E x c hu.2] at hσu
  exact hσu.trans (sT_mono E x c (le_max_left _ _))

theorem continuous_sInvT (hC : ClockOK E x c) : Continuous fun σ : ℝ≥0 => sInvT E x c σ :=
  continuous_clockInv (sT_mono E x c) (fun _ _ h0 h12 hfin => sT_lt h0 h12 hfin) (exists_reach hC)

theorem sInvT_zero : sInvT E x c 0 = 0 := by
  unfold sInvT
  have e : {T : ℝ | 0 ≤ T ∧ (0 : ℝ≥0∞) ≤ sT E x c T} = Ici 0 := by
    ext T; simp only [mem_setOf_eq, zero_le, and_true, mem_Ici]
  rw [e, csInf_Ici]

theorem sT_zero : sT E x c 0 = 0 := by
  unfold sT
  rw [Ico_self, Measure.restrict_empty, lintegral_zero_measure]

/-- On a stretch where the gap is positive, the s-clock is `∫ 1/X²`. -/
theorem sT_eq_add_integral {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T)
    (hpos : ∀ t ∈ Icc a T, 0 < gapR E x c t) :
    sT E x c T = sT E x c a + ENNReal.ofReal (∫ t in a..T, hDen E x c t) := by
  rw [sT_add ha haT]
  congr 1
  have hcont : ContinuousOn (hDen E x c) (Icc a T) := fun t ht =>
    (continuousAt_hDen (hpos t ht).ne').continuousWithinAt
  rw [intervalIntegral.integral_of_le haT, ← integral_Ico_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal ((hcont.integrableOn_Icc).mono_set Ico_subset_Icc_self)
      (Eventually.of_forall fun t => inv_nonneg.2 (sq_nonneg _))]
  refine setLIntegral_congr_fun measurableSet_Ico fun t ht => ?_
  rw [hDen, ENNReal.ofReal_inv_of_pos (pow_pos (hpos t (Ico_subset_Icc_self ht)) 2)]
  rfl

/-- A positive gap stays positive on a neighbourhood. -/
theorem exists_pos_nhd {T₀ : ℝ} (h : 0 < gapR E x c T₀) :
    ∃ δ > 0, ∀ t ∈ Icc (T₀ - δ) (T₀ + δ), 0 < gapR E x c t := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    (isOpen_lt continuous_const (continuous_gapR E x c)) T₀ h
  refine ⟨δ / 2, half_pos hδ, fun t ht => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

/-- **The s-clock at its first passage is the level.** -/
theorem sT_sInvT (hC : ClockOK E x c) (σ : ℝ≥0) : sT E x c (sInvT E x c σ) = σ := by
  set T₀ := sInvT E x c σ with hT₀
  set S := {T : ℝ | 0 ≤ T ∧ (σ : ℝ≥0∞) ≤ sT E x c T} with hS
  have hne : S.Nonempty := exists_reach hC σ
  have hbdd : BddBelow S := ⟨0, fun T hT => hT.1⟩
  have hT0 : 0 ≤ T₀ := sInvT_nonneg E x c σ
  obtain ⟨δ, hδ, hpos⟩ := exists_pos_nhd (hC.2 σ ENNReal.coe_ne_top).2
  set a := max (T₀ - δ) 0 with ha
  set b := T₀ + δ with hb
  have ha0 : 0 ≤ a := le_max_right _ _
  have haT : a ≤ T₀ := max_le (by linarith) hT0
  have hab : Icc a b ⊆ Icc (T₀ - δ) (T₀ + δ) := Icc_subset_Icc (le_max_left _ _) le_rfl
  -- `sT a ≤ σ`
  have hsa : sT E x c a ≤ σ := by
    rcases eq_or_lt_of_le haT with h | h
    · have hz : a = 0 := by
        rcases le_total (T₀ - δ) 0 with h' | h'
        · rw [ha]; exact max_eq_right h'
        · exfalso; rw [ha, max_eq_left h'] at h; linarith
      rw [hz, sT_zero]; exact zero_le
    · by_contra hlt
      push Not at hlt
      exact absurd (csInf_le hbdd ⟨ha0, hlt.le⟩) (not_le.2 h)
  have hfa : sT E x c a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hsa
  -- the real form on `[a, b]`
  set ψ : ℝ → ℝ := fun T => (sT E x c a).toReal + ∫ t in a..T, hDen E x c t with hψ
  have hrep : ∀ T ∈ Icc a b, sT E x c T = ENNReal.ofReal (ψ T) := fun T hT => by
    have hint : 0 ≤ ∫ t in a..T, hDen E x c t :=
      intervalIntegral.integral_nonneg hT.1 fun t _ => inv_nonneg.2 (sq_nonneg _)
    rw [sT_eq_add_integral ha0 hT.1 fun t ht => hpos t (hab ⟨ht.1, ht.2.trans hT.2⟩), hψ,
      ENNReal.ofReal_add ENNReal.toReal_nonneg hint, ENNReal.ofReal_toReal hfa]
  have hψ0 : ∀ T ∈ Icc a b, 0 ≤ ψ T := fun T hT =>
    add_nonneg ENNReal.toReal_nonneg
      (intervalIntegral.integral_nonneg hT.1 fun t _ => inv_nonneg.2 (sq_nonneg _))
  have hcont : ContinuousOn ψ (Icc a b) := by
    have hc : ContinuousOn (hDen E x c) (Icc a b) := fun t ht =>
      (continuousAt_hDen (hpos t (hab ht)).ne').continuousWithinAt
    refine continuousOn_const.add ?_
    have := intervalIntegral.continuousOn_primitive_interval (a := a) (b := b)
      (μ := volume) (f := hDen E x c) (by rw [uIcc_of_le (by linarith)]; exact hc.integrableOn_Icc)
    rwa [uIcc_of_le (by linarith : a ≤ b)] at this
  have hab' : a < b := by linarith
  have hT₀mem : T₀ ∈ Icc a b := ⟨haT, by linarith⟩
  -- `ψ T₀ ≥ σ` from the right
  have hge : (σ : ℝ) ≤ ψ T₀ := by
    have hlim : Tendsto ψ (𝓝[Ioo T₀ b] T₀) (𝓝 (ψ T₀)) :=
      ((hcont T₀ hT₀mem).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc haT le_rfl))).tendsto
    have : (𝓝[Ioo T₀ b] T₀).NeBot := left_nhdsWithin_Ioo_neBot (by linarith)
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    obtain ⟨T', hT'S, hT'T⟩ := exists_lt_of_csInf_lt hne hT.1
    have h1 : (σ : ℝ≥0∞) ≤ sT E x c T := hT'S.2.trans (sT_mono E x c hT'T.le)
    rw [hrep T ⟨haT.trans hT.1.le, hT.2.le⟩] at h1
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.coe_toReal, ENNReal.toReal_ofReal (hψ0 T ⟨haT.trans hT.1.le, hT.2.le⟩)] at h2
  -- `ψ T₀ ≤ σ`
  have hle : ψ T₀ ≤ σ := by
    rcases eq_or_lt_of_le haT with h | h
    · have : ψ T₀ = (sT E x c a).toReal := by
        rw [hψ]; simp only; rw [← h, intervalIntegral.integral_same, add_zero]
      rw [this]
      have := ENNReal.toReal_mono ENNReal.coe_ne_top hsa
      rwa [ENNReal.coe_toReal] at this
    · have hlim : Tendsto ψ (𝓝[Ioo a T₀] T₀) (𝓝 (ψ T₀)) :=
        ((hcont T₀ hT₀mem).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl
          (by linarith)))).tendsto
      have : (𝓝[Ioo a T₀] T₀).NeBot := right_nhdsWithin_Ioo_neBot h
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with T hT
      have hTS : T ∉ S := fun hTS => absurd (csInf_le hbdd hTS) (not_le.2 hT.2)
      have h1 : sT E x c T < σ := by
        by_contra hlt
        push Not at hlt
        exact hTS ⟨ha0.trans hT.1.le, hlt⟩
      rw [hrep T ⟨hT.1.le, by linarith [hT.2]⟩] at h1
      have h2 := (ENNReal.ofReal_lt_iff_lt_toReal (hψ0 T ⟨hT.1.le, by linarith [hT.2]⟩)
        ENNReal.coe_ne_top).1 h1
      rw [ENNReal.coe_toReal] at h2
      exact h2.le
  rw [hrep T₀ hT₀mem, le_antisymm hle hge, ENNReal.ofReal_coe_nnreal]

/-- The inverse s-clock as a function of real s-time. -/
def invR (E : Set Curve) (x : ℝ) (c : Curve) (u : ℝ) : ℝ := sInvT E x c (u.toNNReal : ℝ≥0∞)

theorem continuous_invR (hC : ClockOK E x c) : Continuous (invR E x c) :=
  (continuous_sInvT hC).comp continuous_real_toNNReal

theorem gap_invR_pos (hC : ClockOK E x c) (u : ℝ) : 0 < gapR E x c (invR E x c u) :=
  (hC.2 _ ENNReal.coe_ne_top).2

theorem invR_zero : invR E x c 0 = 0 := by
  rw [invR, Real.toNNReal_zero, ENNReal.coe_zero, sInvT_zero]

/-- **The inverse s-clock has derivative `X²`** at every positive s-time. -/
theorem hasDerivAt_invR (hC : ClockOK E x c) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    HasDerivAt (invR E x c) (gapR E x c (invR E x c u₀) ^ 2) u₀ := by
  set T₀ := invR E x c u₀ with hT₀
  set S := {T : ℝ | 0 ≤ T ∧ ((u₀.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ sT E x c T} with hS
  have hbdd : BddBelow S := ⟨0, fun T hT => hT.1⟩
  have hT0pos : 0 < T₀ := by
    rcases eq_or_lt_of_le (sInvT_nonneg E x c (u₀.toNNReal : ℝ≥0∞)) with h | h
    · exfalso
      have e := sT_sInvT hC u₀.toNNReal
      rw [← h, sT_zero] at e
      have : (u₀.toNNReal : ℝ≥0∞) ≠ 0 := by
        rw [ENNReal.coe_ne_zero, ne_eq, Real.toNNReal_eq_zero, not_le]; exact hu₀
      exact this e.symm
    · exact h
  obtain ⟨δ, hδ, hpos⟩ := exists_pos_nhd (gap_invR_pos hC u₀)
  set δ' := min δ (T₀ / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (half_pos hT0pos)
  have hδ'1 : δ' ≤ δ := min_le_left _ _
  have hδ'2 : δ' ≤ T₀ / 2 := min_le_right _ _
  set a := T₀ - δ' with ha
  set b := T₀ + δ' with hb
  have ha0 : 0 ≤ a := by linarith
  have hab : Icc a b ⊆ Icc (T₀ - δ) (T₀ + δ) := Icc_subset_Icc (by linarith) (by linarith)
  have hfa : sT E x c a ≠ ⊤ := by
    have : sT E x c a < (u₀.toNNReal : ℝ≥0∞) := by
      by_contra hle
      push Not at hle
      have := csInf_le hbdd ⟨ha0, hle⟩
      change T₀ ≤ a at this
      linarith
    exact ne_top_of_lt this
  have hc : ContinuousOn (hDen E x c) (Icc a b) := fun t ht =>
    (continuousAt_hDen (hpos t (hab ht)).ne').continuousWithinAt
  have hd : HasDerivAt (fun T => (sT E x c a).toReal + ∫ t in a..T, hDen E x c t)
      (hDen E x c T₀) T₀ :=
    (intervalIntegral.integral_hasDerivAt_right
      ((hc.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith))
      (measurable_hDen E x c).stronglyMeasurable.stronglyMeasurableAtFilter
      (continuousAt_hDen (gap_invR_pos hC u₀).ne')).const_add _
  have hfd : HasDerivAt (fun T => (sT E x c T).toReal) (hDen E x c T₀) T₀ := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (show a < T₀ by linarith) (show T₀ < b by linarith)] with T hT
    have hint : 0 ≤ ∫ t in a..T, hDen E x c t :=
      intervalIntegral.integral_nonneg hT.1 fun t _ => inv_nonneg.2 (sq_nonneg _)
    rw [sT_eq_add_integral ha0 hT.1 fun t ht => hpos t (hab ⟨ht.1, ht.2.trans hT.2⟩),
      ENNReal.toReal_add hfa ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hint]
  have hlinv : ∀ᶠ u in 𝓝 u₀, (sT E x c (invR E x c u)).toReal = u := by
    filter_upwards [lt_mem_nhds hu₀] with u hu
    rw [invR, sT_sInvT hC, ENNReal.coe_toReal, Real.coe_toNNReal _ hu.le]
  have hne : hDen E x c T₀ ≠ 0 := inv_ne_zero (pow_ne_zero 2 (gap_invR_pos hC u₀).ne')
  have := HasDerivAt.of_local_left_inverse (continuous_invR hC).continuousAt hfd hne hlinv
  rwa [hDen, inv_inv] at this

/-- **The physical time of the inverse s-clock**: `∫₀ˢ X(sInvT u)² du = sInvT s`. -/
theorem integral_gap_invR (hC : ClockOK E x c) {s : ℝ} (hs : 0 ≤ s) :
    ∫ u in (0 : ℝ)..s, gapR E x c (invR E x c u) ^ 2 = invR E x c s := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs (continuous_invR hC).continuousOn
    (fun u hu => hasDerivAt_invR hC hu.1)
    ((((continuous_gapR E x c).comp (continuous_invR hC)).pow 2).intervalIntegrable _ _),
    invR_zero, sub_zero]

/-- The log-gap reads the gap at the inverse s-clock. -/
theorem mul_exp_logGap (hx : 0 < x) (hC : ClockOK E x c) (u : ℝ) :
    x * Real.exp (logGap E x c (u.toNNReal : ℝ≥0∞)) = gapR E x c (invR E x c u) := by
  have hg := gap_invR_pos hC u
  unfold logGap
  change x * Real.exp (Real.log (|gapR E x c (invR E x c u)| / x)) = _
  rw [Real.exp_log (div_pos (abs_pos.2 hg.ne') hx), abs_of_pos hg]
  change x * (gapR E x c (invR E x c u) / x) = _
  field_simp

/-- **The physical time of the log-gap is the inverse s-clock.** -/
theorem physT_logGap (hx : 0 < x) (hC : ClockOK E x c) {s : ℝ} (hs : 0 ≤ s) :
    physT (fun u => x * Real.exp (logGap E x c (u.toNNReal : ℝ≥0∞))) s = invR E x c s := by
  unfold physT
  simp only [mul_exp_logGap hx hC]
  exact integral_gap_invR hC hs

/-- `sInvT` passes every capacity time when the s-clock does not explode. -/
theorem le_invR (hC : ClockOK E x c) {T : ℝ} (hT : 0 ≤ T) (hfin : sT E x c T ≠ ⊤) {u : ℝ}
    (hu : (sT E x c T).toReal ≤ u) : T ≤ invR E x c u := by
  unfold invR sInvT
  refine le_csInf (exists_reach hC u.toNNReal) fun T' hT' => ?_
  by_contra hlt
  push Not at hlt
  have h1 := sT_lt hT'.1 hlt (ne_top_of_le_ne_top hfin (sT_mono E x c hlt.le))
  have h2 : (u.toNNReal : ℝ≥0∞) ≥ sT E x c T := by
    rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal]
    exact ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal hu)
  exact lt_irrefl _ (lt_of_le_of_lt hT'.2 (lt_of_lt_of_le h1 h2))

end Clock

/-! ### The gap equation in physical time -/

section Gap

variable {E E' : Set Curve} {x : ℝ}

theorem sGap_procY_mem {c : Curve} (hc : c ∈ E') :
    sGap (procY E E' x) x c = fun u => x * Real.exp (logGap E x c (u.toNNReal : ℝ≥0∞)) := by
  funext u
  simp only [sGap, procY, indicator_of_mem hc]

theorem sGap_procY_not {c : Curve} (hc : c ∉ E') : sGap (procY E E' x) x c = fun _ => x := by
  funext u
  simp only [sGap, procY, indicator_of_notMem hc, Real.exp_zero, mul_one]

/-- On a curve with a good s-clock the physical time is the inverse s-clock. -/
theorem coe_sTphys_mem (hx : 0 < x) {c : Curve} (hc : c ∈ E') (hC : ClockOK E x c) (s : ℝ≥0) :
    (sTphys (procY E E' x) x s c : ℝ) = invR E x c s := by
  rw [coe_sT, sGap_procY_mem hc]
  exact physT_logGap hx hC s.2

theorem coe_sTphys_not {c : Curve} (hc : c ∉ E') (s : ℝ≥0) :
    (sTphys (procY E E' x) x s c : ℝ) = x ^ 2 * s := by
  rw [coe_sT, sGap_procY_not hc]
  unfold physT
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]

/-- **The physical time tends to `∞`** when the s-clock does not explode. -/
theorem tendsto_sTphys (hx : 0 < x) (hE'C : ∀ c ∈ E', ClockOK E x c)
    (hNE : ∀ c ∈ E', ∀ T, 0 ≤ T → sT E x c T ≠ ⊤) (c : Curve) :
    Tendsto (fun s => sTphys (procY E E' x) x s c) atTop atTop := by
  refine tendsto_atTop.2 fun T => ?_
  by_cases hc : c ∈ E'
  · have hfin := hNE c hc T T.2
    filter_upwards [eventually_ge_atTop (sT E x c T).toReal.toNNReal] with s hs
    rw [← NNReal.coe_le_coe, coe_sTphys_mem hx hc (hE'C c hc)]
    refine le_invR (hE'C c hc) T.2 hfin ?_
    exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 hs)
  · filter_upwards [eventually_ge_atTop (T / (x ^ 2).toNNReal)] with s hs
    rw [← NNReal.coe_le_coe, coe_sTphys_not hc]
    have hx2 : 0 < x ^ 2 := pow_pos hx 2
    have h1 : (T : ℝ) / x ^ 2 ≤ s := by
      have := NNReal.coe_le_coe.2 hs
      rwa [NNReal.coe_div, Real.coe_toNNReal _ hx2.le] at this
    rw [div_le_iff₀ hx2] at h1
    linarith

/-- The gap at the inverse of the physical time is `VE − WE`. -/
theorem mul_exp_procY_eq (hx : 0 < x) {c : Curve} (hc : c ∈ E') (hC : ClockOK E x c)
    {r t : ℝ≥0} (hrt : sTphys (procY E E' x) x r c = t) :
    x * Real.exp (procY E E' x r c) = VE E x c t - WE E c t := by
  have h1 : invR E x c r = t := by
    rw [← coe_sTphys_mem hx hc hC, hrt]
  have h2 := mul_exp_logGap hx hC (r : ℝ)
  rw [Real.toNNReal_coe] at h2
  simp only [procY, indicator_of_mem hc]
  rw [h2, h1]
  unfold gapR
  rw [Real.toNNReal_coe]

/-- **The gap equation on a set without explosion.** If the log-gap read on `E'` has the
martingale form with `σ > 0`, and no curve of `E'` has an exploding s-clock, a Brownian `B`
satisfies `VE − WE = x − σ B + ∫ (m + σ²/2)/(VE − WE)` on `E'`. -/
theorem gap_of_levy {μ : Measure Curve} [IsProbabilityMeasure μ] (hx : 0 < x)
    (hE'C : ∀ c ∈ E', ClockOK E x c) (hNE : ∀ c ∈ E', ∀ T, 0 ≤ T → sT E x c T ≠ ⊤)
    (hm : ∀ t, Measurable (procY E E' x t)) (hc : ∀ c, Continuous fun s => procY E E' x s c)
    (h0 : ∀ c, procY E E' x 0 c = 0) {m σ : ℝ} (hσ : 0 < σ)
    (hM : Martingale (fun s c => procY E E' x s c - m * s) (ContinuousLevy.filt hm) μ)
    (hQ : Martingale (fun s c => (procY E E' x s c - m * s) ^ 2 - σ ^ 2 * s)
      (ContinuousLevy.filt hm) μ) :
    ∃ (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Curve))
      (B : ℝ≥0 → Curve → ℝ), StronglyAdapted 𝓕 B ∧ (∀ c, Continuous fun t => B t c) ∧
      (∀ c, B 0 c = 0) ∧ IsLocalMartingale B 𝓕 μ ∧
      IsLocalMartingale (fun t c => B t c ^ 2 - (t : ℝ)) 𝓕 μ ∧
      ∀ c ∈ E', ∀ t : ℝ≥0, VE E x c t - WE E c t = x - σ * B t c +
        ∫ v in (0 : ℝ)..t, (m + σ ^ 2 / 2) / (VE E x c v.toNNReal - WE E c v.toNNReal) := by
  have hTt := tendsto_sTphys hx hE'C hNE
  obtain ⟨τ, hτ, hmono, B, hτT, -, hBa, hBc, hB0, hB, hB2, hgap⟩ :=
    gap_of_sclock (ContinuousLevy.stronglyAdapted_filt hm) hc h0 hσ hx hM hQ hTt
  refine ⟨_, B, hBa, hBc, hB0, hB, hB2, fun c hcE t => ?_⟩
  have hg := hgap c t
  rw [mul_exp_procY_eq hx hcE (hE'C c hcE) (hτT t c)] at hg
  rw [hg]
  congr 1
  apply intervalIntegral.integral_congr
  intro v _
  simp only
  rw [mul_exp_procY_eq hx hcE (hE'C c hcE) (hτT v.toNNReal c)]

end Gap

/-! ### Drift and variance, and the case `σ = 0` -/

section Drift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A martingale started at `0` has mean `0`. -/
theorem integral_martingale_zero [IsFiniteMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {f : ℝ≥0 → Ω → ℝ} (hf : Martingale f 𝓕 P) (h0 : ∀ ω, f 0 ω = 0) (t : ℝ≥0) :
    ∫ ω, f t ω ∂P = 0 := by
  rw [← integral_condExp (𝓕.le 0),
    integral_congr_ae (hf.condExp_ae_eq (zero_le : (0 : ℝ≥0) ≤ t))]
  simp [h0]

/-- **The drift and the variance are read from the law.** Two processes that agree almost surely
at each time, both in the martingale form, have the same drift and variance. -/
theorem drift_eq_of_ae [IsProbabilityMeasure P] {𝓕 𝓕' : Filtration ℝ≥0 mΩ}
    {Y Y' : ℝ≥0 → Ω → ℝ} (h0 : ∀ ω, Y 0 ω = 0) (h0' : ∀ ω, Y' 0 ω = 0)
    (hYY : ∀ t, Y t =ᵐ[P] Y' t) {m σ m' σ' : ℝ} (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (hM : Martingale (fun s ω => Y s ω - m * s) 𝓕 P)
    (hQ : Martingale (fun s ω => (Y s ω - m * s) ^ 2 - σ ^ 2 * s) 𝓕 P)
    (hM' : Martingale (fun s ω => Y' s ω - m' * s) 𝓕' P)
    (hQ' : Martingale (fun s ω => (Y' s ω - m' * s) ^ 2 - σ' ^ 2 * s) 𝓕' P) :
    m = m' ∧ σ = σ' := by
  have e1 := integral_martingale_zero hM (fun ω => by simp [h0]) 1
  have e1' := integral_martingale_zero hM' (fun ω => by simp [h0']) 1
  simp only [NNReal.coe_one, mul_one] at e1 e1'
  have hi : Integrable (fun ω => Y 1 ω - m) P := by
    have := hM.integrable 1
    simpa only [NNReal.coe_one, mul_one] using this
  have e2 : ∫ ω, (Y 1 ω - m') ∂P = 0 := by
    rw [← e1']
    exact integral_congr_ae ((hYY 1).mono fun ω h => by simp only [h])
  have e3 : ∫ ω, (Y 1 ω - m') ∂P = ∫ ω, (Y 1 ω - m) ∂P + (m - m') := by
    have e : (fun ω => Y 1 ω - m') = fun ω => (Y 1 ω - m) + (m - m') := by
      funext ω; ring
    rw [e, integral_add hi (integrable_const _)]
    simp
  have hmm : m = m' := by rw [e2, e1] at e3; linarith
  subst hmm
  refine ⟨rfl, ?_⟩
  have q1 := integral_martingale_zero hQ (fun ω => by simp [h0]) 1
  have q1' := integral_martingale_zero hQ' (fun ω => by simp [h0']) 1
  simp only [NNReal.coe_one, mul_one] at q1 q1'
  have hq : Integrable (fun ω => (Y 1 ω - m) ^ 2 - σ ^ 2) P := by
    have := hQ.integrable 1
    simpa only [NNReal.coe_one, mul_one] using this
  have q2 : ∫ ω, ((Y 1 ω - m) ^ 2 - σ' ^ 2) ∂P = 0 := by
    rw [← q1']
    exact integral_congr_ae ((hYY 1).mono fun ω h => by simp only [h])
  have q3 : ∫ ω, ((Y 1 ω - m) ^ 2 - σ' ^ 2) ∂P =
      ∫ ω, ((Y 1 ω - m) ^ 2 - σ ^ 2) ∂P + (σ ^ 2 - σ' ^ 2) := by
    have e : (fun ω => (Y 1 ω - m) ^ 2 - σ' ^ 2) =
        fun ω => ((Y 1 ω - m) ^ 2 - σ ^ 2) + (σ ^ 2 - σ' ^ 2) := by
      funext ω; ring
    rw [e, integral_add hq (integrable_const _)]
    simp
  rw [q2, q1] at q3
  exact (sq_eq_sq₀ hσ hσ').1 (by linarith)

/-- **Zero variance: the process is its drift.** -/
theorem ae_eq_drift [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous fun s => Y s ω) (h0 : ∀ ω, Y 0 ω = 0) {m : ℝ}
    (hQ : Martingale (fun s ω => (Y s ω - m * s) ^ 2 - (0 : ℝ) ^ 2 * s) 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, Y s ω = m * s := by
  have hpt : ∀ s : ℝ≥0, ∀ᵐ ω ∂P, Y s ω = m * s := by
    intro s
    have hI := integral_martingale_zero hQ (fun ω => by simp [h0]) s
    have hnn : 0 ≤ᵐ[P] fun ω => (Y s ω - m * s) ^ 2 - (0 : ℝ) ^ 2 * s :=
      Eventually.of_forall fun ω => by
        show 0 ≤ (Y s ω - m * s) ^ 2 - (0 : ℝ) ^ 2 * s
        rw [zero_pow two_ne_zero, zero_mul, sub_zero]
        exact sq_nonneg _
    have := (integral_eq_zero_iff_of_nonneg_ae hnn (hQ.integrable s)).1 hI
    filter_upwards [this] with ω hω
    have h1 : (Y s ω - m * s) ^ 2 = 0 := by
      have := hω
      simp only [Pi.zero_apply, zero_pow two_ne_zero, zero_mul, sub_zero] at this
      exact this
    have := pow_eq_zero_iff (two_ne_zero) |>.1 h1
    linarith
  have hq : ∀ᵐ ω ∂P, ∀ q : ℚ, Y (q : ℝ).toNNReal ω = m * ((q : ℝ).toNNReal : ℝ) :=
    ae_all_iff.2 fun q => hpt _
  filter_upwards [hq] with ω hω s
  have heq : (fun r : ℝ => Y r.toNNReal ω) = fun r => m * (r.toNNReal : ℝ) :=
    Continuous.ext_on Rat.denseRange_cast ((hc ω).comp continuous_real_toNNReal)
      (continuous_const.mul (NNReal.continuous_coe.comp continuous_real_toNNReal))
      (by rintro _ ⟨q, rfl⟩; exact hω q)
  have := congrFun heq (s : ℝ)
  simpa only [Real.toNNReal_coe] using this

end Drift

section Det

variable {E E' : Set Curve} {x : ℝ}

theorem hasDerivAt_sq_exp (x m u : ℝ) :
    HasDerivAt (fun u => (x * Real.exp (m * u)) ^ 2) (2 * m * (x * Real.exp (m * u)) ^ 2) u := by
  have h := (((hasDerivAt_id u).const_mul m).exp.const_mul x).pow 2
  have e : ((fun y => x * Real.exp (m * id y)) ^ 2) = fun u => (x * Real.exp (m * u)) ^ 2 := by
    funext y
    simp only [Pi.pow_apply, id]
  rw [e] at h
  refine h.congr_deriv ?_
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  simp only [id, mul_one, Nat.cast_ofNat]
  ring

/-- **The gap of a curve whose log-gap is its drift.** If `Y_s = m s` with `m ≥ 0`, the squared
gap is affine: `(VE − WE)² = x² + 2 m t`. -/
theorem sq_gap_of_drift (hx : 0 < x) {c : Curve} (hc : c ∈ E') (hC : ClockOK E x c) {m : ℝ}
    (hm : 0 ≤ m) (hY : ∀ s : ℝ≥0, procY E E' x s c = m * s) (t : ℝ≥0) :
    (VE E x c t - WE E c t) ^ 2 = x ^ 2 + 2 * m * t := by
  have hg : ∀ u : ℝ, 0 ≤ u → gapR E x c (invR E x c u) = x * Real.exp (m * u) := fun u hu => by
    rw [← mul_exp_logGap hx hC u]
    have := hY u.toNNReal
    simp only [procY, indicator_of_mem hc, Real.coe_toNNReal _ hu] at this
    rw [this]
  have hI : ∀ s : ℝ, 0 ≤ s → invR E x c s = ∫ u in (0 : ℝ)..s, (x * Real.exp (m * u)) ^ 2 :=
    fun s hs => by
      rw [← integral_gap_invR hC hs]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hs] at hu
      simp only [hg u hu.1]
  have hcexp : Continuous fun u : ℝ => (x * Real.exp (m * u)) ^ 2 :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).pow 2
  have hsq : ∀ s : ℝ, 0 ≤ s → (x * Real.exp (m * s)) ^ 2 = x ^ 2 + 2 * m * invR E x c s :=
    fun s hs => by
      rw [hI s hs, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_sq_exp x m u)
          ((continuous_const.mul hcexp).intervalIntegrable _ _)]
      simp only [mul_zero, Real.exp_zero, mul_one]
      ring
  -- every `t ≥ 0` is reached by the inverse s-clock
  have hx2 : 0 < x ^ 2 := pow_pos hx 2
  have hlow : ∀ s : ℝ, 0 ≤ s → x ^ 2 * s ≤ invR E x c s := fun s hs => by
    rw [hI s hs]
    have : ∫ u in (0 : ℝ)..s, x ^ 2 = x ^ 2 * s := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    rw [← this]
    refine intervalIntegral.integral_mono_on hs (intervalIntegrable_const)
      (hcexp.intervalIntegrable _ _) fun u hu => ?_
    rw [mul_pow]
    have h1 : 1 ≤ Real.exp (m * u) := Real.one_le_exp (mul_nonneg hm hu.1)
    have h2 : 1 ≤ Real.exp (m * u) ^ 2 := one_le_pow₀ h1
    nlinarith
  set s₁ := (t : ℝ) / x ^ 2 with hs₁
  have hs₁0 : 0 ≤ s₁ := div_nonneg t.2 hx2.le
  have hts : (t : ℝ) ≤ invR E x c s₁ := by
    have := hlow s₁ hs₁0
    rw [hs₁, mul_div_cancel₀ _ hx2.ne'] at this
    exact this
  obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hs₁0 (continuous_invR hC).continuousOn
    ⟨by rw [invR_zero]; exact t.2, hts⟩
  have e := hsq s hs.1
  rw [← hg s hs.1, hst] at e
  unfold gapR at e
  rwa [Real.toNNReal_coe] at e

end Det

/-! ### The two cases of the Lévy form -/

section Cases

variable {E : Set Curve} {x : ℝ}

/-- **Steps 5b and 5d at one start `x > 0`.** From the family hypotheses and a conull measurable
set `E` of `GoodD` curves, there are a conull set `E' ⊆ E` of curves with a good s-clock and one
drift `m` and variance `σ ≥ 0` of the log-gap such that:
* `σ = 0`, `m ≥ 0`: the squared gap is a.s. `x² + 2 m t`, and the law is deterministic;
* `σ > 0`: on every conull measurable set `S` without explosion of the s-clock, a Brownian `B`
  satisfies `VE − WE = x − σ B + ∫ (m + σ²/2)/(VE − WE)` on `E' ∩ S`. -/
theorem levy_cases {G : ℝ → Measure Curve}
    (hdil : ∀ x, 0 ≤ x → ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hR : ∀ x, 0 ≤ x → RestartU (G x) (MarkQ G x)) (hx : 0 < x)
    (hEm : MeasurableSet E) (hEg : ∀ c ∈ E, GoodD c) (hEx : ∀ᵐ c ∂G x, c ∈ E) :
    ∃ E' : Set Curve, MeasurableSet E' ∧ (∀ᵐ c ∂G x, c ∈ E') ∧ E' ⊆ E ∧
      (∀ c ∈ E', ClockOK E x c) ∧ ∃ m σ : ℝ, 0 ≤ σ ∧
        (σ = 0 → 0 ≤ m → Deterministic (G x) ∧
          ∀ᵐ c ∂G x, ∀ t : ℝ≥0, (VE E x c t - WE E c t) ^ 2 = x ^ 2 + 2 * m * t) ∧
        (0 < σ → ∀ S : Set Curve, MeasurableSet S → (∀ᵐ c ∂G x, c ∈ S) →
          (∀ c ∈ S, ∀ T, 0 ≤ T → sT E x c T ≠ ⊤) →
          ∃ (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Curve))
            (B : ℝ≥0 → Curve → ℝ), StronglyAdapted 𝓕 B ∧ (∀ c, Continuous fun t => B t c) ∧
            (∀ c, B 0 c = 0) ∧ IsLocalMartingale B 𝓕 (G x) ∧
            IsLocalMartingale (fun t c => B t c ^ 2 - (t : ℝ)) 𝓕 (G x) ∧
            ∀ c ∈ E' ∩ S, ∀ t : ℝ≥0, VE E x c t - WE E c t = x - σ * B t c +
              ∫ v in (0 : ℝ)..t, (m + σ ^ 2 / 2) / (VE E x c v.toNNReal - WE E c v.toNNReal)) := by
  have hgood := ae_goodD_family hdil hR
  have hprob : ∀ y, 0 ≤ y → IsProbabilityMeasure (G y) := fun y hy => (hR y hy).1
  have := hprob x hx.le
  obtain ⟨E', hE'm, hE'x, hE'E, hE'C⟩ :=
    exists_clockSet_ae hx hprob (hdil x hx.le) hgood (hR x hx.le) hEm hEg hEx
  obtain ⟨Ψ, hΨv, hΨ, henv⟩ := exists_sclk_stop_both hEm hEg x
  obtain ⟨hm, hc, h0, m, σ, hσ, hM, hQ⟩ := levy_logGap hx hprob (hdil x hx.le) hgood
    (hR x hx.le) hEm hEg hEx hΨv hΨ henv hE'm hE'x hE'E hE'C
  refine ⟨E', hE'm, hE'x, hE'E, hE'C, m, σ, hσ, fun hσ0 hm0 => ?_,
    fun hσp S hSm hSx hNE => ?_⟩
  · subst hσ0
    have hd := ae_eq_drift hc h0 hQ
    have hsq : ∀ᵐ c ∂G x, ∀ t : ℝ≥0, (VE E x c t - WE E c t) ^ 2 = x ^ 2 + 2 * m * t := by
      filter_upwards [hd, hE'x] with c hc' hcE t
      exact sq_gap_of_drift hx hcE (hE'C c hcE) hm0 hc' t
    refine ⟨deterministic_of_sq (E := E) (b := m) hx.le ?_, hsq⟩
    filter_upwards [hsq, hEx] with c h1 h2
    exact ⟨h2, (hEg c h2).1, (hEg c h2).2.1, (hEg c h2).2.2, h1⟩
  · have hE''x : ∀ᵐ c ∂G x, c ∈ E' ∩ S := by
      filter_upwards [hE'x, hSx] with c h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨hm', hc', h0', m', σ', hσ', hM', hQ'⟩ := levy_logGap hx hprob (hdil x hx.le) hgood
      (hR x hx.le) hEm hEg hEx hΨv hΨ henv (hE'm.inter hSm) hE''x (fun c hc => hE'E hc.1)
      (fun c hc => hE'C c hc.1)
    have hYY : ∀ t, procY E E' x t =ᵐ[G x] procY E (E' ∩ S) x t := fun t => by
      filter_upwards [hE'x, hSx] with c h1 h2
      simp only [procY, indicator_of_mem h1, indicator_of_mem (show c ∈ E' ∩ S from ⟨h1, h2⟩)]
    obtain ⟨rfl, rfl⟩ := drift_eq_of_ae h0 h0' hYY hσ hσ' hM hQ hM' hQ'
    exact gap_of_levy hx (fun c hc => hE'C c hc.1) (fun c hc => hNE c hc.2) hm' hc' h0' hσp
      hM' hQ'

end Cases

end IGBlueprint.Lib.N1_1
