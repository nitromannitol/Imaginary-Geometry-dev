import IGBlueprint.Lib.N1_1Phys

/-!
# Node 1.1, item 3: adaptedness of the driver and the mark

`GapData` asks for a filtration to which the driver `WE` and the mark `VE` are adapted and for
which `B` is a Brownian motion. The martingales of the log-gap were built for its own natural
filtration, which does not see the driver. Here they are raised to the filtration of the curve
prefixes in the s-clock, up to null sets:

* `cut_passStop`: a first-passage cut at a lower level is read from a cut at a higher level;
* `cutFilt`: the s-time filtration `𝓗 s = 𝓑 ⊓ aeComap μ (cut at s)`, monotone by the above;
* `levy_martingales_of`: the martingale form of a continuous Lévy process for any filtration
  whose past is independent of the later increments;
* `WE_eq_of_cut`, `VE_eq_of_cut`: two good curves with the same cut at s-time `s` have the same
  driver and mark up to the physical time `sInvT s`;
* `adapted_WE`, `adapted_VE`: the driver and mark at physical time `t` are measurable for the
  time-changed filtration;
* **`gapData_of_levy`**: the `GapData` of the family for `σ > 0`, given a conull set without
  explosion of the s-clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I" => unitInterval

/-! ### Cuts at two levels -/

section Cuts

variable {Φ : Curve → ℝ≥0∞}

theorem passT_mono_level (c : Curve) {u s : ℝ≥0∞} (hus : u ≤ s) :
    passT Φ u c ≤ passT Φ s c :=
  csInf_le_csInf (bddBelow_pass c) (insert_nonempty _ _)
    (insert_subset_insert fun v hv => ⟨hv.1, hus.trans hv.2⟩)

/-- **A cut at a lower level is read from the cut at a higher level.** -/
theorem cut_passStop (hmono : ∀ c : Curve, MonotoneOn (fun u => Φ (c.part 0 u)) I)
    {u s : ℝ≥0∞} (hus : u ≤ s) (c : Curve) :
    (passStop Φ u).cut ((passStop Φ s).cut c) = (passStop Φ u).cut c := by
  simp only [passStop_cut]
  set τ := passT Φ s c with hτ
  set τu := passT Φ u c with hτu
  set p := passT Φ u (c.part 0 τ) with hp
  have hτI : τ ∈ I := passT_mem c
  have hpI : p ∈ I := passT_mem _
  have hτuI : τu ∈ I := passT_mem c
  have hle : τu ≤ τ := passT_mono_level c hus
  rw [part_part c hτI hpI]
  congr 1
  rcases eq_or_lt_of_le hτI.1 with h0 | hpos
  · rw [← h0, zero_mul]
    exact (le_antisymm (hle.trans h0.symm.le) hτuI.1).symm
  -- the passage set of the cut
  have hS : ∀ v ∈ I, (v ∈ passSet Φ u (c.part 0 τ) ↔ τ * v ∈ passSet Φ u c) := by
    intro v hv
    simp only [passSet, mem_setOf_eq, part_part c hτI hv]
    exact ⟨fun h => ⟨unitInterval.mul_mem hτI hv, h.2⟩, fun h => ⟨hv, h.2⟩⟩
  apply le_antisymm
  · -- `τ p ≤ τu`
    have key : ∀ y : ℝ, τu / τ < y → y ≤ 1 → p ≤ y := by
      intro y hy hy1
      have hy0 : 0 ≤ y := le_trans (div_nonneg hτuI.1 hτI.1) hy.le
      have hτy : τu < τ * y := by
        rw [div_lt_iff₀ hpos] at hy
        linarith
      obtain ⟨q, hq, hqlt⟩ := (csInf_lt_iff (bddBelow_pass c) (insert_nonempty _ _)).1 hτy
      rcases hq with rfl | hq
      · have : τ * y ≤ 1 := mul_le_one₀ hτI.2 hy0 hy1
        linarith
      · have hyI : y ∈ I := ⟨hy0, hy1⟩
        have hmem : τ * y ∈ passSet Φ u c := by
          refine ⟨unitInterval.mul_mem hτI hyI, hq.2.trans ?_⟩
          exact hmono c hq.1 (unitInterval.mul_mem hτI hyI) hqlt.le
        exact csInf_le (bddBelow_pass _) (mem_insert_of_mem _ ((hS y hyI).2 hmem))
    have hpl : p ≤ τu / τ := by
      refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
      rcases le_or_gt y 1 with hy1 | hy1
      · exact key y hy hy1
      · exact hpI.2.trans hy1.le
    calc τ * p ≤ τ * (τu / τ) := mul_le_mul_of_nonneg_left hpl hτI.1
      _ = τu := by field_simp
  · -- `τu ≤ τ p`
    have : τu / τ ≤ p := by
      refine le_csInf (insert_nonempty _ _) fun z hz => ?_
      rw [div_le_iff₀ hpos, mul_comm]
      rcases hz with rfl | hz
      · rw [mul_one]; exact hle
      · exact csInf_le (bddBelow_pass c) (mem_insert_of_mem _ ((hS z hz.1).1 hz))
    rw [div_le_iff₀ hpos, mul_comm] at this
    exact this

end Cuts

/-! ### The s-time filtration of the cuts -/

section Filt

variable {Φ : Curve → ℝ≥0∞}

theorem aeComap_cut_mono (μ : Measure Curve)
    (hmono : ∀ c : Curve, MonotoneOn (fun u => Φ (c.part 0 u)) I)
    (hcm : ∀ ℓ, Measurable (passStop Φ ℓ).cut) {u s : ℝ≥0∞} (hus : u ≤ s) :
    aeComap μ (passStop Φ u).cut ≤ aeComap μ (passStop Φ s).cut := by
  rintro B ⟨B', hB', h⟩
  refine ⟨(passStop Φ u).cut ⁻¹' B', hcm u hB', ?_⟩
  have e : (passStop Φ s).cut ⁻¹' ((passStop Φ u).cut ⁻¹' B') = (passStop Φ u).cut ⁻¹' B' := by
    ext c
    simp only [mem_preimage, cut_passStop hmono hus c]
  rw [e]
  exact h

/-- **The s-time filtration of the cuts, completed by null sets.** -/
def cutFilt (μ : Measure Curve) (Φ : Curve → ℝ≥0∞)
    (hmono : ∀ c : Curve, MonotoneOn (fun u => Φ (c.part 0 u)) I)
    (hcm : ∀ ℓ, Measurable (passStop Φ ℓ).cut) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace Curve) where
  seq s := (inferInstance : MeasurableSpace Curve) ⊓ aeComap μ (passStop Φ s).cut
  mono' _ _ hus := inf_le_inf_left _ (aeComap_cut_mono μ hmono hcm (ENNReal.coe_le_coe.2 hus))
  le' _ := inf_le_left

theorem cutFilt_le_aeComap (μ : Measure Curve)
    (hmono : ∀ c : Curve, MonotoneOn (fun u => Φ (c.part 0 u)) I)
    (hcm : ∀ ℓ, Measurable (passStop Φ ℓ).cut) (s : ℝ≥0) :
    cutFilt μ Φ hmono hcm s ≤ aeComap μ (passStop Φ s).cut := inf_le_right

theorem measurable_cutFilt_iff (μ : Measure Curve)
    (hmono : ∀ c : Curve, MonotoneOn (fun u => Φ (c.part 0 u)) I)
    (hcm : ∀ ℓ, Measurable (passStop Φ ℓ).cut) (s : ℝ≥0) {f : Curve → ℝ} :
    Measurable[cutFilt μ Φ hmono hcm s] f ↔
      Measurable f ∧ Measurable[aeComap μ (passStop Φ s).cut] f :=
  ⟨fun h => ⟨h.mono inf_le_left le_rfl, h.mono inf_le_right le_rfl⟩,
    fun h A hA => MeasurableSpace.measurableSet_inf.2 ⟨h.1 hA, h.2 hA⟩⟩

end Filt

/-! ### The martingale form for a filtration independent of the future increments -/

section Levy

open IGBlueprint.Lib.ContinuousLevy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The martingale form of a continuous Lévy process for a larger filtration.** -/
theorem levy_martingales_of [IsProbabilityMeasure P] {𝓗 : Filtration ℝ≥0 mΩ}
    {Y : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (Y t)) (hYa : StronglyAdapted 𝓗 Y) (hc : ∀ ω, Continuous fun s => Y s ω)
    (h0 : ∀ ω, Y 0 ω = 0) (hind : HasIndepIncrements Y P)
    (hstat : ∀ s t : ℝ≥0, P.map (fun ω => Y (s + t) ω - Y s ω) = P.map (Y t))
    (hH : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => Y t ω - Y s ω) inferInstance) (𝓗 s) P) :
    ∃ m σ : ℝ, 0 ≤ σ ∧ Martingale (fun s ω => Y s ω - m * s) 𝓗 P ∧
      Martingale (fun s ω => (Y s ω - m * s) ^ 2 - σ ^ 2 * s) 𝓗 P := by
  set m := ∫ ω, Y 1 ω ∂P with hmdef
  set g := var Y P 1 with hg
  have hg0 : 0 ≤ g := var_nonneg hm hind hc h0 hstat
  have hvl := var_linear hm hind hc h0 hstat
  have hYa' : ∀ t, Measurable[𝓗 t] (Y t) := fun t => (hYa t).measurable
  rcases hg0.eq_or_lt with hz | hpos
  · have hae : ∀ t : ℝ≥0, (fun ω => Y t ω - m * t) =ᵐ[P] 0 := fun t => by
      have hvt : var Y P t = 0 := by rw [hvl t, ← hg, ← hz, mul_zero]
      have hI2 : Integrable (fun ω => (Y t ω - t * m) ^ 2) P :=
        (memLp_two_iff_integrable_sq ((hm t).sub_const _).aestronglyMeasurable).1
          ((memLp_two hm hind hc h0 t).sub (memLp_const _))
      have h := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hI2).1 hvt
      filter_upwards [h] with ω hω
      have : (Y t ω - t * m) ^ 2 = 0 := hω
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      simp only [Pi.zero_apply]
      linarith
    refine ⟨m, 0, le_rfl, martingale_of_ae_zero (fun t => ?_) hae,
      martingale_of_ae_zero (fun t => ?_) fun t => ?_⟩
    · exact ((hYa' t).sub_const _).stronglyMeasurable
    · exact ((((hYa' t).sub_const _).pow_const 2).sub_const _).stronglyMeasurable
    · filter_upwards [hae t] with ω hω
      simp only [Pi.zero_apply] at hω ⊢
      rw [hω]
      simp
  · set σ := Real.sqrt g
    have hσ : 0 < σ := Real.sqrt_pos.2 hpos
    let Z : ℝ≥0 → Ω → ℝ := fun t ω => (Y t ω - t * m) / σ
    have hincr : ∀ s u : ℝ≥0, ∀ ω, Z (s + u) ω - Z s ω = ((Y (s + u) ω - Y s ω) - u * m) / σ :=
      fun s u ω => by
        simp only [Z]
        push_cast
        ring
    have hsplit : ∀ s t : ℝ≥0, s ≤ t → ∃ u, t = s + u := fun s t hst =>
      ⟨t - s, (add_tsub_cancel_of_le hst).symm⟩
    have hZa : StronglyAdapted 𝓗 Z := fun t =>
      (((hYa' t).sub_const _).div_const _).stronglyMeasurable
    have hZL : ∀ t, MemLp (Z t) 2 P := fun t => by
      have h := ((memLp_two hm hind hc h0 t).sub (memLp_const ((t : ℝ) * m))).const_mul σ⁻¹
      convert h using 1
      ext ω
      simp only [Z, Pi.sub_apply, div_eq_inv_mul]
    have hZind : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => Z t ω - Z s ω)
        inferInstance) (𝓗 s) P := by
      intro s t hst
      obtain ⟨u, rfl⟩ := hsplit s t hst
      refine indep_of_indep_of_le_left (hH s (s + u) hst) ?_
      have hφ : Measurable fun x : ℝ => (x - u * m) / σ := by fun_prop
      have := hφ.comp (comap_measurable (m := (inferInstance : MeasurableSpace ℝ))
        (fun ω => Y (s + u) ω - Y s ω))
      refine Measurable.comap_le ?_
      convert this using 1
      ext ω
      exact hincr s u ω
    have hZmean : ∀ s t, s ≤ t → ∫ ω, (Z t ω - Z s ω) ∂P = 0 := by
      intro s t hst
      obtain ⟨u, rfl⟩ := hsplit s t hst
      simp_rw [hincr]
      rw [integral_div, integral_incr hm hstat (fun x => x - u * m) (by fun_prop),
        integral_sub ((memLp_two hm hind hc h0 u).integrable one_le_two) (integrable_const _),
        mean_linear hm hind hc h0 hstat u]
      simp [hmdef]
    have hZvar : ∀ s t, s ≤ t → ∫ ω, (Z t ω - Z s ω) ^ 2 ∂P = t - s := by
      intro s t hst
      obtain ⟨u, rfl⟩ := hsplit s t hst
      simp_rw [hincr, div_pow]
      rw [integral_div, integral_incr hm hstat (fun x => (x - u * m) ^ 2) (by fun_prop),
        show ∫ ω, (Y u ω - u * m) ^ 2 ∂P = var Y P u from rfl, hvl u, ← hg, Real.sq_sqrt hg0,
        mul_div_assoc, div_self hpos.ne']
      push_cast
      ring
    obtain ⟨hM, hM2⟩ := martingale_of_incr hZa hZL hZind hZmean hZvar
    refine ⟨m, σ, hσ.le, ?_, ?_⟩
    · convert hM.smul σ using 1
      ext t ω
      simp only [Pi.smul_apply, smul_eq_mul, Z]
      field_simp
    · convert hM2.smul (σ ^ 2) using 1
      ext t ω
      simp only [Pi.smul_apply, smul_eq_mul, Z]
      field_simp

end Levy

/-! ### The driver and the mark are read from the cut -/

section Read

variable {E : Set Curve} {x : ℝ} {Ψ : ℚ → Curve → ℝ≥0∞}

/-- **Two good curves with the same cut at s-time `s` have the same driver and mark up to the
physical time `sInvT s`.** -/
theorem drive_eq_of_cut
    (hΨ : ∀ c ∈ E, ∀ ℓ, passT (envL Ψ) ℓ c = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ sclk E x c u}))
    {c c' : Curve} (hc : c ∈ E) (hc' : c' ∈ E) (hg : GoodD c) (hg' : GoodD c')
    (hC : ClockOK E x c) (hC' : ClockOK E x c') {s : ℝ≥0} (hs : 0 < s)
    (h : (passStop (envL Ψ) s).cut c = (passStop (envL Ψ) s).cut c') {t : ℝ≥0}
    (ht : (t : ℝ) ≤ sInvT E x c s) :
    WE E c t = WE E c' t ∧ VE E x c t = VE E x c' t := by
  obtain ⟨-, hτ1, hcl⟩ := passT_spec hΨ hc hg.2.1 hC hs
  obtain ⟨-, hτ1', -⟩ := passT_spec hΨ hc' hg'.2.1 hC' hs
  set τ := passT (envL Ψ) s c with hτdef
  set Tc := capClock (cf c) (τ / (1 - τ)) with hTcdef
  have hsT : sT E x c Tc = s := by rw [← sclk_eq_sT E x c hτ1]; exact hcl
  have hTc0 : 0 < Tc := by
    by_contra hle
    push Not at hle
    have h0 : sT E x c Tc = 0 := by
      unfold sT
      rw [Ico_eq_empty (not_lt.2 hle), Measure.restrict_empty, lintegral_zero_measure]
    rw [h0] at hsT
    exact (ENNReal.coe_pos.2 hs).ne' hsT.symm
  have hWlt : ∀ t : ℝ≥0, (t : ℝ) < Tc → WE E c t = WE E c' t := fun t ht =>
    WE_eq_of_part hc hc' hg hg' (passT_mem c) hτ1 (passT_mem c') hτ1' h ht
  have hW : ∀ t : ℝ≥0, (t : ℝ) ≤ Tc → WE E c t = WE E c' t := by
    intro t ht
    rcases ht.lt_or_eq with ht | ht
    · exact hWlt t ht
    · have hcl' : IsClosed {r : ℝ≥0 | WE E c r = WE E c' r} :=
        isClosed_eq (continuous_WE E c) (continuous_WE E c')
      have hsub : Iio t ⊆ {r : ℝ≥0 | WE E c r = WE E c' r} := fun r hr =>
        hWlt r (by rw [← ht]; exact_mod_cast hr)
      have hne : (Iio t).Nonempty := ⟨0, by
        show (0 : ℝ≥0) < t
        rw [← NNReal.coe_pos, ht]; exact hTc0⟩
      exact hcl'.closure_subset_iff.2 hsub
        (by rw [closure_Iio' hne]; exact (show t ≤ t from le_rfl))
  have hle : sInvT E x c s ≤ Tc :=
    csInf_le ⟨0, fun T hT => hT.1⟩ ⟨hTc0.le, by rw [hsT]⟩
  have htT : (t : ℝ) ≤ Tc := ht.trans hle
  refine ⟨hW t htT, ?_⟩
  unfold VE
  exact Supp8.GB6.rightImg_congr (continuous_WE_real E c') (NNReal.coe_nonneg _) fun q hq =>
    hW _ (by rw [Real.coe_toNNReal _ hq.1]; exact hq.2.trans htT)

/-- At physical time `0` the driver and the mark do not depend on the curve. -/
theorem drive_eq_zero {c c' : Curve} (hc : c ∈ E) (hc' : c' ∈ E) (hg : GoodD c)
    (hg' : GoodD c') : WE E c 0 = WE E c' 0 ∧ VE E x c 0 = VE E x c' 0 := by
  have hW : WE E c 0 = WE E c' 0 := by
    rw [WE_zero hc hg.2.1 hg.2.2, WE_zero hc' hg'.2.1 hg'.2.2]
  refine ⟨hW, ?_⟩
  unfold VE
  exact Supp8.GB6.rightImg_congr (continuous_WE_real E c') le_rfl fun q hq => by
    have hq0 : q = 0 := le_antisymm (by simpa using hq.2) hq.1
    rw [hq0, Real.toNNReal_zero]
    exact hW

end Read

/-! ### Measurability at the time-changed σ-algebras -/

section TC

variable {Φ : Curve → ℝ≥0∞} {μ : Measure Curve}

/-- A function that, on a conull measurable set, is read from the cut at s-time `r` whenever the
time change has passed `r`, is measurable for the time-changed σ-algebra. -/
theorem measurable_tc_of_cut (hmono : ∀ c : Curve, MonotoneOn (fun u => Φ (c.part 0 u)) I)
    (hcm : ∀ ℓ, Measurable (passStop Φ ℓ).cut) {τ : ℝ≥0 → Curve → ℝ≥0}
    (hτ : ∀ t, IsStoppingTime (cutFilt μ Φ hmono hcm) (fun c => (τ t c : WithTop ℝ≥0)))
    (hτm : ∀ c, Monotone fun t => τ t c) {f : Curve → ℝ} (hf : Measurable f) {t : ℝ≥0}
    {D : Set Curve} (hDm : MeasurableSet D) (hD : ∀ᵐ c ∂μ, c ∈ D)
    (hfac : ∀ r : ℝ≥0, ∀ c ∈ D, ∀ c' ∈ D, τ t c ≤ r → τ t c' ≤ r →
      (passStop Φ r).cut c = (passStop Φ r).cut c' → f c = f c') :
    Measurable[tcFilt hτ hτm t] f := by
  intro A hA
  have hpart : ∀ i : ℝ≥0, MeasurableSet[cutFilt μ Φ hmono hcm i]
      (f ⁻¹' A ∩ {c | (τ t c : WithTop ℝ≥0) ≤ i}) := by
    intro i
    have hEv := hτ t i
    have hEv' := MeasurableSpace.measurableSet_inf.1 hEv
    obtain ⟨B1, hB1, h1⟩ := hEv'.2
    set Ev := {c | (τ t c : WithTop ℝ≥0) ≤ i} with hEvdef
    have hφ : Measurable ((f ⁻¹' A).indicator (fun _ => (1 : ℝ))) :=
      measurable_const.indicator (hf hA)
    obtain ⟨h, hh, hhe⟩ := exists_measurable_factor_real (hcm i) hφ (hDm.inter hEv'.1)
      fun c hc c' hc' e => by
        have hcc := hfac i c hc.1 c' hc'.1 (WithTop.coe_le_coe.1 hc.2)
          (WithTop.coe_le_coe.1 hc'.2) e
        show (f ⁻¹' A).indicator (fun _ => (1 : ℝ)) c = (f ⁻¹' A).indicator (fun _ => (1 : ℝ)) c'
        by_cases h1 : f c' ∈ A
        · have h0 : f c ∈ A := hcc ▸ h1
          simp [indicator, h0, h1]
        · have h0 : f c ∉ A := hcc ▸ h1
          simp [indicator, h0, h1]
    refine MeasurableSpace.measurableSet_inf.2 ⟨(hf hA).inter hEv'.1, ?_⟩
    refine ⟨h ⁻¹' {1} ∩ B1, hh (measurableSet_singleton 1) |>.inter hB1, ?_⟩
    rw [preimage_inter]
    filter_upwards [hD, h1] with c hcD hc1
    have hc1' : (c ∈ Ev) = (c ∈ (passStop Φ i).cut ⁻¹' B1) := hc1
    show (c ∈ f ⁻¹' A ∩ Ev) = (c ∈ (passStop Φ i).cut ⁻¹' (h ⁻¹' {1}) ∩
      (passStop Φ i).cut ⁻¹' B1)
    simp only [mem_inter_iff]
    rw [← hc1']
    by_cases hcE : c ∈ Ev
    · have e := hhe c ⟨hcD, hcE⟩
      simp only [hcE, and_true, mem_preimage, mem_singleton_iff]
      rw [← e]
      by_cases hfA : f c ∈ A
      · simp [indicator, hfA]
      · simp [indicator, hfA]
    · simp [hcE]
  refine ⟨?_, hpart⟩
  have e : f ⁻¹' A = ⋃ n : ℕ, (f ⁻¹' A ∩ {c | (τ t c : WithTop ℝ≥0) ≤ (n : ℝ≥0)}) := by
    ext c
    simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq, WithTop.coe_le_coe]
    constructor
    · intro hc
      obtain ⟨n, hn⟩ := exists_nat_ge (τ t c)
      exact ⟨n, hc, hn⟩
    · rintro ⟨_, hc, _⟩; exact hc
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    (le_iSup (fun s => (cutFilt μ Φ hmono hcm s : MeasurableSpace Curve)) (n : ℝ≥0)) _
      (hpart n)

end TC

theorem monotone_sTphys {Ω : Type*} {Y : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous (Y · ω)) (x : ℝ)
    (ω : Ω) : Monotone fun s => sTphys Y x s ω := by
  intro a b hab
  have hm : Monotone (physT (sGap Y x ω)) :=
    monotone_of_hasDerivAt_nonneg (fun u => hasDerivAt_physT (continuous_sGap hc x ω) u)
      fun u => sq_nonneg _
  exact Real.toNNReal_le_toNNReal (hm (NNReal.coe_le_coe.2 hab))

/-! ### The gap data for positive variance -/

section Assemble

variable {E : Set Curve} {x : ℝ}

/-- Restart gives both log martingales in the actual prefix filtration. This
does not require that physical time diverge as the log clock tends to infinity. -/
theorem prefix_levy {Ψ : ℚ → Curve → ℝ≥0∞} {E' : Set Curve} {G : ℝ → Measure Curve} (hx : 0 < x)
    (hprob : ∀ y, 0 ≤ y → IsProbabilityMeasure (G y))
    (hdil : ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hgood : ∀ y, 0 ≤ y → ∀ᵐ c ∂G y, GoodD c) (hR : RestartU (G x) (MarkQ G x))
    (hEm : MeasurableSet E) (hEg : ∀ c ∈ E, GoodD c) (hEx : ∀ᵐ c ∂G x, c ∈ E)
    (hΨv : ∀ ℓ, (passStop (envL Ψ) ℓ).Valid)
    (hΨ : ∀ c ∈ E, ∀ ℓ, passT (envL Ψ) ℓ c = sInf (insert 1 {u | u ∈ I ∧ ℓ ≤ sclk E x c u}))
    (henv : ∀ c ∈ E, ∀ v ∈ I, envL Ψ (c.part 0 v) = sclk E x c v)
    (hE'm : MeasurableSet E') (hE'x : ∀ᵐ c ∂G x, c ∈ E') (hE'E : E' ⊆ E)
    (hE'C : ∀ c ∈ E', ClockOK E x c)
    (hcm : ∀ ℓ, Measurable (passStop (envL Ψ) ℓ).cut) :
    let F := cutFilt (G x) (envL Ψ) (monotoneOn_envL Ψ) hcm
    let Y := procY E E' x
    StronglyAdapted F Y ∧ (∀ c, Continuous (Y · c)) ∧ (∀ c, Y 0 c = 0) ∧
      ∃ m σ : ℝ, 0 ≤ σ ∧ Martingale (fun s c => Y s c - m * s) F (G x) ∧
        Martingale (fun s c => (Y s c - m * s)^2 - σ^2 * s) F (G x) := by
  have := hprob x hx.le
  have hmono := monotoneOn_envL Ψ
  obtain ⟨hm2, hc2, h02, hY2, hRR2⟩ := restart_logGap hx hprob hdil hgood
    hR hEm hEg hEx hΨv hΨ henv hE'm hE'x hE'E hE'C
  have hYa : StronglyAdapted (cutFilt (G x) (envL Ψ) hmono hcm) (procY E E' x) := fun s =>
    ((measurable_cutFilt_iff (G x) hmono hcm s).2 ⟨hm2 s, hY2 s s le_rfl⟩).stronglyMeasurable
  have hI := fun s t (hst : s ≤ t) => indep_of_restart hm2
    (fun s : ℝ≥0 => aeComap (G x) (passStop (envL Ψ) s).cut) (hRR2 s t hst)
  have hind : HasIndepIncrements (procY E E' x) (G x) :=
    hasIndepIncrements_of_indep _ hY2 fun s t hst => (hI s t hst).1
  have hstat : ∀ s t : ℝ≥0, (G x).map (fun c => procY E E' x (s + t) c -
      procY E E' x s c) = (G x).map (procY E E' x t) := fun s t => by
    rw [(hI s (s + t) le_self_add).2, add_tsub_cancel_left]
  have hH : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun c => procY E E' x t c - procY E E' x s c) inferInstance)
      (cutFilt (G x) (envL Ψ) hmono hcm s) (G x) := fun s t hst =>
    indep_of_indep_of_le_right (hI s t hst).1 (cutFilt_le_aeComap (G x) hmono hcm s)
  obtain ⟨m', σ', hσ', hM', hQ'⟩ := levy_martingales_of hm2 hYa hc2 h02 hind hstat hH
  exact ⟨hYa,hc2,h02,m',σ',hσ',hM',hQ'⟩

/-- **The gap data of the family.** As `levy_cases`, but for `σ > 0` the conclusion is the full
`GapData` with `ρ + 2 = m + σ²/2`: the driver and the mark are adapted to the time-changed
filtration of the curve prefixes, for which `B` is a Brownian motion. -/
theorem gapData_with_martingales {G : ℝ → Measure Curve}
    (hdil : ∀ x, 0 ≤ x → ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hR : ∀ x, 0 ≤ x → RestartU (G x) (MarkQ G x)) (hx : 0 < x)
    (hEm : MeasurableSet E) (hEg : ∀ c ∈ E, GoodD c) (hEx : ∀ᵐ c ∂G x, c ∈ E) :
    ∃ E' : Set Curve, MeasurableSet E' ∧ (∀ᵐ c ∂G x, c ∈ E') ∧ E' ⊆ E ∧
      (∀ c ∈ E', ClockOK E x c) ∧ ∃ m σ : ℝ, 0 ≤ σ ∧
        (∃ hm : ∀ t, Measurable (procY E E' x t),
          (∀ c, Continuous fun s => procY E E' x s c) ∧ (∀ c, procY E E' x 0 c = 0) ∧
          Martingale (fun s c => procY E E' x s c - m * s) (ContinuousLevy.filt hm) (G x) ∧
          Martingale (fun s c => (procY E E' x s c - m * s) ^ 2 - σ ^ 2 * s)
            (ContinuousLevy.filt hm) (G x)) ∧
        (σ = 0 → 0 ≤ m → Deterministic (G x) ∧
          ∀ᵐ c ∂G x, ∀ t : ℝ≥0, (VE E x c t - WE E c t) ^ 2 = x ^ 2 + 2 * m * t) ∧
        (0 < σ → ∀ S : Set Curve, MeasurableSet S → (∀ᵐ c ∂G x, c ∈ S) →
          (∀ c ∈ S, ∀ T, 0 ≤ T → sT E x c T ≠ ⊤) →
          GapData (G x) E x σ (m + σ ^ 2 / 2 - 2)) := by
  have hgood := ae_goodD_family hdil hR
  have hprob : ∀ y, 0 ≤ y → IsProbabilityMeasure (G y) := fun y hy => (hR y hy).1
  have := hprob x hx.le
  obtain ⟨E', hE'm, hE'x, hE'E, hE'C⟩ :=
    exists_clockSet_ae hx hprob (hdil x hx.le) hgood (hR x hx.le) hEm hEg hEx
  obtain ⟨Ψ, hΨv, hΨ, henv⟩ := exists_sclk_stop_both hEm hEg x
  obtain ⟨hm, hc, h0, m, σ, hσ, hM, hQ⟩ := levy_logGap hx hprob (hdil x hx.le) hgood
    (hR x hx.le) hEm hEg hEx hΨv hΨ henv hE'm hE'x hE'E hE'C
  refine ⟨E', hE'm, hE'x, hE'E, hE'C, m, σ, hσ, ⟨hm,hc,h0,hM,hQ⟩, fun hσ0 hm0 => ?_,
    fun hσp S hSm hSx hNE => ?_⟩
  · subst hσ0
    have hd := ae_eq_drift hc h0 hQ
    have hsq : ∀ᵐ c ∂G x, ∀ t : ℝ≥0, (VE E x c t - WE E c t) ^ 2 = x ^ 2 + 2 * m * t := by
      filter_upwards [hd, hE'x] with c hc' hcE t
      exact sq_gap_of_drift hx hcE (hE'C c hcE) hm0 hc' t
    refine ⟨deterministic_of_sq (E := E) (b := m) hx.le ?_, hsq⟩
    filter_upwards [hsq, hEx] with c h1 h2
    exact ⟨h2, (hEg c h2).1, (hEg c h2).2.1, (hEg c h2).2.2, h1⟩
  -- positive variance: the restart data on `E' ∩ S`
  have hE2x : ∀ᵐ c ∂G x, c ∈ E' ∩ S := by
    filter_upwards [hE'x, hSx] with c h1 h2
    exact ⟨h1, h2⟩
  have hE2E : E' ∩ S ⊆ E := fun c hc => hE'E hc.1
  have hE2C : ∀ c ∈ E' ∩ S, ClockOK E x c := fun c hc => hE'C c hc.1
  have hmono := monotoneOn_envL Ψ
  have hcm : ∀ ℓ, Measurable (passStop (envL Ψ) ℓ).cut := fun ℓ => (hΨv ℓ).2.1
  obtain ⟨hYa,hc2,h02,m',σ',hσ',hM',hQ'⟩ := prefix_levy hx hprob (hdil x hx.le) hgood
    (hR x hx.le) hEm hEg hEx hΨv hΨ henv (hE'm.inter hSm) hE2x hE2E hE2C hcm
  have hYY : ∀ t, procY E E' x t =ᵐ[G x] procY E (E' ∩ S) x t := fun t => by
    filter_upwards [hE'x, hSx] with c h1 h2
    simp only [procY, indicator_of_mem h1, indicator_of_mem (show c ∈ E' ∩ S from ⟨h1, h2⟩)]
  obtain ⟨rfl, rfl⟩ := drift_eq_of_ae h0 h02 hYY hσ hσ' hM hQ hM' hQ'
  have hTt := tendsto_sTphys hx hE2C (fun c hc => hNE c hc.2)
  obtain ⟨τ, hτ, hτm, B, hτT, -, hBa, hBc, hB0, hB, hB2, hgap⟩ :=
    gap_of_sclock hYa hc2 h02 hσp hx hM' hQ' hTt
  -- the driver and the mark are read from the cut once the time change has passed
  have hread : ∀ t r : ℝ≥0, ∀ c ∈ E' ∩ S, ∀ c' ∈ E' ∩ S, τ t c ≤ r → τ t c' ≤ r →
      (passStop (envL Ψ) r).cut c = (passStop (envL Ψ) r).cut c' →
      WE E c t = WE E c' t ∧ VE E x c t = VE E x c' t := by
    intro t r c hc c' hc' hτc _ hcut
    have hcE := hE2E hc
    have hcE' := hE2E hc'
    have h1 : sTphys (procY E (E' ∩ S) x) x (τ t c) c ≤ sTphys (procY E (E' ∩ S) x) x r c :=
      monotone_sTphys hc2 x c hτc
    rw [hτT t c] at h1
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ r from zero_le) with hr | hr
    · have ht : t = 0 := by
        rw [← hr] at h1
        have e0 : sTphys (procY E (E' ∩ S) x) x 0 c = 0 := by simp [sTphys, physT]
        rw [e0] at h1
        exact le_antisymm h1 zero_le
      rw [ht]
      exact drive_eq_zero hcE hcE' (hEg c hcE) (hEg c' hcE')
    · have ht : (t : ℝ) ≤ sInvT E x c r := by
        have h2 : (t : ℝ) ≤ (sTphys (procY E (E' ∩ S) x) x r c : ℝ) := NNReal.coe_le_coe.2 h1
        rw [coe_sTphys_mem hx hc (hE2C c hc) r] at h2
        unfold invR at h2
        rwa [Real.toNNReal_coe] at h2
      exact drive_eq_of_cut hΨ hcE hcE' (hEg c hcE) (hEg c' hcE') (hE2C c hc) (hE2C c' hc') hr
        hcut ht
  have hd : ∀ c ∈ E, IsDrivenCurve (cf c) := fun c hc => (hEg c hc).2.1
  refine ⟨Curve, inferInstance, G x, inferInstance, tcFilt hτ hτm, id, B, measurable_id,
    Measure.map_id, fun t => ?_, fun t => ?_, hBa, hBc, hB0, hB, hB2, ?_⟩
  · exact measurable_tc_of_cut hmono hcm hτ hτm (measurable_WE_at hEm hd t)
      (hE'm.inter hSm) hE2x fun r c hc c' hc' h1 h2 h3 => (hread t r c hc c' hc' h1 h2 h3).1
  · exact measurable_tc_of_cut hmono hcm hτ hτm (measurable_VE_at hEm hd x t)
      (hE'm.inter hSm) hE2x fun r c hc c' hc' h1 h2 h3 => (hread t r c hc c' hc' h1 h2 h3).2
  · filter_upwards [hE2x] with c hcE t
    have e2 : m + σ ^ 2 / 2 - 2 + 2 = m + σ ^ 2 / 2 := by ring
    simp only [id, e2]
    have hg := hgap c t
    rw [mul_exp_procY_eq hx hcE (hE2C c hcE) (hτT t c)] at hg
    rw [hg]
    congr 1
    apply intervalIntegral.integral_congr
    intro v _
    simp only
    rw [mul_exp_procY_eq hx hcE (hE2C c hcE) (hτT v.toNNReal c)]

theorem gapData_of_levy {G : ℝ → Measure Curve}
    (hdil : ∀ x, 0 ≤ x → ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hR : ∀ x, 0 ≤ x → RestartU (G x) (MarkQ G x)) (hx : 0 < x)
    (hEm : MeasurableSet E) (hEg : ∀ c ∈ E, GoodD c) (hEx : ∀ᵐ c ∂G x, c ∈ E) :
    ∃ E' : Set Curve, MeasurableSet E' ∧ (∀ᵐ c ∂G x, c ∈ E') ∧ E' ⊆ E ∧
      (∀ c ∈ E', ClockOK E x c) ∧ ∃ m σ : ℝ, 0 ≤ σ ∧
        (σ = 0 → 0 ≤ m → Deterministic (G x) ∧
          ∀ᵐ c ∂G x, ∀ t : ℝ≥0, (VE E x c t - WE E c t) ^ 2 = x ^ 2 + 2 * m * t) ∧
        (0 < σ → ∀ S : Set Curve, MeasurableSet S → (∀ᵐ c ∂G x, c ∈ S) →
          (∀ c ∈ S, ∀ T, 0 ≤ T → sT E x c T ≠ ⊤) →
          GapData (G x) E x σ (m + σ ^ 2 / 2 - 2)) := by
  obtain ⟨E',hF,hG,hsub,hC,m,σ,hσ,_,hdet,hgap⟩ :=
    gapData_with_martingales hdil hR hx hEm hEg hEx
  exact ⟨E',hF,hG,hsub,hC,m,σ,hσ,hdet,hgap⟩

end Assemble

end IGBlueprint.Lib.N1_1
