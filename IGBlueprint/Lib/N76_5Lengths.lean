import IGBlueprint.Lib.N76_5LoopsEarly
import IGBlueprint.Lib.N76_5Shift

/-! The shore lengths of a bead disk scale (piece of 76.5): their law under the disk measure is
a power, finite above `1` by the readings of the wedge and positive by the readings of the disk. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.N765
open IGBlueprint.Lib.N76_4Poisson

instance sfinite_weight (w : ℝ → ℝ) : SFinite (weight volume w) := by
  unfold weight
  infer_instance

abbrev DiskSample := (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) × Fld quantumStrip × ℝ

/-- Move the constant of a disk sample. -/
def shiftC (δ : ℝ) (z : DiskSample) : DiskSample := (z.1, z.2.1, z.2.2 + δ)

theorem locallyIntegrable_axis (B1 B2 : C(ℝ≥0, ℝ)) (c : ℝ) :
    LocallyIntegrable (fun u : ℂ =>
      c - (if 0 ≤ u.re then B1 u.re.toNNReal else B2 (-u.re).toNNReal)) := by
  have hg : Continuous fun u : ℂ => |c| + |B1 |u.re|.toNNReal| + |B2 |u.re|.toNNReal| := by
    fun_prop
  refine hg.locallyIntegrable.mono ?_ (ae_of_all _ fun u => ?_)
  · refine (measurable_const.sub (Measurable.ite
      (measurableSet_le measurable_const Complex.measurable_re) ?_ ?_)).aestronglyMeasurable
    · exact (B1.continuous.comp
        (continuous_real_toNNReal.comp Complex.continuous_re)).measurable
    · exact (B2.continuous.comp
        (continuous_real_toNNReal.comp Complex.continuous_re.neg)).measurable
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := |c| + _ + _) (by positivity)]
    refine (abs_sub _ _).trans ?_
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    split_ifs with h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [abs_of_neg (not_le.1 h)]
      exact le_add_of_nonneg_left (abs_nonneg _)

theorem uncentered_shiftC (δ : ℝ) (z : DiskSample) :
    uncenteredDisk (shiftC δ z) = addConst δ (uncenteredDisk z) := by
  unfold uncenteredDisk addConst shiftC
  dsimp only
  rw [add_assoc]
  congr 1
  have h1 := locallyIntegrable_axis z.1.1 z.1.2 (z.2.2 + δ)
  have h0 := locallyIntegrable_axis z.1.1 z.1.2 z.2.2
  have hc : LocallyIntegrable (fun _ : ℂ => δ) := continuous_const.locallyIntegrable
  refine ContinuousLinearMap.ext fun φ => ?_
  have hi : ∀ f : ℂ → ℝ, LocallyIntegrable f → Integrable fun u => f u * φ u := fun f hf => by
    have := hf.integrable_smul_left_of_hasCompactSupport φ.contDiff.continuous φ.hasCompactSupport
    simpa only [smul_eq_mul, mul_comm] using this
  change (regular quantumStrip _) φ = (regular quantumStrip _) φ + (regular quantumStrip _) φ
  rw [IGBlueprint.Lib.N25_2.regular_apply (h1.locallyIntegrableOn _),
    IGBlueprint.Lib.N25_2.regular_apply (h0.locallyIntegrableOn _),
    IGBlueprint.Lib.N25_2.regular_apply (hc.locallyIntegrableOn _),
    ← integral_add (hi _ h0) (hi _ hc)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  show _ = _
  ring

theorem diskSamples_shift (γ W δ : ℝ) (X : Measure C(ℝ≥0, ℝ)) (G : Measure (Fld quantumStrip))
    [IsProbabilityMeasure X] [IsProbabilityMeasure G] :
    (diskSamples γ W X G).map (shiftC δ)
      = ENNReal.ofReal (Real.exp ((γ/2-W/γ)*δ)) • diskSamples γ W X G := by
  unfold diskSamples
  dsimp only
  set m := γ/2-W/γ
  set μ0 := weight volume (fun c : ℝ => (γ/2)*Real.exp (-m*c)) with hμ0
  have hw : Measurable fun c : ℝ => ENNReal.ofReal ((γ/2)*Real.exp (-m*c)) := by fun_prop
  have h1 : μ0.map (fun c => c + δ) = ENNReal.ofReal (Real.exp (m*δ)) • μ0 := by
    refine Measure.ext fun s hs => ?_
    have hs' : MeasurableSet ((fun c => c + δ) ⁻¹' s) := (measurable_add_const δ) hs
    rw [Measure.map_apply (measurable_add_const δ) hs, Measure.smul_apply, smul_eq_mul, hμ0]
    unfold weight
    rw [withDensity_apply _ hs', withDensity_apply _ hs, ← lintegral_indicator hs',
      ← lintegral_indicator hs, ← lintegral_const_mul _ (hw.indicator hs),
      ← lintegral_add_right_eq_self (μ := volume) (fun y => ENNReal.ofReal (Real.exp (m*δ)) *
        s.indicator (fun c => ENNReal.ofReal ((γ/2)*Real.exp (-m*c))) y) δ]
    refine lintegral_congr fun c => ?_
    have e : ENNReal.ofReal ((γ/2)*Real.exp (-m*c))
        = ENNReal.ofReal (Real.exp (m*δ)) * ENNReal.ofReal ((γ/2)*Real.exp (-m*(c+δ))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm, ← Real.exp_add]
      congr 3
      ring
    by_cases h : c + δ ∈ s
    · rw [indicator_of_mem (show c ∈ (fun c => c + δ) ⁻¹' s from h), indicator_of_mem h]
      exact e
    · rw [indicator_of_notMem (show c ∉ (fun c => c + δ) ⁻¹' s from h), indicator_of_notMem h,
        mul_zero]
  have e2 : shiftC δ = Prod.map id (Prod.map id (fun c => c + δ)) := rfl
  rw [e2, ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap (measurable_add_const δ)),
    ← Measure.map_prod_map _ _ measurable_id (measurable_add_const δ), Measure.map_id,
    Measure.map_id, h1, Measure.prod_smul_right, Measure.prod_smul_right]

/-- A reading of the field which is homogeneous under constants has a power law. -/
theorem disk_scaling {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hdisk : DiskReadings γ W)
    {N : Measure (Fld quantumStrip)} (hN : diskHeightLaw γ W N)
    {F : Fld quantumStrip → ℝ≥0∞} (hF : Measurable F)
    (hom : ∀ (δ : ℝ) k, StripReadings γ k →
      F (addConst δ k) = ENNReal.ofReal (Real.exp (γ*δ/2)) * F k)
    (a : ℝ) (ha : 0 < a) :
    N {k | ENNReal.ofReal a < F k}
      = ENNReal.ofReal (a ^ (-(1 - 2*W/γ^2))) * N {k | 1 < F k} := by
  have hreg := (hdisk.2.2.2 N hN).2
  obtain ⟨X, G, hX, hL, hNeq⟩ := hN
  haveI := hX.1
  haveI := hL.1
  set K := centerDiskAtMedian γ ∘ uncenteredDisk with hKdef
  have hK : Measurable K := hdisk.2.1.comp hdisk.1
  have h0 := hdisk.2.2.1 X G hX hL
  have h1 : ∀ᵐ z ∂diskSamples γ W X G, StripReadings γ (K z) := by
    rw [hNeq] at hreg
    exact (ae_of_ae_map hK.aemeasurable hreg).mono fun z hz => hz.2
  set δ := (2/γ) * Real.log a with hδ
  have hγ0 : γ ≠ 0 := hγ.1.ne'
  have hea : Real.exp (γ*δ/2) = a := by
    rw [show γ*δ/2 = Real.log a by
      rw [hδ, ← mul_assoc, mul_div_cancel₀ (2:ℝ) hγ0, mul_div_cancel_left₀ _ two_ne_zero], Real.exp_log ha]
  have hSm : ∀ b : ℝ≥0∞, MeasurableSet {z | b < F (K z)} := fun b =>
    measurableSet_lt measurable_const (hF.comp hK)
  have hsm : Measurable (shiftC δ) := by
    unfold shiftC
    fun_prop
  have hset : (shiftC δ ⁻¹' {z | ENNReal.ofReal a < F (K z)} : Set DiskSample)
      =ᵐ[diskSamples γ W X G] {z | 1 < F (K z)} := by
    refine eventuallyEq_set.2 ?_
    filter_upwards [h0, h1] with z hz hz'
    have e : F (K (shiftC δ z)) = ENNReal.ofReal a * F (K z) := by
      have e1 : K (shiftC δ z) = addConst δ (K z) := by
        simp only [hKdef, Function.comp_apply, uncentered_shiftC, center_addConst γ δ _ hz]
      rw [e1, hom δ _ hz', hea]
    show ENNReal.ofReal a < F (K (shiftC δ z)) ↔ 1 < F (K z)
    rw [e]
    conv_lhs => lhs; rw [← mul_one (ENNReal.ofReal a)]
    exact ENNReal.mul_lt_mul_iff_right (by simpa using ha) ENNReal.ofReal_ne_top
  have key : (diskSamples γ W X G) {z | 1 < F (K z)}
      = ENNReal.ofReal (Real.exp ((γ/2-W/γ)*δ))
        * (diskSamples γ W X G) {z | ENNReal.ofReal a < F (K z)} := by
    rw [← measure_congr hset, ← Measure.map_apply hsm (hSm _), diskSamples_shift,
      Measure.smul_apply, smul_eq_mul]
  have hNS : ∀ b : ℝ≥0∞, N {k | b < F k} = (diskSamples γ W X G) {z | b < F (K z)} := by
    intro b
    rw [hNeq, Measure.map_apply hK (measurableSet_lt measurable_const hF)]
    rfl
  have hc : a ^ (-(1 - 2*W/γ^2)) * Real.exp ((γ/2-W/γ)*δ) = 1 := by
    rw [Real.rpow_def_of_pos ha, ← Real.exp_add, Real.exp_eq_one_iff]
    rw [hδ]
    field_simp
    ring
  rw [hNS, hNS, key, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _), hc,
    ENNReal.ofReal_one, one_mul]

theorem lmax_addConst (γ δ : ℝ) (k : Fld quantumStrip) (hk : StripReadings γ k) :
    lmax γ (addConst δ k) = ENNReal.ofReal (Real.exp (γ*δ/2)) * lmax γ k := by
  unfold lmax
  rw [fieldLength_addConst γ δ k hk, fieldLength_addConst γ δ k hk]
  exact ((show Monotone fun x : ℝ≥0∞ => ENNReal.ofReal (Real.exp (γ*δ/2)) * x from
    fun _ _ h => by dsimp only; gcongr).map_max).symm

theorem lmin_addConst (γ δ : ℝ) (k : Fld quantumStrip) (hk : StripReadings γ k) :
    lmin γ (addConst δ k) = ENNReal.ofReal (Real.exp (γ*δ/2)) * lmin γ k := by
  unfold lmin
  rw [fieldLength_addConst γ δ k hk, fieldLength_addConst γ δ k hk]
  exact ((show Monotone fun x : ℝ≥0∞ => ENNReal.ofReal (Real.exp (γ*δ/2)) * x from
    fun _ _ h => by dsimp only; gcongr).map_min).symm

theorem fieldLength_pos {γ : ℝ} {k : Fld quantumStrip} (hk : StripReadings γ k) (s : Side) :
    0 < fieldLength γ s k :=
  (hk.2.2.2.2 s).2.2.2.1

theorem lmin_pos_measure {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (hdisk : DiskReadings γ W) {N : Measure (Fld quantumStrip)} (hN : diskHeightLaw γ W N) :
    0 < N {k | 1 < lmin γ k} := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have hsc := disk_scaling hγ hdisk hN (measurable_lmin γ) (lmin_addConst γ)
  have hreg := (hdisk.2.2.2 N hN).2
  have hz : N {k | 0 < lmin γ k} = 0 := by
    refine measure_mono_null (t := ⋃ n : ℕ, {k | ENNReal.ofReal (1/(n+1)) < lmin γ k})
      (fun k (hk : 0 < lmin γ k) => ?_) (measure_iUnion_null fun n => ?_)
    · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hk.ne'
      refine mem_iUnion.2 ⟨n, lt_of_le_of_lt ?_ hn⟩
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp
      · rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_eq_one_div]
        exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (by simp))
    · rw [hsc _ (by positivity), h0, mul_zero]
  have hall : ∀ᵐ k ∂N, 0 < lmin γ k :=
    hreg.mono fun k hk => lt_min (fieldLength_pos hk.2 _) (fieldLength_pos hk.2 _)
  have hN0 : N = 0 := by
    refine Measure.measure_univ_eq_zero.1 (le_antisymm ?_ bot_le)
    refine (measure_mono fun k _ => ?_).trans
      ((measure_union_le {k | 0 < lmin γ k} {k | ¬0 < lmin γ k}).trans
        (by rw [hz, ae_iff.1 hall, add_zero]))
    exact em (0 < lmin γ k)
  have hdisk1 := hdisk.1
  have hdisk2 := hdisk.2.1
  obtain ⟨X, G, hX, hL, hNeq⟩ := hN
  haveI := hX.1
  haveI := hL.1
  rw [hN0] at hNeq
  have h2 := (Measure.map_eq_zero_iff (hdisk2.comp hdisk1).aemeasurable).1 hNeq.symm
  have h3 := congrArg (fun μ : Measure DiskSample => μ univ) h2
  unfold diskSamples at h3
  dsimp only at h3
  rw [← univ_prod_univ, Measure.prod_prod, ← univ_prod_univ, Measure.prod_prod, ← univ_prod_univ,
    Measure.prod_prod] at h3
  simp only [measure_univ, one_mul, Measure.coe_zero, Pi.zero_apply] at h3
  unfold weight at h3
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_eq_zero_iff (by fun_prop)] at h3
  obtain ⟨c, hc⟩ := h3.exists
  have : 0 < (γ/2)*Real.exp (-(γ/2-W/γ)*c) := mul_pos (by linarith [hγ.1]) (Real.exp_pos _)
  exact (ENNReal.ofReal_pos.2 this).ne' hc

theorem poisson_lower_tail (M : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∑ n ∈ Finset.range (M+1), Real.exp (-x) * x ^ n / n.factorial < 1/2 := by
  have h : Tendsto (fun x : ℝ => ∑ n ∈ Finset.range (M+1),
      Real.exp (-x) * x ^ n / n.factorial) atTop (𝓝 (∑ n ∈ Finset.range (M+1), 0)) := by
    refine tendsto_finsetSum _ fun n _ => ?_
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).div_const (n.factorial : ℝ)
    rw [zero_div] at this
    exact this.congr fun x => by rw [mul_comm]
  rw [Finset.sum_const_zero] at h
  exact h.eventually (gt_mem_nhds (by norm_num))

theorem lmax_finite_measure {γ : ℝ} {P : Measure BeadSequence} [IsProbabilityMeasure P]
    {N : Measure (Fld quantumStrip)} [SigmaFinite N]
    (hpois : PoissonCounts P beadMeasure ((volume.restrict (Ioi (0:ℝ))).prod N))
    (hw : wedgeReadings γ P) : N {k | 1 < lmax γ k} < ⊤ := by
  set ν := (volume.restrict (Ioi (0:ℝ))).prod N with hν
  refine lt_top_iff_ne_top.2 fun htop => ?_
  set S : BeadSequence → ℝ≥0∞ := fun D =>
    sideMass γ D .left (Ioo 0 1) + sideMass γ D .right (Ioo 0 1) with hS
  have hfin : ∀ᵐ D ∂P, S D < ⊤ := by
    filter_upwards [show ∀ᵐ D ∂P, _ from hw] with D hD
    exact ENNReal.add_lt_top.2 ⟨hD.2 1 one_pos _, hD.2 1 one_pos _⟩
  have hM : ∃ M : ℕ, (2:ℝ≥0∞)⁻¹ < P {D | S D ≤ M} := by
    have hmono : Monotone fun M : ℕ => {D | S D ≤ (M:ℝ≥0∞)} := fun a b hab D (hD : S D ≤ a) =>
      show S D ≤ b from hD.trans (by exact_mod_cast hab)
    have hU : P (⋃ M : ℕ, {D | S D ≤ M}) = 1 := by
      rw [← measure_univ (μ := P)]
      refine measure_congr (eventuallyEq_univ.2 ?_)
      filter_upwards [hfin] with D hD
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hD.ne
      exact mem_iUnion.2 ⟨n, hn.le⟩
    rw [hmono.measure_iUnion] at hU
    exact lt_iSup_iff.1 (hU ▸ ENNReal.inv_lt_one.2 (by norm_num))
  obtain ⟨M, hM⟩ := hM
  obtain ⟨x0, hx0⟩ := eventually_atTop.1 (poisson_lower_tail M)
  have hE : MeasurableSet {k : Fld quantumStrip | 1 < lmax γ k} :=
    measurableSet_lt measurable_const (measurable_lmax γ)
  obtain ⟨B, hBm, hBs, hBr, hBt⟩ := Measure.exists_subset_measure_lt_top (μ := N) hE
    (r := ENNReal.ofReal (max x0 0)) (htop ▸ ENNReal.ofReal_lt_top)
  set A : Set (ℝ × Fld quantumStrip) := Ioo 0 1 ×ˢ B with hA
  have hAm : MeasurableSet A := measurableSet_Ioo.prod hBm
  have hνA : ν A = N B := by
    rw [hA, hν, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2 Ioo_subset_Ioi_self, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul]
  have hcount : ∀ D, beadMeasure D A ≤ S D := by
    intro D
    rw [beadMeasure_apply D hAm, hS]
    dsimp only
    unfold sideMass
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun n => ?_
    by_cases h : ((D n).1, (D n).2.field) ∈ A
    · rw [indicator_of_mem h, if_pos h.1, if_pos h.1, Pi.one_apply]
      have h2 : 1 < lmax γ (D n).2.field := hBs h.2
      exact h2.le.trans (max_le (le_add_right le_rfl) (le_add_left le_rfl))
    · rw [indicator_of_notMem h]
      exact bot_le
  have h1 := counts_one hpois hAm (by rw [hνA]; exact hBt)
  have hm : Measurable fun D => beadMeasure D A :=
    (Measure.measurable_coe hAm).comp measurable_beadMeasure
  have h2 : P {D | S D ≤ M} ≤ countLaw (N B) (Iic (M:ℝ≥0∞)) := by
    rw [← hνA, ← h1, Measure.map_apply hm measurableSet_Iic]
    exact measure_mono fun D hD => (hcount D).trans hD
  have h3 : countLaw (N B) (Iic (M:ℝ≥0∞)) < (2:ℝ≥0∞)⁻¹ := by
    set x := (N B).toReal with hx
    have hxx : x0 ≤ x := by
      have := ENNReal.toReal_strict_mono hBt.ne hBr
      rw [ENNReal.toReal_ofReal (le_max_right _ _)] at this
      exact (le_max_left _ _).trans this.le
    have e : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' Iic (M:ℝ≥0∞) = ↑(Finset.range (M+1)) := by
      ext n
      simp [Nat.lt_succ_iff]
    unfold countLaw
    rw [Measure.map_apply (measurable_of_countable _) measurableSet_Iic, e,
      ← sum_measure_singleton]
    simp only [poissonMeasure_singleton, ENNReal.coe_toNNReal_eq_toReal, ← hx]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => by
      have : (0:ℝ) ≤ x := ENNReal.toReal_nonneg
      positivity), show (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (hx0 x hxx)
  exact lt_irrefl _ (hM.trans_le (h2.trans h3.le))

/-- The shore lengths of a bead disk scale, from the readings of the disk and of the wedge. -/
theorem wedge_diskLengths_of (h : ∀ γ W : ℝ, γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ^2/2) →
    DiskReadings γ W ∧ ∀ M : Measure BeadSequence, quantumWedge γ W M → wedgeReadings γ M) :
    WedgeDiskLengths := by
  intro γ W hγ hW P N hP hN hpois
  obtain ⟨hdisk, hw⟩ := h γ W hγ hW
  haveI := hP.1
  haveI := (hdisk.2.2.2 N hN).1
  have hg2 : (0:ℝ) < γ^2 := by have := hγ.1; positivity
  refine ⟨1 - 2*W/γ^2, ⟨?_, ?_⟩, inferInstance, ?_, ?_, ?_, ?_⟩
  · have : 2*W/γ^2 < 1 := (div_lt_one hg2).2 (by linarith [hW.2])
    linarith
  · have : 0 < 2*W/γ^2 := div_pos (by linarith [hW.1]) hg2
    linarith
  · exact disk_scaling hγ hdisk hN (measurable_lmin γ) (lmin_addConst γ)
  · exact disk_scaling hγ hdisk hN (measurable_lmax γ) (lmax_addConst γ)
  · exact lmax_finite_measure hpois (hw P hP)
  · exact lmin_pos_measure hγ hW hdisk hN

end IGBlueprint.N765
