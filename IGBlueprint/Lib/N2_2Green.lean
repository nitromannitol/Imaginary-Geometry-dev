import QuantumZipper.Proofs.GFF.K3.C5Cov

/-!
# Node 2.2, item 3: the Green kernel of the trace complement, for traces of any area

QuantumZipper's node C5 identifies, for a curve-generated Loewner chain whose trace `η[0,T]` has zero area,
the covariance `zeroGFFTestCov (ℍ \ η[0,T]) ρ σ` with `∬ ρ(a) σ(b) V_T(a,b)`, where
`V_T(a,b) = lim G_ℍ(f_t a, f_t b)` as `t` increases to the first swallowing time or `T`. Here the zero-area
hypothesis is removed: a point of the trace is swallowed exactly at its first hitting time
(`swallowTime_eq_of_trace`), so `V_T(a, ·)` vanishes off one point for `a` on the trace and the trace
charges no `V_T`-energy (`lintegral_trace_eq_zero`). The rest is QuantumZipper's proof.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N2_2Green

open QuantumZipper QuantumZipper.K3

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {T : ℝ}

theorem dualNormSq_compl_image_ind (hg : GenTrace W η) (hT : 0 ≤ T) {g : ℂ → ℝ≥0∞} {M : ℝ≥0∞} {R : ℝ}
    (hu : BddDens g M R) (hgH : ∀ z ∉ H, g z = 0) :
    dualNormSq (H \ η '' Icc 0 T) (zeroSpace (H \ η '' Icc 0 T)) (volume.withDensity g) =
      ∫⁻ p, (H \ η '' Icc 0 T).indicator g p.1 * ((H \ η '' Icc 0 T).indicator g p.2 *
        VTe W T p.1 p.2) ∂((volume : Measure ℂ).prod volume) := by
  have hS := hg.countable_bubbleIdx T
  set P := c5Piece W η T hS with hP
  set U := H \ η '' Icc 0 T with hU
  have hPU : ⋃ n, P n = U := iUnion_c5Piece hg hT hS
  have hPsub : ∀ n, P n ⊆ U := c5Piece_subset hg hT hS
  set F : ℕ → ℂ × ℂ → ℝ≥0∞ := fun n p =>
    (P n).indicator g p.1 * ((P n).indicator g p.2 * VTe W T p.1 p.2) with hF
  have hVm := measurable_indicator_VTe hg.contW hg.zeroW T
  have hFm : ∀ n, Measurable (F n) := by
    intro n
    have hPm := (isOpen_c5Piece hg hT hS n).measurableSet
    have : F n = fun p => (P n).indicator g p.1 * ((P n).indicator g p.2 *
        (H ×ˢ H).indicator (fun p : ℂ × ℂ => VTe W T p.1 p.2) p) := by
      funext p
      simp only [F]
      by_cases h1 : p.1 ∈ P n
      · by_cases h2 : p.2 ∈ P n
        · rw [indicator_of_mem (show p ∈ H ×ˢ H from ⟨(hPsub n h1).1, (hPsub n h2).1⟩)]
        · simp [F, indicator_of_notMem h2]
      · simp [F, indicator_of_notMem h1]
    rw [this]
    exact ((hu.meas.indicator hPm).comp measurable_fst).mul
      (((hu.meas.indicator hPm).comp measurable_snd).mul hVm)
  -- pointwise: the sum over pieces is the `U × U` restriction (item 5 for cross terms)
  have hpt : ∀ p : ℂ × ℂ, ∑' n, F n p = U.indicator g p.1 * (U.indicator g p.2 * VTe W T p.1 p.2) := by
    intro p
    by_cases ha : p.1 ∈ U
    · obtain ⟨n0, hn0⟩ := mem_iUnion.1 (hPU ▸ ha : p.1 ∈ ⋃ n, P n)
      rw [tsum_eq_single n0 fun n hn => by
        simp only [F]
        rw [indicator_of_notMem (fun h => hn (c5Piece_eq_of_swallowTime_eq hS h hn0 rfl)),
          zero_mul]]
      simp only [F]
      rw [indicator_of_mem hn0, indicator_of_mem ha]
      by_cases hb : p.2 ∈ P n0
      · rw [indicator_of_mem hb, indicator_of_mem (hPsub n0 hb)]
      · rw [indicator_of_notMem hb, zero_mul, mul_zero]
        by_cases hbU : p.2 ∈ U
        · obtain ⟨m, hm⟩ := mem_iUnion.1 (hPU ▸ hbU : p.2 ∈ ⋃ n, P n)
          rw [VTe_eq_zero_of_mem_c5Piece hg hS (fun h => hb (by rw [h]; exact hm)) hn0 hm, mul_zero,
            mul_zero]
        · rw [indicator_of_notMem hbU, zero_mul, mul_zero]
    · have h0 : ∀ n, F n p = 0 := fun n => by
        simp [F, indicator_of_notMem (fun h => ha (hPsub n h))]
      rw [tsum_congr h0, tsum_zero, indicator_of_notMem ha, zero_mul]
  rw [← hPU, dualNormSq_iUnion_of_pairwise_disjoint P (isOpen_c5Piece hg hT hS)
    (pairwise_disjoint_c5Piece hS)]
  calc ∑' n, dualNormSq (P n) (zeroSpace (P n)) (volume.withDensity g)
      = ∑' n, ∫⁻ p, F n p ∂((volume : Measure ℂ).prod volume) :=
        tsum_congr fun n => dualNormSq_c5Piece bub4Stmt hg hT hS hu n
    _ = ∫⁻ p, ∑' n, F n p ∂((volume : Measure ℂ).prod volume) :=
        (lintegral_tsum fun n => (hFm n).aemeasurable).symm
    _ = ∫⁻ p, U.indicator g p.1 * (U.indicator g p.2 * VTe W T p.1 p.2)
          ∂((volume : Measure ℂ).prod volume) := lintegral_congr hpt
    _ = _ := by rw [hPU]


/-! ### Trace points are swallowed when first hit -/

theorem exists_bound_trace (hg : GenTrace W η) (t : ℝ) : ∃ M : ℝ, ∀ u ∈ Icc 0 t, ‖η u‖ < M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    (hg.cont.mono Icc_subset_Ici_self)
  exact ⟨C + 1, fun u hu => (hC u hu).trans_lt (lt_add_one C)⟩

/-- A point of `ℍ` on the trace is swallowed exactly at its first hitting time. -/
theorem swallowTime_eq_of_trace (hg : GenTrace W η) {a : ℂ} (ha : a ∈ H) {s : ℝ} (hs : 0 ≤ s)
    (has : η s = a) :
    ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ ≤ s ∧ η s₀ = a ∧ swallowTime W a = ENNReal.ofReal s₀ := by
  set S := {u : ℝ | 0 ≤ u ∧ η u = a} with hSdef
  have hSne : S.Nonempty := ⟨s, hs, has⟩
  have hSbdd : BddBelow S := ⟨0, fun u hu => hu.1⟩
  have hScl : IsClosed S := by
    have := hg.cont.preimage_isClosed_of_isClosed isClosed_Ici (isClosed_singleton (x := a))
    convert this using 1
    ext u
    simp [hSdef]
  set s₀ := sInf S with hs₀def
  have hs₀S : s₀ ∈ S := hScl.csInf_mem hSne hSbdd
  have hs₀s : s₀ ≤ s := csInf_le hSbdd ⟨hs, has⟩
  have hfirst : ∀ u, 0 ≤ u → u < s₀ → η u ≠ a := fun u hu hlt heq =>
    (not_le.2 hlt) (csInf_le hSbdd ⟨hu, heq⟩)
  refine ⟨s₀, hs₀S.1, hs₀s, hs₀S.2, le_antisymm ?_ ?_⟩
  · obtain ⟨M, hM⟩ := exists_bound_trace hg s₀
    have hgen := hg.gen s₀ hs₀S.1 M hM
    by_contra hlt
    have hmem : a ∈ H \ fwdHull W s₀ := ⟨ha, fun h => hlt h.2⟩
    rw [hgen] at hmem
    exact (connectedComponentIn_subset _ _ hmem).2 ⟨s₀, ⟨hs₀S.1, le_rfl⟩, hs₀S.2⟩
  · by_contra hlt
    push Not at hlt
    have hne : swallowTime W a ≠ ⊤ := ne_top_of_lt hlt
    set t := (swallowTime W a).toReal with htdef
    have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
    have hsw : swallowTime W a = ENNReal.ofReal t := (ENNReal.ofReal_toReal hne).symm
    have hts : t < s₀ := by
      rw [hsw] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0).1 hlt
    have haK : a ∈ fwdHull W t := ⟨ha, hsw.le⟩
    have hanot : a ∉ η '' Icc 0 t := fun ⟨u, hu, hua⟩ =>
      hfirst u hu.1 (lt_of_le_of_lt hu.2 hts) hua
    set O := connectedComponentIn (H \ η '' Icc 0 t) a with hOdef
    have hO : IsOpen O := (hg.isOpen_compl_image t).connectedComponentIn
    have haO : a ∈ O := mem_connectedComponentIn ⟨ha, hanot⟩
    obtain ⟨M, hM⟩ := exists_bound_trace hg t
    have hgen := hg.gen t ht0 M hM
    have hdisj : Disjoint O (H \ fwdHull W t) := by
      rw [Set.disjoint_left]
      intro z hzO hzM
      rw [hgen] at hzM
      have e1 : O = connectedComponentIn (H \ η '' Icc 0 t) z := connectedComponentIn_eq hzO
      have e2 := connectedComponentIn_eq hzM
      have : a ∈ H \ fwdHull W t := by rw [hgen, e2, ← e1]; exact haO
      exact this.2 haK
    have hmono : H \ fwdHull W s₀ ⊆ H \ fwdHull W t := fun z hz =>
      ⟨hz.1, fun hzK => hz.2 ⟨hzK.1, hzK.2.trans (ENNReal.ofReal_le_ofReal hts.le)⟩⟩
    have htip := hg.tip s₀ hs₀S.1
    rw [hs₀S.2] at htip
    exact Set.disjoint_left.1 (hdisj.closure_right hO) haO (closure_mono hmono htip)

theorem isOpen_H' : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

/-- The `V_T`-energy charged by the trace in the first slot vanishes. -/
theorem lintegral_trace_eq_zero (hg : GenTrace W η) {g₁ g₂ : ℂ → ℝ≥0∞}
    (hm1 : Measurable g₁) (hm2 : Measurable g₂) (h2 : ∀ z ∉ H, g₂ z = 0) :
    ∫⁻ p, (H ∩ η '' Icc 0 T).indicator g₁ p.1 * (g₂ p.2 * VTe W T p.1 p.2)
      ∂((volume : Measure ℂ).prod volume) = 0 := by
  have hKm : MeasurableSet (H ∩ η '' Icc 0 T) := isOpen_H'.measurableSet.inter
    (isCompact_Icc.image_of_continuousOn (hg.cont.mono Icc_subset_Ici_self)).measurableSet
  have hind : ∀ z ∉ H, (H ∩ η '' Icc 0 T).indicator g₁ z = 0 := fun z hz =>
    indicator_of_notMem (fun h => hz h.1) _
  have hmeas := measurable_c5_integrand (T := T) hg.contW hg.zeroW (hm1.indicator hKm) hm2 hind h2
  rw [lintegral_prod_symm _ hmeas.aemeasurable]
  refine (lintegral_congr fun b => ?_).trans lintegral_zero
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  have hnull : (volume : Measure ℂ) {η (swallowTime W b).toReal} = 0 := measure_singleton _
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with a ha
  have ha' : a ≠ η (swallowTime W b).toReal := ha
  by_cases haK : a ∈ H ∩ η '' Icc 0 T
  · rw [indicator_of_mem haK]
    by_cases hb : b ∈ H
    · obtain ⟨s, hs, hsa⟩ := haK.2
      obtain ⟨s₀, h0, hs0s, hηs0, hsw⟩ := swallowTime_eq_of_trace hg haK.1 hs.1 hsa
      by_cases heq : swallowTime W a = swallowTime W b
      · exact absurd (by rw [← heq, hsw, ENNReal.toReal_ofReal h0, hηs0]) ha'
      · rw [VTe_eq_zero_of_swallowTime_ne hg.contW haK.1 hb heq ((min_le_left _ _).trans
          (hsw.le.trans (ENNReal.ofReal_le_ofReal (hs0s.trans hs.2))))]
        simp
    · simp [h2 b hb]
  · simp [indicator_of_notMem haK]

/-- **The dual norm on the trace complement without a zero-area hypothesis.** -/
theorem dualNormSq_compl_image_eq' (hg : GenTrace W η) (hT : 0 ≤ T) {g : ℂ → ℝ≥0∞} {M : ℝ≥0∞}
    {R : ℝ} (hu : BddDens g M R) (hgH : ∀ z ∉ H, g z = 0) :
    dualNormSq (H \ η '' Icc 0 T) (zeroSpace (H \ η '' Icc 0 T)) (volume.withDensity g) =
      ∫⁻ p, g p.1 * (g p.2 * VTe W T p.1 p.2) ∂((volume : Measure ℂ).prod volume) := by
  rw [dualNormSq_compl_image_ind hg hT hu hgH]
  set U := H \ η '' Icc 0 T with hU
  set K := H ∩ η '' Icc 0 T with hK
  have hKm : MeasurableSet K := isOpen_H'.measurableSet.inter
    (isCompact_Icc.image_of_continuousOn (hg.cont.mono Icc_subset_Ici_self)).measurableSet
  have hUm : MeasurableSet U := (hg.isOpen_compl_image T).measurableSet
  have hsplit : ∀ z, g z = U.indicator g z + K.indicator g z := by
    intro z
    by_cases hz : z ∈ H
    · by_cases hzK : z ∈ η '' Icc 0 T
      · rw [indicator_of_notMem (fun h : z ∈ U => h.2 hzK),
          indicator_of_mem (show z ∈ K from ⟨hz, hzK⟩), zero_add]
      · rw [indicator_of_mem (show z ∈ U from ⟨hz, hzK⟩),
          indicator_of_notMem (fun h : z ∈ K => hzK h.2), add_zero]
    · rw [hgH z hz, indicator_of_notMem (fun h : z ∈ U => hz h.1),
        indicator_of_notMem (fun h : z ∈ K => hz h.1), add_zero]
  have hUH : ∀ z ∉ H, U.indicator g z = 0 := fun z hz => indicator_of_notMem (fun h => hz h.1) _
  have hKH : ∀ z ∉ H, K.indicator g z = 0 := fun z hz => indicator_of_notMem (fun h => hz h.1) _
  have step : ∀ f₂ : ℂ → ℝ≥0∞, Measurable f₂ → (∀ z ∉ H, f₂ z = 0) →
      ∫⁻ p, g p.1 * (f₂ p.2 * VTe W T p.1 p.2) ∂((volume : Measure ℂ).prod volume) =
        ∫⁻ p, U.indicator g p.1 * (f₂ p.2 * VTe W T p.1 p.2) ∂((volume : Measure ℂ).prod volume) := by
    intro f₂ hf₂ hf₂H
    have e : ∀ p : ℂ × ℂ, g p.1 * (f₂ p.2 * VTe W T p.1 p.2) =
        U.indicator g p.1 * (f₂ p.2 * VTe W T p.1 p.2) +
          K.indicator g p.1 * (f₂ p.2 * VTe W T p.1 p.2) := fun p => by
      rw [← add_mul, ← hsplit p.1]
    rw [lintegral_congr e, lintegral_add_right _
      (measurable_c5_integrand hg.contW hg.zeroW (hu.meas.indicator hKm) hf₂ hKH hf₂H),
      lintegral_trace_eq_zero hg hu.meas hf₂ hf₂H, add_zero]
  have swap : ∀ f₁ f₂ : ℂ → ℝ≥0∞,
      ∫⁻ p, f₁ p.1 * (f₂ p.2 * VTe W T p.1 p.2) ∂((volume : Measure ℂ).prod volume) =
        ∫⁻ p, f₂ p.1 * (f₁ p.2 * VTe W T p.1 p.2) ∂((volume : Measure ℂ).prod volume) := by
    intro f₁ f₂
    rw [← lintegral_prod_swap]
    refine lintegral_congr fun p => ?_
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [VTe_comm]
    ring
  rw [step g hu.meas hgH, swap (U.indicator g) g, step _ (hu.meas.indicator hUm) hUH]

/-- **C5′, covariance form**, by polarization of `dualNormSq_compl_image_eq`. -/
theorem dualCov_compl_image_eq' (hg : GenTrace W η) (hT : 0 ≤ T)
    {g₁ g₂ : ℂ → ℝ≥0∞} {M₁ M₂ : ℝ≥0∞} {R₁ R₂ : ℝ}
    (hu₁ : BddDens g₁ M₁ R₁) (hu₂ : BddDens g₂ M₂ R₂) (h1 : ∀ z ∉ H, g₁ z = 0)
    (h2 : ∀ z ∉ H, g₂ z = 0) :
    dualCov (H \ η '' Icc 0 T) (zeroSpace (H \ η '' Icc 0 T)) (volume.withDensity g₁)
      (volume.withDensity g₂) = (c5E W T g₁ g₂).toReal := by
  have hW := hg.contW
  have hW0 := hg.zeroW
  have h12 : ∀ z ∉ H, (g₁ + g₂) z = 0 := fun z hz => by simp [h1 z hz, h2 z hz]
  have hN := fun {g : ℂ → ℝ≥0∞} {M : ℝ≥0∞} {R : ℝ} (hu : BddDens g M R)
    (hgH : ∀ z ∉ H, g z = 0) => dualNormSq_compl_image_eq' hg hT hu hgH
  have hfin := fun {g : ℂ → ℝ≥0∞} {M : ℝ≥0∞} {R : ℝ} (hu : BddDens g M R) =>
    dualNormSq_lt_top_of_subset_H hW hW0 (hg.isOpen_compl_image T) diff_subset hu
  unfold dualCov
  rw [← withDensity_add_left hu₁.meas, hN hu₁ h1, hN hu₂ h2, hN (hu₁.add hu₂) h12]
  have hf12 := hfin (hu₁.add hu₂)
  rw [hN (hu₁.add hu₂) h12] at hf12
  have hexp : c5E W T (g₁ + g₂) (g₁ + g₂) =
      c5E W T g₁ g₁ + c5E W T g₁ g₂ + (c5E W T g₁ g₂ + c5E W T g₂ g₂) := by
    rw [c5E_add_left hW hW0 hu₁.meas (hu₁.add hu₂).meas h1 h12,
      c5E_comm g₁ (g₁ + g₂), c5E_comm g₂ (g₁ + g₂),
      c5E_add_left hW hW0 hu₁.meas hu₁.meas h1 h1, c5E_add_left hW hW0 hu₁.meas hu₂.meas h1 h2,
      c5E_comm g₂ g₁]
  show ((c5E W T (g₁ + g₂) (g₁ + g₂)).toReal - (c5E W T g₁ g₁).toReal -
    (c5E W T g₂ g₂).toReal) / 2 = (c5E W T g₁ g₂).toReal
  change c5E W T (g₁ + g₂) (g₁ + g₂) < ⊤ at hf12
  rw [hexp] at hf12 ⊢
  obtain ⟨hab, hbc⟩ := ENNReal.add_lt_top.1 hf12
  obtain ⟨ha, hb⟩ := ENNReal.add_lt_top.1 hab
  obtain ⟨-, hc⟩ := ENNReal.add_lt_top.1 hbc
  rw [ENNReal.toReal_add hab.ne hbc.ne, ENNReal.toReal_add ha.ne hb.ne,
    ENNReal.toReal_add hb.ne hc.ne]
  ring

/-- `c5E` is finite for bounded densities with bounded support in `ℍ`. -/
theorem c5E_lt_top' (hg : GenTrace W η) (hT : 0 ≤ T)
    {g₁ g₂ : ℂ → ℝ≥0∞} {M₁ M₂ : ℝ≥0∞} {R₁ R₂ : ℝ} (hu₁ : BddDens g₁ M₁ R₁)
    (hu₂ : BddDens g₂ M₂ R₂) (h1 : ∀ z ∉ H, g₁ z = 0) (h2 : ∀ z ∉ H, g₂ z = 0) :
    c5E W T g₁ g₂ < ⊤ := by
  have h12 : ∀ z ∉ H, (g₁ + g₂) z = 0 := fun z hz => by simp [h1 z hz, h2 z hz]
  have hf := dualNormSq_lt_top_of_subset_H hg.contW hg.zeroW (hg.isOpen_compl_image T)
    diff_subset (hu₁.add hu₂)
  rw [dualNormSq_compl_image_eq' hg hT (hu₁.add hu₂) h12] at hf
  refine lt_of_le_of_lt (lintegral_mono fun p => ?_) hf
  exact mul_le_mul' (le_self_add) (mul_le_mul' le_add_self le_rfl)

/-- **C5 (deterministic form).** For a curve-generated chain whose trace has zero area,
`zeroGFFTestCov (ℍ \ η[0,T]) ρ σ = ∫∫ ρ(a) σ(b) V_T(a,b)`. -/
theorem zeroGFFTestCov_compl_image_eq' (hg : GenTrace W η) (hT : 0 ≤ T)
    (ρ σ : TestFun H) :
    zeroGFFTestCov (H \ η '' Icc 0 T) ρ.1 σ.1 = ∫ a, ∫ b, ρ.1 a * σ.1 b * VT W T a b := by
  have hW := hg.contW
  have hW0 := hg.zeroW
  have hρc : Continuous ρ.1 := ρ.2.1.continuous
  have hσc : Continuous σ.1 := σ.2.1.continuous
  obtain ⟨M₁, R₁, hp⟩ := bddDens_ofReal_of_hasCompactSupport hρc ρ.2.2.1
  obtain ⟨M₂, R₂, hm0⟩ := bddDens_ofReal_of_hasCompactSupport hρc.neg ρ.2.2.1.neg
  have hm : BddDens (fun z => ENNReal.ofReal (-ρ.1 z)) M₂ R₂ := hm0
  obtain ⟨M₃, R₃, hq⟩ := bddDens_ofReal_of_hasCompactSupport hσc σ.2.2.1
  obtain ⟨M₄, R₄, hn0⟩ := bddDens_ofReal_of_hasCompactSupport hσc.neg σ.2.2.1.neg
  have hn : BddDens (fun z => ENNReal.ofReal (-σ.1 z)) M₄ R₄ := hn0
  have hρH : ∀ z ∉ H, ρ.1 z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (ρ.2.2.2 h)
  have hσH : ∀ z ∉ H, σ.1 z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (σ.2.2.2 h)
  have z1 : ∀ z ∉ H, ENNReal.ofReal (ρ.1 z) = 0 := fun z hz => by simp [hρH z hz]
  have z2 : ∀ z ∉ H, ENNReal.ofReal (-ρ.1 z) = 0 := fun z hz => by simp [hρH z hz]
  have z3 : ∀ z ∉ H, ENNReal.ofReal (σ.1 z) = 0 := fun z hz => by simp [hσH z hz]
  have z4 : ∀ z ∉ H, ENNReal.ofReal (-σ.1 z) = 0 := fun z hz => by simp [hσH z hz]
  have I13 := c5_integral_toReal hW hW0 hp.meas hq.meas z1 z3
    (c5E_lt_top' hg hT hp hq z1 z3).ne
  have I14 := c5_integral_toReal hW hW0 hp.meas hn.meas z1 z4
    (c5E_lt_top' hg hT hp hn z1 z4).ne
  have I23 := c5_integral_toReal hW hW0 hm.meas hq.meas z2 z3
    (c5E_lt_top' hg hT hm hq z2 z3).ne
  have I24 := c5_integral_toReal hW hW0 hm.meas hn.meas z2 z4
    (c5E_lt_top' hg hT hm hn z2 z4).ne
  -- the covariance side
  have hcov : zeroGFFTestCov (H \ η '' Icc 0 T) ρ.1 σ.1 =
      (c5E W T (fun z => ENNReal.ofReal (ρ.1 z)) fun z => ENNReal.ofReal (σ.1 z)).toReal
      - (c5E W T (fun z => ENNReal.ofReal (ρ.1 z)) fun z => ENNReal.ofReal (-σ.1 z)).toReal
      - (c5E W T (fun z => ENNReal.ofReal (-ρ.1 z)) fun z => ENNReal.ofReal (σ.1 z)).toReal
      + (c5E W T (fun z => ENNReal.ofReal (-ρ.1 z)) fun z =>
          ENNReal.ofReal (-σ.1 z)).toReal := by
    unfold zeroGFFTestCov testMeasPos testMeasNeg
    rw [dualCov_compl_image_eq' hg hT hp hq z1 z3,
      dualCov_compl_image_eq' hg hT hp hn z1 z4,
      dualCov_compl_image_eq' hg hT hm hq z2 z3,
      dualCov_compl_image_eq' hg hT hm hn z2 z4]
  -- the integral side
  set F : ℂ × ℂ → ℝ := fun q => ρ.1 q.1 * σ.1 q.2 * (c5Vm W T q).toReal with hF
  have hpt : ∀ a b, ρ.1 a * σ.1 b * VT W T a b = F (a, b) := by
    intro a b
    by_cases hab : (a, b) ∈ H ×ˢ H
    · simp only [F, c5Vm, indicator_of_mem hab, VT]
    · rcases not_and_or.1 hab with h | h
      · simp [F, hρH a h]
      · simp [F, hσH b h]
  have hsplit : F = (((fun q : ℂ × ℂ =>
      (ENNReal.ofReal (ρ.1 q.1)).toReal * ((ENNReal.ofReal (σ.1 q.2)).toReal *
        (c5Vm W T q).toReal))
      - (fun q : ℂ × ℂ => (ENNReal.ofReal (ρ.1 q.1)).toReal *
        ((ENNReal.ofReal (-σ.1 q.2)).toReal * (c5Vm W T q).toReal)))
      - (fun q : ℂ × ℂ => (ENNReal.ofReal (-ρ.1 q.1)).toReal *
        ((ENNReal.ofReal (σ.1 q.2)).toReal * (c5Vm W T q).toReal)))
      + (fun q : ℂ × ℂ => (ENNReal.ofReal (-ρ.1 q.1)).toReal *
        ((ENNReal.ofReal (-σ.1 q.2)).toReal * (c5Vm W T q).toReal)) := by
    funext q
    simp only [F, ENNReal.toReal_ofReal', Pi.add_apply, Pi.sub_apply]
    conv_lhs => rw [← max_zero_sub_max_neg_zero_eq_self (ρ.1 q.1),
      ← max_zero_sub_max_neg_zero_eq_self (σ.1 q.2)]
    ring
  have hFint : Integrable F ((volume : Measure ℂ).prod volume) := by
    rw [hsplit]; exact ((I13.1.sub I14.1).sub I23.1).add I24.1
  calc zeroGFFTestCov (H \ η '' Icc 0 T) ρ.1 σ.1 = ∫ q, F q ∂((volume : Measure ℂ).prod volume) := by
        rw [hcov, hsplit, integral_add' ((I13.1.sub I14.1).sub I23.1) I24.1,
          integral_sub' (I13.1.sub I14.1) I23.1, integral_sub' I13.1 I14.1,
          I13.2, I14.2, I23.2, I24.2]
    _ = ∫ a, ∫ b, F (a, b) := integral_prod F hFint
    _ = ∫ a, ∫ b, ρ.1 a * σ.1 b * VT W T a b := by
        congr 1; funext a; congr 1; funext b; exact (hpt a b).symm


end IGBlueprint.Lib.N2_2Green
