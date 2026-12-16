import IGBlueprint.Lib.N2_2Green3

/-!
# Node 2.2, item 3: the tested Green identity (eq:green)

For a curve-generated chain, `T ≥ 0` and test functions `ρ, σ` on `ℍ`,
`∫₀ᵀ (∫ P_s ρ) (∫ P_s σ) ds = G_ℍ(ρ, σ) − G_{ℍ∖η[0,T]}(ρ, σ)` (`tested_green`), for traces of any area.
The pointwise identity of `N2_2Green2` is integrated against `ρ(a) σ(b)` by Fubini, dominated by
`|ρ(a)| |σ(b)| G_ℍ(a,b)`, whose integral is finite by the time-`0` case of the kernel identity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N2_2Green

open QuantumZipper QuantumZipper.K3

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {T : ℝ}

theorem fwdMap_zero_eq (hW0 : W 0 = 0) {z : ℂ} (hz : z ∈ H) : fwdMap W 0 z = z := by
  have hz0 : z ≠ 0 := fun h => by
    have : (0 : ℝ) < z.im := hz
    rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
  have hex : ∃ u, IsForwardSol W z 0 u := by
    refine ⟨fun _ => z, continuousOn_const, fun t ht => ?_⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    exact ⟨hz0, by simp [hW0]⟩
  unfold fwdMap
  rw [dif_pos hex]
  have := (hex.choose_spec).2 0 ⟨le_rfl, le_rfl⟩
  rw [this.2]; simp [hW0]

theorem mem_Hbar_of_mem_H {z : ℂ} (hz : z ∈ H) : z ∈ Hbar :=
  show (0 : ℝ) ≤ z.im from le_of_lt (show (0 : ℝ) < z.im from hz)

theorem VT_zero (hW : Continuous W) (hW0 : W 0 = 0) {a b : ℂ} (ha : a ∈ H) (hb : b ∈ H)
    (hab : a ≠ b) : VT W 0 a b = greenH a b := by
  rw [VT, VTe_eq_vtKer_of_lt hW ha hb le_rfl (by rw [ENNReal.ofReal_zero]; exact swallowTime_pos hW ha)
    (by rw [ENNReal.ofReal_zero]; exact swallowTime_pos hW hb), vtKer, fwdMap_zero_eq hW0 ha,
    fwdMap_zero_eq hW0 hb, ENNReal.toReal_ofReal (greenH_nonneg (mem_Hbar_of_mem_H ha) (mem_Hbar_of_mem_H hb) hab)]

theorem VT_le_greenH (hW : Continuous W) (hW0 : W 0 = 0) (hT : 0 ≤ T) {a b : ℂ} (ha : a ∈ H)
    (hb : b ∈ H) (hab : a ≠ b) : VT W T a b ≤ greenH a b := by
  have h0 : (0 : ℝ) ∈ vtIdx W T a b := ⟨le_rfl, hT, by rw [ENNReal.ofReal_zero]; exact swallowTime_pos hW ha,
    by rw [ENNReal.ofReal_zero]; exact swallowTime_pos hW hb⟩
  have hle : VTe W T a b ≤ vtKer W 0 a b := iInf₂_le 0 h0
  have hfin : vtKer W 0 a b ≠ ⊤ := ENNReal.ofReal_ne_top
  have := ENNReal.toReal_mono hfin hle
  rw [vtKer, fwdMap_zero_eq hW0 ha, fwdMap_zero_eq hW0 hb,
    ENNReal.toReal_ofReal (greenH_nonneg (mem_Hbar_of_mem_H ha) (mem_Hbar_of_mem_H hb) hab)] at this
  exact this

theorem VT_nonneg (a b : ℂ) : 0 ≤ VT W T a b := ENNReal.toReal_nonneg

theorem ae_ne_diag : ∀ᵐ p ∂((volume : Measure ℂ).prod volume), p.1 ≠ p.2 := by
  have hm : MeasurableSet {p : ℂ × ℂ | p.1 = p.2} := isClosed_diagonal.measurableSet
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [Measure.prod_apply hm]
  have : ∀ a : ℂ, Prod.mk a ⁻¹' {p : ℂ × ℂ | p.1 = p.2} = {a} := fun a => by
    ext b; simp [eq_comm]
  simp [this]

theorem zero_of_notMem_H (ρ : TestFun H) {z : ℂ} (hz : z ∉ H) : ρ.1 z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (ρ.2.2.2 h)

theorem compl_image_zero (hg : GenTrace W η) : H \ η '' Icc 0 0 = H := by
  rw [Icc_self, image_singleton, hg.zero]
  ext z
  simp only [Set.mem_sdiff, mem_singleton_iff, and_iff_left_iff_imp]
  intro hz h
  rw [h] at hz
  exact lt_irrefl 0 (show (0 : ℝ) < (0 : ℂ).im from hz)

/-- `ρ(a) σ(b) V_T(a,b)` through the Borel kernel `c5Vm`. -/
theorem mul_VT_eq (ρ σ : TestFun H) (p : ℂ × ℂ) :
    ρ.1 p.1 * σ.1 p.2 * VT W T p.1 p.2 = ρ.1 p.1 * (σ.1 p.2 * (c5Vm W T p).toReal) := by
  by_cases hp : p ∈ H ×ˢ H
  · rw [c5Vm, indicator_of_mem hp, VT]; ring
  · rcases not_and_or.1 hp with h | h
    · simp [zero_of_notMem_H ρ h]
    · simp [zero_of_notMem_H σ h]

theorem measurable_mul_VT (hW : Continuous W) (hW0 : W 0 = 0) (ρ σ : TestFun H) :
    Measurable fun p : ℂ × ℂ => ρ.1 p.1 * σ.1 p.2 * VT W T p.1 p.2 := by
  have e : (fun p : ℂ × ℂ => ρ.1 p.1 * σ.1 p.2 * VT W T p.1 p.2) =
      fun p => ρ.1 p.1 * (σ.1 p.2 * (c5Vm W T p).toReal) := funext (mul_VT_eq ρ σ)
  rw [e]
  exact (ρ.2.1.continuous.measurable.comp measurable_fst).mul
    ((σ.2.1.continuous.measurable.comp measurable_snd).mul
      (measurable_indicator_VTe hW hW0 T).ennreal_toReal)

/-- The dominating kernel `|ρ(a)| |σ(b)| G_ℍ(a,b)` is integrable. -/
theorem integrable_dom (hg : GenTrace W η) (ρ σ : TestFun H) :
    Integrable (fun p : ℂ × ℂ => |ρ.1 p.1| * (|σ.1 p.2| * (c5Vm W 0 p).toReal))
      ((volume : Measure ℂ).prod volume) := by
  have hρc : Continuous fun z => |ρ.1 z| := continuous_abs.comp ρ.2.1.continuous
  have hσc : Continuous fun z => |σ.1 z| := continuous_abs.comp σ.2.1.continuous
  obtain ⟨M₁, R₁, h1⟩ := bddDens_ofReal_of_hasCompactSupport hρc (ρ.2.2.1.comp_left abs_zero)
  obtain ⟨M₂, R₂, h2⟩ := bddDens_ofReal_of_hasCompactSupport hσc (σ.2.2.1.comp_left abs_zero)
  have z1 : ∀ z ∉ H, ENNReal.ofReal |ρ.1 z| = 0 := fun z hz => by simp [zero_of_notMem_H ρ hz]
  have z2 : ∀ z ∉ H, ENNReal.ofReal |σ.1 z| = 0 := fun z hz => by simp [zero_of_notMem_H σ hz]
  have := (c5_integral_toReal hg.contW hg.zeroW h1.meas h2.meas z1 z2
    (c5E_lt_top' hg le_rfl h1 h2 z1 z2).ne).1
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using this

theorem dom_eq (hW : Continuous W) (hW0 : W 0 = 0) (ρ σ : TestFun H) {p : ℂ × ℂ} (hp : p.1 ≠ p.2) :
    |ρ.1 p.1| * (|σ.1 p.2| * (c5Vm W 0 p).toReal) =
      |ρ.1 p.1| * |σ.1 p.2| * (H ×ˢ H).indicator (fun q : ℂ × ℂ => greenH q.1 q.2) p := by
  by_cases h : p ∈ H ×ˢ H
  · rw [c5Vm, indicator_of_mem h, indicator_of_mem h]
    have := VT_zero hW hW0 h.1 h.2 hp
    rw [VT] at this
    rw [this]; ring
  · rw [c5Vm, indicator_of_notMem h, indicator_of_notMem h]; simp

/-- **The tested Green identity (eq:green)**, for traces of any area. -/
theorem tested_green (hg : GenTrace W η) (hT : 0 ≤ T) (ρ σ : TestFun H) :
    IntervalIntegrable (fun s => (∫ z, pk W s z * ρ.1 z) * ∫ z, pk W s z * σ.1 z) volume 0 T ∧
      ∫ s in (0 : ℝ)..T, (∫ z, pk W s z * ρ.1 z) * (∫ z, pk W s z * σ.1 z) =
        zeroGFFTestCov H ρ.1 σ.1 - zeroGFFTestCov (H \ η '' Icc 0 T) ρ.1 σ.1 := by
  have hW := hg.contW
  have hW0 := hg.zeroW
  set μs : Measure ℝ := volume.restrict (Ioc 0 T) with hμs
  set ν : Measure (ℂ × ℂ) := (volume : Measure ℂ).prod volume with hν
  set F : ℝ × (ℂ × ℂ) → ℝ := fun q =>
    ρ.1 q.2.1 * σ.1 q.2.2 * (pkP W q.1 q.2.1 * pkP W q.1 q.2.2) with hF
  have hpm := measurable_pkP hW
  have hFm : Measurable F :=
    ((ρ.2.1.continuous.measurable.comp (measurable_fst.comp measurable_snd)).mul
      (σ.2.1.continuous.measurable.comp (measurable_snd.comp measurable_snd))).mul
      ((hpm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        (hpm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  -- the section in time at an off-diagonal pair
  have hsec : ∀ p : ℂ × ℂ, p.1 ≠ p.2 →
      Integrable (fun s => F (s, p)) μs ∧
        ∫ s, F (s, p) ∂μs = ρ.1 p.1 * σ.1 p.2 * (VT W 0 p.1 p.2 - VT W T p.1 p.2) ∧
        ∫ s, ‖F (s, p)‖ ∂μs = |ρ.1 p.1| * |σ.1 p.2| * (VT W 0 p.1 p.2 - VT W T p.1 p.2) := by
    intro p hp
    by_cases hH : p.1 ∈ H ∧ p.2 ∈ H
    · obtain ⟨hI, hval⟩ := integral_pk_mul_eq hW hH.1 hH.2 hp hT
      have hIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hI
      have hFeq : ∀ s ∈ Ioc 0 T, F (s, p) = ρ.1 p.1 * σ.1 p.2 * (pk W s p.1 * pk W s p.2) :=
        fun s hs => by simp only [hF, pkP_eq hs.1.le hH.1, pkP_eq hs.1.le hH.2]
      have hnorm : ∀ s ∈ Ioc 0 T, ‖F (s, p)‖ = |ρ.1 p.1| * |σ.1 p.2| * (pk W s p.1 * pk W s p.2) :=
        fun s hs => by
          rw [hFeq s hs, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (pk_mul_nonneg hW hH.1 hH.2 hs.1.le)]
      have hV0 := VT_zero hW hW0 hH.1 hH.2 hp
      refine ⟨?_, ?_, ?_⟩
      · exact IntegrableOn.congr_fun (hIoc.const_mul (ρ.1 p.1 * σ.1 p.2))
          (fun s hs => (hFeq s hs).symm) measurableSet_Ioc
      · rw [setIntegral_congr_fun measurableSet_Ioc hFeq, integral_const_mul,
          ← intervalIntegral.integral_of_le hT, hval, hV0]
      · rw [setIntegral_congr_fun measurableSet_Ioc hnorm, integral_const_mul,
          ← intervalIntegral.integral_of_le hT, hval, hV0]
    · have h0 : ∀ s, F (s, p) = 0 := fun s => by
        rcases not_and_or.1 hH with h | h
        · simp [hF, zero_of_notMem_H ρ h]
        · simp [hF, zero_of_notMem_H σ h]
      have h0' : ρ.1 p.1 * σ.1 p.2 = 0 := by
        rcases not_and_or.1 hH with h | h
        · simp [zero_of_notMem_H ρ h]
        · simp [zero_of_notMem_H σ h]
      have h0'' : |ρ.1 p.1| * |σ.1 p.2| = 0 := by rw [← abs_mul, h0', abs_zero]
      simp only [h0, norm_zero, integral_zero, h0', h0'', zero_mul]
      exact ⟨integrable_zero _ _ _, trivial, trivial⟩
  have hdom := integrable_dom hg ρ σ
  -- integrability on the product
  have hFint : Integrable F (μs.prod ν) := by
    refine (integrable_prod_iff' hFm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_ne_diag] with p hp using (hsec p hp).1
    · refine hdom.mono' (hFm.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable ?_
      filter_upwards [ae_ne_diag] with p hp
      rw [(hsec p hp).2.2, dom_eq hW hW0 ρ σ hp, Real.norm_eq_abs]
      by_cases hH : p ∈ H ×ˢ H
      · rw [indicator_of_mem hH, ← VT_zero hW hW0 hH.1 hH.2 hp]
        have hle1 := VT_le_greenH hW hW0 hT hH.1 hH.2 hp
        have hle2 := VT_zero hW hW0 hH.1 hH.2 hp
        have hle3 : (0 : ℝ) ≤ VT W T p.1 p.2 := VT_nonneg _ _
        have hnn : 0 ≤ |ρ.1 p.1| * |σ.1 p.2| * (VT W 0 p.1 p.2 - VT W T p.1 p.2) :=
          mul_nonneg (by positivity) (by linarith)
        rw [abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      · rcases not_and_or.1 hH with h | h
        · simp [zero_of_notMem_H ρ h]
        · simp [zero_of_notMem_H σ h]
  -- the two kernels are integrable
  have hVint : ∀ T' : ℝ, 0 ≤ T' → Integrable (fun p : ℂ × ℂ => ρ.1 p.1 * σ.1 p.2 * VT W T' p.1 p.2) ν := by
    intro T' hT'
    refine hdom.mono' (measurable_mul_VT hW hW0 ρ σ).aestronglyMeasurable ?_
    filter_upwards [ae_ne_diag] with p hp
    rw [dom_eq hW hW0 ρ σ hp, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (VT_nonneg _ _)]
    by_cases hH : p ∈ H ×ˢ H
    · rw [indicator_of_mem hH]
      exact mul_le_mul_of_nonneg_left (VT_le_greenH hW hW0 hT' hH.1 hH.2 hp) (by positivity)
    · rcases not_and_or.1 hH with h | h
      · simp [zero_of_notMem_H ρ h]
      · simp [zero_of_notMem_H σ h]
  have hcov : ∀ T' : ℝ, 0 ≤ T' → ∫ p, ρ.1 p.1 * σ.1 p.2 * VT W T' p.1 p.2 ∂ν =
      zeroGFFTestCov (H \ η '' Icc 0 T') ρ.1 σ.1 := by
    intro T' hT'
    rw [zeroGFFTestCov_compl_image_eq' hg hT' ρ σ, hν, integral_prod _ (hVint T' hT')]
  -- each time section is a product
  have hslice : ∀ s ∈ Ioc 0 T, ∫ p, F (s, p) ∂ν =
      (∫ z, pk W s z * ρ.1 z) * ∫ z, pk W s z * σ.1 z := by
    intro s hs
    have e1 : ∀ z, pk W s z * ρ.1 z = ρ.1 z * pkP W s z := fun z => by
      by_cases hz : z ∈ H
      · rw [pkP_eq hs.1.le hz, mul_comm]
      · rw [zero_of_notMem_H ρ hz, pkP_of_notMem hz]; ring
    have e2 : ∀ z, pk W s z * σ.1 z = σ.1 z * pkP W s z := fun z => by
      by_cases hz : z ∈ H
      · rw [pkP_eq hs.1.le hz, mul_comm]
      · rw [zero_of_notMem_H σ hz, pkP_of_notMem hz]; ring
    simp_rw [e1, e2]
    rw [hν, ← integral_prod_mul (fun a => ρ.1 a * pkP W s a) (fun b => σ.1 b * pkP W s b)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [hF]; ring
  have hLHS : ∫ s in (0 : ℝ)..T, (∫ z, pk W s z * ρ.1 z) * (∫ z, pk W s z * σ.1 z) =
      ∫ s, ∫ p, F (s, p) ∂ν ∂μs := by
    rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => (hslice s hs).symm
  have hInner : Integrable (fun s => ∫ p, F (s, p) ∂ν) μs := hFint.integral_prod_left
  refine ⟨?_, ?_⟩
  · refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 ?_
    exact IntegrableOn.congr_fun hInner (fun s hs => hslice s hs) measurableSet_Ioc
  rw [hLHS, integral_integral_swap (f := fun s p => F (s, p)) hFint]
  have hpt : (fun p => ∫ s, F (s, p) ∂μs) =ᵐ[ν]
      fun p => ρ.1 p.1 * σ.1 p.2 * VT W 0 p.1 p.2 - ρ.1 p.1 * σ.1 p.2 * VT W T p.1 p.2 := by
    filter_upwards [ae_ne_diag] with p hp
    rw [(hsec p hp).2.1]; ring
  rw [integral_congr_ae hpt, integral_sub (hVint 0 le_rfl) (hVint T hT), hcov 0 le_rfl, hcov T hT,
    compl_image_zero hg]

end IGBlueprint.Lib.N2_2Green
