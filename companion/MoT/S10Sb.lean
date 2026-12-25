import IGBlueprint.Lib.N27_1TotalField
import MoT.S10Sa
import MoT.S10Bridge
import MoT.S10Def

/-!
# S10, slit field, part b: the slit field of a random driver

`slitField γ W T G`, paired with a test, equals almost surely the pairing of the field
`Y2f = 𝔥_T + X ∘ f_T` of the zipper library, `X = smp ∘ G`; for a fixed driver and for an independent one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsAdmissibleH Hbar FieldSample pairRaw revMap hTrev h0rev Qc)
open QuantumZipper.CharFun (Wof Y2f tdens Fm hTm)
open MoT.S03F1 (kerH IsFree)
open scoped NNReal ENNReal Real

local notation "ℍu" => QuantumZipper.H

namespace MoT.S10

section det
variable {γ : ℝ} {W : ℝ → ℝ} {T : ℝ}

theorem slit_conf (hW : Continuous W) (hT : 0 ≤ T) : DifferentiableOn ℂ (revMap W T) (points hWin) ∧
    InjOn (revMap W T) (points hWin) ∧ MapsTo (revMap W T) (points hWin) (points hWin) :=
  ⟨QuantumZipper.differentiableOn_revMap W hW hT, QuantumZipper.injOn_revMap W hW hT, fun z hz =>
    lt_of_lt_of_le (show 0 < z.im from hz) (QuantumZipper.im_le_im_revMap W hW z hz hT)⟩

theorem logMean_cont (γ : ℝ) : ContinuousOn (logMean γ) {z : ℂ | z ≠ 0} :=
  continuousOn_const.mul (continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 hz)

theorem H_ne {z : ℂ} (hz : z ∈ ℍu) : z ≠ 0 := fun h => by
  have h1 : (0 : ℝ) < z.im := hz
  rw [h] at h1; exact lt_irrefl _ h1

theorem logMean_lint (γ : ℝ) : LocallyIntegrableOn (logMean γ) (points hWin) :=
  ((logMean_cont γ).mono fun _ hz => H_ne hz).locallyIntegrableOn hWin.isOpen.measurableSet

theorem hTrev_eq (hγ : 0 < γ) (z : ℂ) : hTrev (γ ^ 2) W T z =
    corr γ (revMap W T) z + logMean γ (revMap W T z) := by
  rw [hTrev, h0rev, Real.sqrt_sq hγ.le, corr, logMean, Q]; ring

/-- **The slit field on a test**, with a push of tests that satisfies the change of variables. -/
theorem slit_rule (hγ : 0 < γ) (hW : Continuous W) (hT : 0 ≤ T) : ∃ Pu : HTest → HTest,
    (∀ φ, tsupport (Pu φ : ℂ → ℝ) ⊆ revMap W T '' ℍu) ∧
    (∀ (h : HField) (φ : HTest), slitField γ W T h φ = h (Pu φ) + ∫ z, hTrev (γ ^ 2) W T z * φ z) ∧
    (∀ (a : ℂ → ℝ) (φ : HTest), ∫ y, a y * Pu φ y = ∫ z, a (revMap W T z) * φ z) ∧
    ∀ (φ : HTest), ∀ z ∈ ℍu, Pu φ (revMap W T z) * ‖deriv (revMap W T) z‖ ^ 2 = φ z := by
  obtain ⟨hd, hi, hm⟩ := slit_conf hW hT
  have hc : Conf (revMap W T) hWin hWin := ⟨hd, hi, hm⟩
  have hgc : ContinuousOn (fun z => logMean γ (revMap W T z)) (points hWin) :=
    (logMean_cont γ).comp hd.continuousOn fun z hz => H_ne (hm hz)
  obtain ⟨Pu, h1, h2, h3, h4⟩ := Lib.N4_6FieldCompose.pullAdd_rule (U := hWin) hd hi hm
    ((hc.corr_cont γ).add hgc)
  refine ⟨Pu, h1, fun h φ => ?_, h3, h4⟩
  rw [slitField, chg, Lib.N27_1.TotalField.pullAdd_add_regular hd hi hm (hc.corr_cont γ) hgc (logMean_lint γ)]
  refine (h2 h φ).trans ?_
  congr 1
  exact integral_congr_ae (ae_of_all _ fun z => congrArg (· * φ z) (hTrev_eq hγ z).symm)

/-- The push of the density. -/
theorem map_dens (hW : Continuous W) (hT : 0 ≤ T) {φ ψ : HTest} (hs : tsupport (ψ : ℂ → ℝ) ⊆ revMap W T '' ℍu)
    (h : ∀ z ∈ ℍu, ψ (revMap W T z) * ‖deriv (revMap W T) z‖ ^ 2 = φ z) (hm : Measurable (revMap W T)) :
    (dens φ).map (revMap W T) = dens ψ := by
  classical
  obtain ⟨hd, hi, -⟩ := slit_conf hW hT
  have hH : MeasurableSet ℍu := hWin.isOpen.measurableSet
  have hder : ∀ y ∈ ℍu, HasFDerivWithinAt (revMap W T) (fderiv ℝ (revMap W T) y) ℍu y := fun y hy =>
    ((hd.differentiableAt (hWin.isOpen.mem_nhds hy)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  ext A hA
  rw [Measure.map_apply hm hA, dens, dens, withDensity_apply _ hA, withDensity_apply _ (hm hA),
    ← lintegral_indicator hA, ← lintegral_indicator (hm hA)]
  have e1 : ∫⁻ z, (revMap W T ⁻¹' A).indicator (fun z => ENNReal.ofReal (φ z)) z =
      ∫⁻ z in ℍu, (revMap W T ⁻¹' A).indicator (fun z => ENNReal.ofReal (φ z)) z := by
    rw [← lintegral_indicator hH]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ ℍu
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, indicator_apply, φ.zero_on_compl hz]; simp
  have hIm : MeasurableSet (revMap W T '' ℍu) :=
    (SmallGammaGeodesics.CC.isOpen_image_conf hWin.isOpen hd hi).measurableSet
  have e2 : ∫⁻ y, A.indicator (fun y => ENNReal.ofReal (ψ y)) y =
      ∫⁻ y in revMap W T '' ℍu, A.indicator (fun y => ENNReal.ofReal (ψ y)) y := by
    rw [← lintegral_indicator hIm]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ revMap W T '' ℍu
    · rw [indicator_of_mem hy]
    · have : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hs h)
      rw [indicator_of_notMem hy, indicator_apply, this]; simp
  rw [e1, e2, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hH hder hi]
  refine setLIntegral_congr_fun hH fun z hz => ?_
  show _ = ENNReal.ofReal |(fderiv ℝ (revMap W T) z).det| * A.indicator (fun y => ENNReal.ofReal (ψ y)) (revMap W T z)
  rw [QuantumZipper.abs_det_fderiv_eq_normSq (hd.differentiableAt (hWin.isOpen.mem_nhds hz))]
  by_cases hA' : revMap W T z ∈ A
  · rw [indicator_of_mem hA', indicator_of_mem (show z ∈ revMap W T ⁻¹' A from hA'),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← h z hz, mul_comm]
  · rw [indicator_of_notMem hA', indicator_of_notMem (show z ∉ revMap W T ⁻¹' A from hA'), mul_zero]

end det

/-- A test of our library as a test of the zipper library. -/
def tf (φ : HTest) : QuantumZipper.TestFun ℍu := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField} {γ T : ℝ}

/-- **Fixed driver.** -/
theorem slit_fixed (hG : IsFree hWin kerH P G) (hm : Measurable G) (hγ : 0 < γ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, ℝ)) (φ : HTest) :
    ∀ᵐ ω ∂P, slitField γ (Wof (γ ^ 2) T hT f) T (G ω) φ = pairRaw (Y2f (γ ^ 2) T hT f (smp (G ω))) φ := by
  have := hG.prob
  have hW := QuantumZipper.CharFun.continuous_Wof (γ ^ 2) T hT f
  have hrm := QuantumZipper.CharFun.measurable_revMap_Wof (γ ^ 2) T hT f
  obtain ⟨Pu, h1, h2, h3, h4⟩ := slit_rule hγ hW hT
  have hn : ∀ z ∈ ℍu, (-Pu φ : HTest) (revMap (Wof (γ ^ 2) T hT f) T z) *
      ‖deriv (revMap (Wof (γ ^ 2) T hT f) T) z‖ ^ 2 = (-φ : HTest) z := fun z hz => by
    show -(Pu φ _) * _ = -(φ z)
    rw [← h4 φ z hz]; ring
  have hs : tsupport ((-Pu φ : HTest) : ℂ → ℝ) ⊆ revMap (Wof (γ ^ 2) T hT f) T '' ℍu := by
    have e : ((-Pu φ : HTest) : ℂ → ℝ) = -(Pu φ : ℂ → ℝ) := rfl
    rw [e, tsupport_neg]; exact h1 φ
  have d1 := map_dens hW hT (h1 φ) (h4 φ) hrm
  have d2 := map_dens hW hT hs hn hrm
  filter_upwards [QuantumZipper.CharFun.cond_Y2f (γ ^ 2) T hT (smp_free hG hm) (tf φ) f,
    smp_pairRaw hG (Pu φ)] with ω k1 k2
  have e1 : pairRaw (Y2f (γ ^ 2) T hT f (smp (G ω))) φ = _ := k1
  rw [e1, h2, ← k2]
  have e2 : QuantumZipper.CharFun.Xfun (γ ^ 2) (Wof (γ ^ 2) T hT f) T (tf φ).1 =
      ∫ z, hTrev (γ ^ 2) (Wof (γ ^ 2) T hT f) T z * φ z :=
    integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  rw [e2, add_comm]
  congr 1
  have e3 : (tdens (tf φ).1).map (revMap (Wof (γ ^ 2) T hT f) T) = dens (Pu φ) := d1
  have e4 : (tdens fun z => -(tf φ).1 z).map (revMap (Wof (γ ^ 2) T hT f) T) = dens (-Pu φ : HTest) := d2
  rw [e3, e4]; rfl

/-- Joint measurability in the driver and the field. -/
theorem measurable_slit (hγ : 0 < γ) (hT : 0 ≤ T) (φ : HTest) :
    Measurable fun p : C(Icc (0 : ℝ) T, ℝ) × HField => slitField γ (Wof (γ ^ 2) T hT p.1) T p.2 φ := by
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he0 : ∀ n, 0 < e n := fun n => by positivity
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hF := QuantumZipper.CharFun.measurable_Fm (γ ^ 2) T hT
  have hA : ∀ n, Measurable fun p : C(Icc (0 : ℝ) T, ℝ) × HField =>
      ∫ z, p.2 (mb (e n) (Fm (γ ^ 2) T hT (p.1, z))) * φ z := fun n => by
    have h1 : Measurable fun q : (C(Icc (0 : ℝ) T, ℝ) × HField) × ℂ => (Fm (γ ^ 2) T hT (q.1.1, q.2), q.1.2) :=
      (hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst)
    have h2 : Measurable fun q : (C(Icc (0 : ℝ) T, ℝ) × HField) × ℂ =>
        q.1.2 (mb (e n) (Fm (γ ^ 2) T hT (q.1.1, q.2))) := (measurable_mb (he0 n)).comp h1
    exact (h2.mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hB : Measurable fun p : C(Icc (0 : ℝ) T, ℝ) × HField => ∫ z, hTm (γ ^ 2) T hT (p.1, z) * φ z := by
    have h1 : Measurable fun q : (C(Icc (0 : ℝ) T, ℝ) × HField) × ℂ => hTm (γ ^ 2) T hT (q.1.1, q.2) :=
      (QuantumZipper.CharFun.measurable_hTm (γ ^ 2) T hT).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact (h1.mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  refine measurable_of_tendsto_metrizable (fun n => (hA n).add hB) (tendsto_pi_nhds.2 fun p => ?_)
  have hW := QuantumZipper.CharFun.continuous_Wof (γ ^ 2) T hT p.1
  obtain ⟨Pu, -, h2, h3, -⟩ := slit_rule hγ hW hT
  have h5 := tendsto_mb p.2 (Pu φ) he0 he
  have e1 : ∀ n, ∫ y, Pu φ y * p.2 (mb (e n) y) = ∫ z, p.2 (mb (e n) (Fm (γ ^ 2) T hT (p.1, z))) * φ z := by
    intro n
    refine Eq.trans ?_ (h3 (fun y => p.2 (mb (e n) y)) φ)
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  simp_rw [e1] at h5
  have e2 : ∫ z, hTm (γ ^ 2) T hT (p.1, z) * φ z = ∫ z, hTrev (γ ^ 2) (Wof (γ ^ 2) T hT p.1) T z * φ z := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show hTm (γ ^ 2) T hT (p.1, z) * φ z = _
    by_cases hz : z ∈ ℍu
    · rw [QuantumZipper.CharFun.hTm_eq (γ ^ 2) T hT p.1 hz]
    · have h0 : φ z = 0 := φ.zero_on_compl hz
      simp only [h0, mul_zero]
  rw [h2, ← e2]
  exact h5.add_const _

/-- **Independent random driver.** -/
theorem slit_random (hG : IsFree hWin kerH P G) (hm : Measurable G) (hγ : 0 < γ) (hT : 0 ≤ T)
    {g : Ω → C(Icc (0 : ℝ) T, ℝ)} (hg : Measurable g) (hi : IndepFun g G P) (φ : HTest) :
    ∀ᵐ ω ∂P, slitField γ (Wof (γ ^ 2) T hT (g ω)) T (G ω) φ =
      pairRaw (Y2f (γ ^ 2) T hT (g ω) (smp (G ω))) φ := by
  have := hG.prob
  have h1 : Measurable fun p : C(Icc (0 : ℝ) T, ℝ) × HField => (p.1, smp p.2) :=
    measurable_fst.prodMk ((measurable_pi_iff.2 fun μ => measurable_smp μ).comp measurable_snd)
  have h2 : Measurable fun p : C(Icc (0 : ℝ) T, ℝ) × HField => pairRaw (Y2f (γ ^ 2) T hT p.1 (smp p.2)) φ := by
    have h := (QuantumZipper.CharFun.measurable_pair_Y2f (γ ^ 2) T hT (tf φ)).comp h1
    exact h
  have hE := measurableSet_eq_fun (measurable_slit hγ hT φ) h2
  have h3 := QuantumZipper.CharFun.ae_indep (P := P) hg hm hi hE
  exact h3 fun f => slit_fixed hG hm hγ hT f φ

end MoT.S10
