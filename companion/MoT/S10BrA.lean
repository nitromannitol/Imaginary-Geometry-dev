import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.S76QuantumData
import Mathlib

/-!
# S10, bridge, part A: smooth averages of an admissible measure

`mol μ ε` is the law of `t + ε(i + u)`, `t ~ μ`, `u` from a fixed smooth bump law. For an admissible measure
`μ` (`QuantumZipper.IsAdmissibleH`) and `ε > 0` it has a smooth density `molD μ ε` with compact support in
the open half-plane; `molT` is this density as a test. (Same construction as `QuantumZipper.TReg.moll`,
there only for circles.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsAdmissibleH Hbar H)
open QuantumZipper.TReg (psi1 psiE beta cpl measurable_cpl)
open scoped NNReal ENNReal Real

namespace MoT.S10

/-- A smooth function with compact support in the window is read correctly as a test. -/
theorem asTest_coe {U : Window} {g : ℂ → ℝ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ points U) (z : ℂ) : asTest U g z = g z := by
  have h : ∃ ψ : Test U, ∀ z, ψ z = g z := ⟨⟨g, hd, hc, hs⟩, fun _ => rfl⟩
  exact Classical.epsilon_spec (p := fun ψ : Test U => ∀ z, ψ z = g z) h z

theorem points_hWin : points hWin = QuantumZipper.H := rfl

/-- The law of `t + ε(i+u)`. -/
def mol (μ : Measure ℂ) (ε : ℝ) : Measure ℂ := (μ.prod beta).map (cpl ε)

/-- Its density. -/
def molD (μ : Measure ℂ) (ε : ℝ) (x : ℂ) : ℝ := ∫ t, psiE ε (x - (t + (ε : ℂ) * Complex.I)) ∂μ

/-- The density as a test. -/
def molT (μ : Measure ℂ) (ε : ℝ) : HTest := asTest hWin (molD μ ε)

variable {μ : Measure ℂ} {ε : ℝ}

instance [IsFiniteMeasure μ] : IsFiniteMeasure (mol μ ε) := by unfold mol; infer_instance

theorem mol_univ [IsFiniteMeasure μ] : mol μ ε univ = μ univ := by
  rw [mol, Measure.map_apply (measurable_cpl ε) MeasurableSet.univ, preimage_univ,
    ← univ_prod_univ, Measure.prod_prod, (measure_univ : QuantumZipper.TReg.beta univ = 1), mul_one]

theorem mol_zero [IsFiniteMeasure μ] : mol μ 0 = μ := by
  have : cpl 0 = (Prod.fst : ℂ × ℂ → ℂ) := by funext p; simp [cpl]
  rw [mol, this, measurePreserving_fst.map_eq]

theorem molD_nonneg (x : ℂ) : 0 ≤ molD μ ε x :=
  integral_nonneg fun _ => QuantumZipper.TReg.psiE_nonneg _

theorem molD_eq_convolution (μ : Measure ℂ) (ε : ℝ) :
    molD μ ε = convolution (fun _ : ℂ => (1 : ℝ)) (psiE ε) (ContinuousLinearMap.lsmul ℝ ℝ)
      (μ.map (· + (ε : ℂ) * Complex.I)) := by
  funext x
  have hc : Continuous fun t => psiE ε (x - t) :=
    (QuantumZipper.TReg.psiE_continuous ε).comp (continuous_const.sub continuous_id)
  simp only [molD, convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul, one_mul]
  rw [integral_map (measurable_add_const _).aemeasurable hc.aestronglyMeasurable]

theorem molD_contDiff [IsFiniteMeasure μ] (hε : ε ≠ 0) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (molD μ ε) := by
  rw [molD_eq_convolution]
  exact (QuantumZipper.TReg.psiE_hasCompactSupport hε).contDiff_convolution_right _
    (locallyIntegrable_const _) (QuantumZipper.TReg.psiE_contDiff ε)

theorem molD_continuous [IsFiniteMeasure μ] (hε : ε ≠ 0) : Continuous (molD μ ε) :=
  (molD_contDiff hε).continuous

theorem molD_eq_zero {R : ℝ} (hμ : ∀ᵐ t ∂μ, 0 ≤ t.im ∧ ‖t‖ ≤ R) (hε : 0 < ε) {x : ℂ}
    (hx : x ∉ {z : ℂ | ε / 2 ≤ z.im} ∩ Metric.closedBall 0 (R + 2 * ε)) : molD μ ε x = 0 := by
  unfold molD
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hμ] with t ht
  refine QuantumZipper.TReg.psiE_eq_zero hε ?_
  by_contra hlt
  push Not at hlt
  apply hx
  have hc : ‖(ε : ℂ) * Complex.I‖ = ε := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  refine ⟨?_, ?_⟩
  · have him : |(x - (t + ε * Complex.I)).im| ≤ ‖x - (t + ε * Complex.I)‖ :=
      Complex.abs_im_le_norm _
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.I_re, mul_zero, mul_one, add_zero] at him
    show ε / 2 ≤ x.im
    have := (abs_le.1 (him.trans hlt.le)).1
    linarith [ht.1]
  · rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖x‖ = ‖(x - (t + ε * Complex.I)) + t + ε * Complex.I‖ := by ring_nf
      _ ≤ ‖x - (t + ε * Complex.I)‖ + ‖t‖ + ‖(ε : ℂ) * Complex.I‖ := norm_add₃_le
      _ ≤ R + 2 * ε := by rw [hc]; linarith [ht.2]

theorem molD_tsupport {R : ℝ} (hμ : ∀ᵐ t ∂μ, 0 ≤ t.im ∧ ‖t‖ ≤ R) (hε : 0 < ε) :
    tsupport (molD μ ε) ⊆ {z : ℂ | ε / 2 ≤ z.im} ∩ Metric.closedBall 0 (R + 2 * ε) := by
  refine closure_minimal (fun x hx => ?_)
    ((isClosed_le continuous_const Complex.continuous_im).inter Metric.isClosed_closedBall)
  by_contra h
  exact hx (molD_eq_zero hμ hε h)

/-- An admissible measure lives in a half-disk. -/
theorem adm_bdd (hμ : IsAdmissibleH μ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ t ∂μ, 0 ≤ t.im ∧ ‖t‖ ≤ R := by
  obtain ⟨-, ⟨K, hK, hKH, hKc⟩, -⟩ := hμ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hae : ∀ᵐ t ∂μ, t ∈ K := mem_ae_iff.2 hKc
  refine ⟨max R 0, le_max_right _ _, hae.mono fun t ht => ⟨hKH ht, ?_⟩⟩
  exact (mem_closedBall_zero_iff.1 (hR ht)).trans (le_max_left _ _)

theorem molT_coe (hμ : IsAdmissibleH μ) (hε : 0 < ε) (z : ℂ) : molT μ ε z = molD μ ε z := by
  have := hμ.1
  obtain ⟨R, -, hR⟩ := adm_bdd hμ
  have hs := molD_tsupport hR hε
  refine asTest_coe (molD_contDiff hε.ne') ((isCompact_closedBall 0 _).of_isClosed_subset
    (isClosed_tsupport _) (hs.trans inter_subset_right)) (fun z hz => ?_) z
  show 0 < z.im
  have : ε / 2 ≤ z.im := (hs hz).1
  linarith

/-- The density of `mol μ ε`. -/
theorem withDensity_molD [IsFiniteMeasure μ] (hε : 0 < ε) :
    (volume.withDensity fun z => ENNReal.ofReal (molD μ ε z)) = mol μ ε := by
  have hmoll : Measurable fun x => ENNReal.ofReal (molD μ ε x) :=
    ENNReal.measurable_ofReal.comp (molD_continuous hε.ne').measurable
  have hpsi : Measurable (psiE ε) := (QuantumZipper.TReg.psiE_continuous ε).measurable
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hmoll hG, mol, lintegral_map hG (measurable_cpl ε),
    lintegral_prod (fun z => G (cpl ε z)) (hG.comp (measurable_cpl ε)).aemeasurable]
  have hint : ∀ x, Integrable (fun t => psiE ε (x - (t + (ε : ℂ) * Complex.I))) μ := fun x => by
    obtain ⟨C, hC⟩ := (QuantumZipper.TReg.psiE_continuous ε).bounded_above_of_compact_support
      (QuantumZipper.TReg.psiE_hasCompactSupport hε.ne')
    refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) C (ae_of_all _ fun t => hC _)
    exact (QuantumZipper.TReg.psiE_continuous ε).comp (by fun_prop)
  have hL : ∀ x, ENNReal.ofReal (molD μ ε x) =
      ∫⁻ t, ENNReal.ofReal (psiE ε (x - (t + (ε : ℂ) * Complex.I))) ∂μ := fun x =>
    ofReal_integral_eq_lintegral_ofReal (hint x)
      (ae_of_all _ fun t => QuantumZipper.TReg.psiE_nonneg _)
  have hJ : Measurable (Function.uncurry fun (x t : ℂ) =>
      G x * ENNReal.ofReal (psiE ε (x - (t + (ε : ℂ) * Complex.I)))) :=
    (hG.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp (hpsi.comp
      (measurable_fst.sub (measurable_snd.add_const _))))
  calc ∫⁻ x, ((fun x => ENNReal.ofReal (molD μ ε x)) * G) x
      = ∫⁻ x, (∫⁻ t, G x * ENNReal.ofReal (psiE ε (x - (t + (ε : ℂ) * Complex.I))) ∂μ) := by
        refine lintegral_congr fun x => ?_
        rw [Pi.mul_apply, hL, mul_comm]
        exact (lintegral_const_mul (G x)
          (f := fun t => ENNReal.ofReal (psiE ε (x - (t + (ε : ℂ) * Complex.I))))
          (ENNReal.measurable_ofReal.comp (hpsi.comp
            (measurable_const.sub (measurable_id.add_const _))))).symm
    _ = ∫⁻ t, (∫⁻ x, G x * ENNReal.ofReal (psiE ε (x - (t + (ε : ℂ) * Complex.I)))) ∂μ :=
        lintegral_lintegral_swap hJ.aemeasurable
    _ = ∫⁻ t, (∫⁻ u, G (cpl ε (t, u)) ∂beta) ∂μ := by
        refine lintegral_congr fun t => ?_
        rw [← lintegral_add_right_eq_self _ (t + (ε : ℂ) * Complex.I)]
        simp only [add_sub_cancel_right]
        rw [QuantumZipper.TReg.lintegral_psiE hε (G := fun y => G (y + (t + (ε : ℂ) * Complex.I)))
          (hG.comp (measurable_add_const _))]
        have hGt : Measurable fun u => G (cpl ε (t, u)) :=
          hG.comp ((measurable_cpl ε).comp (measurable_const.prodMk measurable_id))
        rw [QuantumZipper.TReg.beta, lintegral_withDensity_eq_lintegral_mul _
          QuantumZipper.TReg.measurable_ofReal_psi1 hGt]
        refine lintegral_congr fun u => ?_
        simp only [Pi.mul_apply, cpl]
        rw [mul_comm]
        congr 2
        ring

theorem withDensity_molT (hμ : IsAdmissibleH μ) (hε : 0 < ε) :
    (volume.withDensity fun z => ENNReal.ofReal (molT μ ε z)) = mol μ ε := by
  have := hμ.1
  simp_rw [molT_coe hμ hε]
  exact withDensity_molD hε

theorem integral_molT (hμ : IsAdmissibleH μ) (hε : 0 < ε) : ∫ z, molT μ ε z = (μ univ).toReal := by
  have := hμ.1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => by
      rw [molT_coe hμ hε]; exact molD_nonneg z) (molT μ ε).continuous.aestronglyMeasurable,
    ← mol_univ (μ := μ) (ε := ε), ← withDensity_molT hμ hε, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]

theorem ae_mol {R : ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ t ∂μ, 0 ≤ t.im ∧ ‖t‖ ≤ R) (hε : 0 ≤ ε) :
    ∀ᵐ x ∂mol μ ε, 0 ≤ x.im ∧ ‖x‖ ≤ R + 2 * ε := by
  have hS : MeasurableSet {x : ℂ | 0 ≤ x.im ∧ ‖x‖ ≤ R + 2 * ε} :=
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet
  rw [mol, ae_map_iff (measurable_cpl ε).aemeasurable hS]
  have h1 : ∀ᵐ p ∂μ.prod beta, 0 ≤ p.1.im ∧ ‖p.1‖ ≤ R :=
    (measurePreserving_fst (μ := μ) (ν := beta)).quasiMeasurePreserving.ae hμ
  have h2 : ∀ᵐ p ∂μ.prod beta, ‖p.2‖ ≤ 1 / 2 :=
    Measure.quasiMeasurePreserving_snd.ae QuantumZipper.TReg.beta_ae_norm_le
  filter_upwards [h1, h2] with p hp hu
  have hu' : |p.2.im| ≤ 1 / 2 := (Complex.abs_im_le_norm _).trans hu
  constructor
  · have : (cpl ε p).im = p.1.im + ε * (1 + p.2.im) := by
      simp [cpl]
    rw [this]; nlinarith [(abs_le.1 hu').1, hp.1]
  · have hn : ‖Complex.I + p.2‖ ≤ 2 := (norm_add_le _ _).trans (by rw [Complex.norm_I]; linarith)
    calc ‖cpl ε p‖ ≤ ‖p.1‖ + ‖(ε : ℂ) * (Complex.I + p.2)‖ := norm_add_le _ _
      _ = ‖p.1‖ + ε * ‖Complex.I + p.2‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
      _ ≤ R + 2 * ε := by nlinarith [hp.2]

/-- Smooth averages of an admissible measure are admissible. -/
theorem adm_mol (hμ : IsAdmissibleH μ) (hε : 0 ≤ ε) : IsAdmissibleH (mol μ ε) := by
  have := hμ.1
  obtain ⟨R, -, hR⟩ := adm_bdd hμ
  have hR' := ae_mol hR hε
  obtain ⟨-, -, C, hC, hb⟩ := hμ
  refine ⟨inferInstance, ⟨Metric.closedBall 0 (R + 2 * ε) ∩ Hbar,
    (isCompact_closedBall _ _).inter_right QuantumZipper.isClosed_Hbar, inter_subset_right, ?_⟩, C, hC,
    fun y => ?_⟩
  · refine mem_ae_iff.1 (hR'.mono fun x hx => ⟨mem_closedBall_zero_iff.2 hx.2, hx.1⟩)
  · have hm := QuantumZipper.admissible_measurable_logNeg_sub y
    rw [mol, lintegral_map hm (measurable_cpl ε),
      lintegral_prod_symm (fun p : ℂ × ℂ => ENNReal.ofReal (-Real.log ‖cpl ε p - y‖))
        (hm.comp (measurable_cpl ε)).aemeasurable]
    calc _ ≤ ∫⁻ _, C ∂beta := lintegral_mono fun u => ?_
      _ = C := by simp
    refine le_trans (le_of_eq ?_) (hb (y - (ε : ℂ) * (Complex.I + u)))
    refine lintegral_congr fun t => ?_
    simp only [cpl]
    congr 4
    ring

end MoT.S10
