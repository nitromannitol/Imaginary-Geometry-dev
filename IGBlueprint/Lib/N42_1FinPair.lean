import IGBlueprint.Lib.N42_1FinTest
import IGBlueprint.Lib.N4_1DiffMean
import IGBlueprint.Lib.N37_3AeStop
import IGBlueprint.Lib.N37_3Coll
import InteractingSLE.Spec.Exist.StagedLaw3Lim

/-!
# Node 42.1: the tested active mean at a stop

`tendsto_activeMean`: the active mean of a stage, tested off the hull at the time `T`, is the limit of
its values at times increasing to `T` (the lifetime included). `hcond_core`: the conditional character
of the field at such tests, given the record at a stop `S ≤ life`, on `{S < ∞}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N2_3 IGBlueprint.Lib.N4_1Diff InteractingSLE

/-- A bound of the bounded means of all rewordings. -/
theorem exists_bound_mean (q : ℝ) (w : Word) (a : Stage) :
    ∃ C : ℝ, ∀ (t : ℝ≥0), ∀ z ∈ QuantumZipper.H, |(a.reword w t).mean q z| ≤ C := by
  have harg : ∀ z : ℂ, |Complex.arg z / Real.pi| ≤ 1 := fun z => by
    rw [abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
    exact Complex.abs_arg_le_pi z
  refine ⟨|Real.pi / Real.sqrt q| * (5 + ∑ i, |w.ρL i| * 3 + ∑ i, |w.ρR i| * 3), fun t z hz => ?_⟩
  rw [mean_reword_eq q w a t hz, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
  · have := abs_le.1 (harg z)
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := abs_le.1 (harg (z - (min 0 (a.toDrive.left w i t - a.W t) : ℝ)))
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := abs_le.1 (harg (z - (max 0 (a.toDrive.right w i t - a.W t) : ℝ)))
    rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-- **The tested active mean converges along times increasing to `T`.** -/
theorem tendsto_activeMean {a : Stage} (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i)) (q : ℝ)
    (w : Word) {T : ℝ≥0} {s : ℕ → ℝ≥0} (hs : ∀ n, s n ≤ T) (hsT : Tendsto s atTop (𝓝 T)) (ψ : HTest)
    (hψ : tsupport (ψ : ℂ → ℝ) ⊆ QuantumZipper.H \ a.toDrive.hull T) :
    Tendsto (fun n => ∫ z, activeMean q w a (s n) z * ψ z) atTop
      (𝓝 (∫ z, activeMean q w a T z * ψ z)) := by
  obtain ⟨C, hC⟩ := exists_bound_mean q w a
  have hc := continuous_realDriver hW
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 Complex.I (by simp [QuantumZipper.H]))
  set u : ℝ≥0 → ℂ → ℝ := fun t => QuantumZipper.H.indicator ((a.reword w t).mean q) with hu
  have hcong : ∀ t ≤ T, ∀ z, couplingMean q a.toDrive.realDriver t (u t) z * ψ z =
      activeMean q w a t z * ψ z := by
    intro t ht z
    by_cases hz : z ∈ tsupport (ψ : ℂ → ℝ)
    · have h1 := hψ hz
      have h2 := im_centered_pos hW h1.1 fun h => h1.2 (hull_mono ht h)
      unfold activeMean couplingMean
      rw [hu]
      simp only
      rw [indicator_of_mem (show QuantumZipper.fwdMap a.toDrive.realDriver t z ∈ QuantumZipper.H from h2)]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  have key := Exist.StagedLaw.tendsto_integral_couplingMean q hc T.coe_nonneg
    (s := fun n => (s n : ℝ)) (fun n => ⟨(s n).coe_nonneg, NNReal.coe_le_coe.2 (hs n)⟩)
    ((NNReal.continuous_coe.tendsto T).comp hsT) (u := fun n => u (s n)) (u' := u T) (C := C)
    (fun n => ?_) (fun n y => ?_) ψ hψ (fun z hz => ?_)
  · simpa only [hcong _ (hs _), hcong _ le_rfl] using key
  · refine ContinuousOn.congr ?_ (fun z hz => indicator_of_mem hz _)
    exact (isBHE_reword q w a (s n)).1.continuousOn
  · by_cases hy : y ∈ QuantumZipper.H
    · rw [hu]; simp only [indicator_of_mem hy]; exact hC _ _ hy
    · rw [hu]; simp only [indicator_of_notMem hy, abs_zero]; exact hC0
  · have h1 := hψ hz
    have h2 : ∀ t ≤ T, QuantumZipper.fwdMap a.toDrive.realDriver t z ∈ QuantumZipper.H := fun t ht =>
      im_centered_pos hW h1.1 fun h => h1.2 (hull_mono ht h)
    have h3 := (continuousOn_activeMean hW hV q w h1.1 h1.2).add
      (((Complex.continuous_im.comp_continuousOn
        ((Exist.StagedLaw.continuousOn_logDerivFwd_time hc T.coe_nonneg h1).comp
          NNReal.continuous_coe.continuousOn fun t (ht : t ∈ Iic T) =>
            ⟨t.coe_nonneg, NNReal.coe_le_coe.2 ht⟩)).const_smul (QuantumZipper.chiC q)))
    have h4 : EqOn (fun t : ℝ≥0 => u t (QuantumZipper.fwdMap a.toDrive.realDriver t z))
        (fun t => activeMean q w a t z + QuantumZipper.chiC q •
          (QuantumZipper.logDerivFwd a.toDrive.realDriver t z).im) (Iic T) := by
      intro t ht
      simp only [hu, indicator_of_mem (h2 t ht), activeMean, couplingMean, smul_eq_mul]
      ring
    have h5 := (h3.congr h4) T (mem_Iic.2 (le_refl T))
    exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hsT, Eventually.of_forall hs⟩)

theorem coe_dom_lchart {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    ((N37_3.lchart W t).dom : Set ℂ) = QuantumZipper.H \ QuantumZipper.fwdHull W t := by
  ext z
  constructor
  · intro hz
    have hH : z ∈ QuantumZipper.H := ((Chart.mem_dom_loewner_iff hW hW0 ht).1 hz).1
    exact ⟨hH, (InteractingSLE.Theorem14.SB.Mj.mem_dom_loewner_iff Chart.isConformal_id hW hW0 ht
      (N37_3.isConformal_lchart hW hW0 ht) hH).1 hz⟩
  · intro hz
    exact N37_3Co.mem_dom_of_notMem_hull hW hW0 ht hz.1 hz.2

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {q : ℝ} {w : Word}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

section Hcond

variable (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ready) (hXm : Measurable X)
  (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X)
  {S : Ω → ℝ≥0∞} (hSm : Measurable S) (hS : IsStoppingTime (driveInfo P w X r) S)
  (hSl : ∀ᵐ ω ∂P, S ω ≤ (X ω).life)

include hC hfg hSl

/-- The conditional character at a test off the hull, at the end of the approach. -/
theorem hcond_app {R : ℕ → Ω → ℝ≥0∞} (hR : Ann P (driveInfo P w X r) X R) (ψ : HTest) :
    ∀ᵐ ω ∂P, S ω < ⊤ →
      tsupport (ψ : ℂ → ℝ) ⊆ (N37_3.lchart (X ω).toDrive.realDriver ((S ω).toNNReal : ℝ≥0)).dom →
      P[fun ω => cis (h ω ψ) | appInfo hS hR] ω =
        charGaussian (∫ z, activeMean q w (X ω) (S ω).toNNReal z * ψ z)
          (greenCov (N37_3.lchart (X ω).toDrive.realDriver ((S ω).toNNReal : ℝ≥0)).dom ψ ψ) := by
  have : IsProbabilityMeasure P := hC.1
  have hreg := regular_ae hC hfg
  have hint : Integrable (fun ω => cis (h ω ψ)) P :=
    integrable_cis ((LQGMetric.measurable_distOn_apply ψ).comp hC.2.1.2.1).aestronglyMeasurable
  have hτl : ∀ n, ∀ᵐ ω ∂P, minT S (R n) ω < (X ω).life := fun n => by
    filter_upwards [hR.lt] with ω hω
    exact (min_le_right _ _).trans_lt (hω n)
  have hWc : ∀ᵐ ω ∂P, Continuous (fun s : ℝ => (X ω).W s.toNNReal) ∧ (X ω).W 0 = 0 := by
    filter_upwards [hreg] with ω h1
    exact ⟨h1.1.1.comp continuous_real_toNNReal, h1.2.2.1⟩
  have hn := ae_all_iff.2 fun n => N37_3.hcond_of_coupling_ae (κ := q) hC.2.1 r
    (stop_min hS (hR.stop n)) (hτl n) hWc
    (u := fun ω => N2_2Integrand.uExt q w X ω (minT S (R n) ω).toNNReal)
    (fun ω => N2_2Integrand.uExt_spec q w X ω (minT S (R n) ω).toNNReal) ψ
  filter_upwards [hn, N4_5L.tendsto_condExp_complex (appFilt hS hR) hint, hreg, hSl, hR.lim, hR.lt]
    with ω h1 h2 h3 h4 h5 h6 hfin hsupp
  have hWω : Continuous (X ω).W := h3.1.1
  have hVω : ∀ s i, Continuous ((X ω).V s i) := h3.1.2.1
  have hdrv : Continuous (X ω).toDrive.realDriver := continuous_realDriver hWω
  have hdrv0 : (X ω).toDrive.realDriver 0 = 0 := by simp [Drive.realDriver, h3.2.2.1]
  set T : ℝ≥0 := (S ω).toNNReal with hT
  have hTe : (T : ℝ≥0∞) = S ω := ENNReal.coe_toNNReal hfin.ne
  set s : ℕ → ℝ≥0 := fun n => (minT S (R n) ω).toNNReal with hs
  have hsT : ∀ n, s n ≤ T := fun n => ENNReal.toNNReal_mono hfin.ne (min_le_left _ _)
  have hslim : Tendsto s atTop (𝓝 T) :=
    (ENNReal.tendsto_toNNReal hfin.ne).comp (tendsto_minT h4 h5)
  rw [coe_dom_lchart hdrv hdrv0 T.coe_nonneg] at hsupp ⊢
  have hsn : ∀ n, tsupport (ψ : ℂ → ℝ) ⊆ QuantumZipper.H \ (X ω).toDrive.hull (s n) := fun n z hz =>
    ⟨(hsupp hz).1, fun hh => (hsupp hz).2 (hull_mono (hsT n) hh)⟩
  have h7 : ∀ n, P[fun ω => cis (h ω ψ) | appFilt hS hR n] ω =
      charGaussian (∫ z, activeMean q w (X ω) (s n) z * ψ z)
        (greenCov (QuantumZipper.H \ QuantumZipper.fwdHull (X ω).toDrive.realDriver (s n)) ψ ψ) := by
    intro n
    have h8 := h1 n (by
      show _ ⊆ ((N37_3.lchart (X ω).toDrive.realDriver (s n)).dom : Set ℂ)
      rw [coe_dom_lchart hdrv hdrv0 (s n).coe_nonneg]; exact hsn n)
    have e1 : (fun ω => Complex.exp (Complex.I * (h ω ψ : ℂ))) = fun ω => cis (h ω ψ) :=
      funext fun ω => (cis_eq _).symm
    rw [e1] at h8
    refine h8.trans ?_
    unfold charGaussian
    have e2 : (∫ z, couplingMean q (fun s : ℝ => (X ω).W s.toNNReal)
        ((((minT S (R n) ω : ℝ≥0∞) : WithTop ℝ≥0).untopD 0 : ℝ≥0) : ℝ)
        (N2_2Integrand.uExt q w X ω (minT S (R n) ω).toNNReal) z * ψ z) =
        ∫ z, activeMean q w (X ω) (s n) z * ψ z := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ tsupport (ψ : ℂ → ℝ)
      · have h9 := im_centered_pos hWω (hsn n hz).1 (hsn n hz).2
        show couplingMean q (X ω).toDrive.realDriver (s n) (N2_2Integrand.uExt q w X ω (s n)) z * ψ z = _
        have h11 : N2_2Integrand.uExt q w X ω (s n) (QuantumZipper.fwdMap (X ω).toDrive.realDriver (s n) z) =
            ((X ω).reword w (s n)).mean q (QuantumZipper.fwdMap (X ω).toDrive.realDriver (s n) z) :=
          eqOn_uExt q w X ω (s n) h9
        simp only [activeMean, couplingMean, h11]
      · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    rw [e2]
    congr 1
    congr 1
    have e3 : ((N37_3.lchart (fun s : ℝ => (X ω).W s.toNNReal)
        ((((minT S (R n) ω : ℝ≥0∞) : WithTop ℝ≥0).untopD 0 : ℝ≥0) : ℝ)).dom : Set ℂ) =
        QuantumZipper.H \ QuantumZipper.fwdHull (X ω).toDrive.realDriver (s n) :=
      coe_dom_lchart hdrv hdrv0 (s n).coe_nonneg
    rw [e3]
    push_cast
    ring
  have h8 := tendsto_activeMean hWω hVω q w hsT hslim ψ hsupp
  have h9 := Exist.StagedLaw.tendsto_zeroGFFTestCov_time hWω h3.2.2.1 hsT hslim ψ
    (Set.disjoint_left.2 fun z hz hh => (hsupp hz).2 hh)
  have h10 := (N4_5L.continuous_charGaussian.tendsto _).comp (h8.prodMk_nhds h9)
  exact tendsto_nhds_unique h2 (h10.congr fun n => (h7 n).symm)

end Hcond

end IGBlueprint.Lib.N42_1Fin
