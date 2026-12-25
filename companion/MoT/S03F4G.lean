import IGBlueprint.Lib.N79_1DiscMarkov
import IGBlueprint.Lib.WeakReflect
import MoT.S03F4D
import MoT.S03F1J

/-!
# F4, part G: the covariance forms of the plane and of a disk
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F4

open MoT.S03F1 MoT.S03F2 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

/-! ## The plane -/

theorem pair_small {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {ρ σ : ι → ℂ → ℝ} {M R : ℝ}
    (hρm : ∀ i, Measurable (ρ i)) (hσm : ∀ i, Measurable (σ i)) (hρ : ∀ i z, |ρ i z| ≤ M)
    (hσ : ∀ i z, |σ i z| ≤ M) (hρR : ∀ i z, R < ‖z‖ → ρ i z = 0) (hσR : ∀ i z, R < ‖z‖ → σ i z = 0)
    (hl : ∀ᵐ z, Tendsto (fun i => ρ i z) l (𝓝 0)) :
    Tendsto (fun i => pair kerC (ρ i) (σ i)) l (𝓝 0) := by
  have e : ∀ i, pair kerC (ρ i) (σ i) =
      ∫ p : ℂ × ℂ, kerC p.1 p.2 * ρ i p.1 * σ i p.2 ∂(volume.prod volume) := fun i =>
    (integral_prod _ (integrable_kerC (hρm i) (hσm i) (hρ i) (hσ i) (hρR i) (hσR i))).symm
  simp only [e]
  set u : ℂ → ℝ := (Metric.closedBall (0 : ℂ) R).indicator fun _ => |M| with hu
  have hum : Measurable u := measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  have hub : ∀ z, |u z| ≤ |M| := fun z => by
    by_cases h : z ∈ Metric.closedBall (0 : ℂ) R
    · rw [hu, indicator_of_mem h, abs_abs]
    · rw [hu, indicator_of_notMem h, abs_zero]; exact abs_nonneg _
  have huR : ∀ z, R < ‖z‖ → u z = 0 := fun z hz =>
    indicator_of_notMem (by rw [mem_closedBall_zero_iff]; exact not_le.2 hz) _
  have hle : ∀ {τ : ℂ → ℝ}, (∀ z, |τ z| ≤ M) → (∀ z, R < ‖z‖ → τ z = 0) → ∀ z, |τ z| ≤ |u z| := by
    intro τ h1 h2 z
    by_cases h : R < ‖z‖
    · rw [h2 z h, abs_zero]; exact abs_nonneg _
    · rw [hu, indicator_of_mem (by rw [mem_closedBall_zero_iff]; exact not_lt.1 h), abs_abs]
      exact (h1 z).trans (le_abs_self _)
  have hI := (integrable_kerC hum hum hub hub huR huR).norm
  have h0 : (0 : ℝ) = ∫ _ : ℂ × ℂ, (0 : ℝ) ∂(volume.prod volume) := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun i => ?_)
    (Eventually.of_forall fun i => Eventually.of_forall fun p => ?_) hI ?_
  · exact (integrable_kerC (hρm i) (hσm i) (hρ i) (hσ i) (hρR i) (hσR i)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hle (hρ i) (hρR i) _) (abs_nonneg _))
      (hle (hσ i) (hσR i) _) (abs_nonneg _) (by positivity)
  · have h1 : ∀ᵐ p : ℂ × ℂ ∂(volume.prod volume), Tendsto (fun i => ρ i p.1) l (𝓝 0) :=
      Measure.quasiMeasurePreserving_fst.ae hl
    filter_upwards [h1] with p hp
    refine squeeze_zero_norm (a := fun i => |kerC p.1 p.2| * |ρ i p.1| * M) (fun i => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hσ i _) (by positivity)
    · simpa using (hp.abs.const_mul |kerC p.1 p.2|).mul_const M

theorem base_plane : Base ⊤ (neutral ⊤) (form (ker_kerC ⊤)) := by
  refine ⟨fun φ ψ => pair_symm (ker_kerC ⊤) φ ψ, le_rfl, fun f φ _ => ?_, ?_⟩
  · rw [form_apply, pair_symm (ker_kerC ⊤), pair_logCov]
    refine (logCov_cmTest_right (zsTest f.2) φ).trans
      (integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _))
  · intro ι l _ ρ M R hM hR _ hl
    refine ⟨pair_small (fun i => (ρ i).continuous.measurable) (fun i => (ρ i).continuous.measurable)
      hM hM hR hR hl, fun φ _ => ?_⟩
    obtain ⟨M', -, hM'⟩ := exists_bdd φ
    obtain ⟨R', -, hR'⟩ := exists_ball φ
    exact pair_small (M := max M M') (R := max R R') (fun i => (ρ i).continuous.measurable)
      (fun _ => φ.continuous.measurable) (fun i z => (hM i z).trans (le_max_left _ _))
      (fun _ z => (hM' z).trans (le_max_right _ _))
      (fun i z hz => hR i z ((le_max_left _ _).trans_lt hz))
      (fun _ z hz => hR' z ((le_max_right _ _).trans_lt hz)) hl

/-! ## The disk -/

/-- The covariance form of the zero boundary field. -/
def zbForm {D : Window} (hD : ZBAdmissible D) : LinearMap.BilinForm ℝ (Test D) :=
  LinearMap.mk₂ ℝ (fun φ ψ : Test D => inner ℝ (zbRiesz D φ) (zbRiesz D ψ))
    (fun φ φ' ψ => by rw [Lib.N21_3.zbRiesz_addV hD, inner_add_left])
    (fun c φ ψ => by rw [Lib.N21_3.zbRiesz_smulV hD, real_inner_smul_left]; rfl)
    (fun φ ψ ψ' => by rw [Lib.N21_3.zbRiesz_addV hD, inner_add_right])
    (fun c φ ψ => by rw [Lib.N21_3.zbRiesz_smulV hD, real_inner_smul_right]; rfl)

theorem zbForm_apply {D : Window} (hD : ZBAdmissible D) (φ ψ : Test D) :
    zbForm hD φ ψ = QuantumZipper.zeroGFFTestCov (D : Set ℂ) φ ψ :=
  (zeroGFFTestCov_eq_inner hD φ ψ).symm

theorem zb_comm {D : Window} (hD : ZBAdmissible D) (φ ψ : Test D) :
    QuantumZipper.zeroGFFTestCov (D : Set ℂ) φ ψ = QuantumZipper.zeroGFFTestCov (D : Set ℂ) ψ φ := by
  rw [zeroGFFTestCov_eq_inner hD, zeroGFFTestCov_eq_inner hD, real_inner_comm]

/-- `Var (Z, ρ) ≤ c ∫ ρ²` on a bounded window. -/
theorem zb_le {D : Window} (hD : ZBAdmissible D) {R₀ : ℝ} (hR : ∀ z ∈ points D, ‖z‖ ≤ R₀) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ ρ : Test D, zbForm hD ρ ρ ≤ c * ∫ z, ρ z ^ 2 := by
  refine ⟨4 * R₀ ^ 2 * (2 * π), by positivity, fun ρ => ?_⟩
  rw [zbForm_apply]
  have i0 : 0 ≤ ∫ z, ρ z ^ 2 := integral_nonneg fun _ => sq_nonneg _
  refine InteractingSLE.Sobolev.zeroGFFTestCov_le_of_forall hD (by positivity) fun v hv => ?_
  have hvm : MemLp v 2 volume := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
  have hρm : MemLp ρ 2 volume := ρ.continuous.memLp_of_hasCompactSupport ρ.hasCompactSupport
  have h1 : (∫ z, v z * ρ z) ^ 2 ≤ (∫ z, v z ^ 2) * ∫ z, ρ z ^ 2 := by
    have h2 := real_inner_mul_inner_self_le (hvm.toLp v) (hρm.toLp ρ)
    have ein : ∀ {Z W : ℂ → ℝ} (hZ : MemLp Z 2 volume) (hW : MemLp W 2 volume),
        inner ℝ (hZ.toLp Z) (hW.toLp W) = ∫ ω, Z ω * W ω := by
      intro Z W hZ hW
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hZ.coeFn_toLp, hW.coeFn_toLp] with ω a b
      rw [a, b]; simp [mul_comm]
    simp only [ein] at h2
    simpa only [sq] using h2
  have h3 := IGBlueprint.Lib.WeakReflect.poincare (hv.1.of_le (by simp)) hv.2.1 (b := 0) (L := R₀) fun z hz => by
    rw [sub_zero]; exact (Complex.abs_im_le_norm z).trans (hR z (hv.2.2 hz))
  have hfc : Continuous (fderiv ℝ v) := hv.1.continuous_fderiv (by simp)
  have hfs : HasCompactSupport (fderiv ℝ v) := hv.2.1.fderiv ℝ
  have j2 : Integrable fun z => ‖fderiv ℝ v z‖ ^ 2 :=
    (hfc.norm.pow 2).integrable_of_hasCompactSupport (hfs.mono fun z hz h => hz (by simp [h]))
  have j1 : Integrable fun z => (fderiv ℝ v z Complex.I) ^ 2 :=
    ((hfc.clm_apply continuous_const).pow 2).integrable_of_hasCompactSupport
      (hfs.mono fun z hz h => hz (by simp [h]))
  have h4 : ∫ z, (fderiv ℝ v z Complex.I) ^ 2 ≤ ∫ z, ‖fderiv ℝ v z‖ ^ 2 := by
    refine integral_mono j1 j2 fun z => ?_
    have := (fderiv ℝ v z).le_opNorm Complex.I
    rw [Complex.norm_I, mul_one, Real.norm_eq_abs] at this
    show (fderiv ℝ v z Complex.I) ^ 2 ≤ _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have h5 : ∫ z, ‖fderiv ℝ v z‖ ^ 2 = 2 * π * QuantumZipper.dirichletEnergyOn (D : Set ℂ) v := by
    have h6 := gradEnergy_eq_dirichletEnergyOn (U := D) hv
    rw [← h6, gradEnergy, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  calc (∫ z, v z * ρ z) ^ 2 ≤ (∫ z, v z ^ 2) * ∫ z, ρ z ^ 2 := h1
    _ ≤ (4 * R₀ ^ 2 * (2 * π * QuantumZipper.dirichletEnergyOn (D : Set ℂ) v)) * ∫ z, ρ z ^ 2 := by
        refine mul_le_mul_of_nonneg_right (h3.trans ?_) i0
        rw [← h5]
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

theorem base_disk {D : Window} (hb : Bornology.IsBounded (points D)) :
    Base D ⊤ (zbForm (zbAdmissible_of_isBounded hb)) := by
  set hD := zbAdmissible_of_isBounded hb
  refine ⟨fun φ ψ => by rw [zbForm_apply, zbForm_apply]; exact zb_comm hD φ ψ, le_top, fun f φ _ => ?_, ?_⟩
  · have h1 : zbRiesz D (cmTestOn f) = QuantumZipper.K3.gradFeat (D : Set ℂ) f.1 :=
      congrArg Subtype.val (Lib.N79_1Markov.R_cmTestOn hD f)
    show inner ℝ (zbRiesz D (cmTestOn f)) (zbRiesz D φ) = _
    rw [h1, real_inner_comm]
    exact Lib.N79_1Markov.pair_zbRiesz hD φ f.2
  · intro ι l _ ρ M R hM hR _ hl
    obtain ⟨R₀, hR₀⟩ := hb.exists_norm_le
    obtain ⟨c, hc, hcb⟩ := zb_le hD hR₀
    have h1 : Tendsto (fun i => ∫ z, ρ i z ^ 2) l (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : ℂ, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_filter_of_dominated_convergence
        ((Metric.closedBall (0 : ℂ) R).indicator fun _ => M ^ 2)
        (Eventually.of_forall fun i => ((ρ i).continuous.pow 2).aestronglyMeasurable)
        (Eventually.of_forall fun i => Eventually.of_forall fun z => ?_) ?_ ?_
      · by_cases h : R < ‖z‖
        · rw [hR i z h, indicator_of_notMem (by rw [mem_closedBall_zero_iff]; exact not_le.2 h)]
          simp
        · rw [indicator_of_mem (by rw [mem_closedBall_zero_iff]; exact not_lt.1 h), Real.norm_eq_abs,
            abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM i z) 2
      · exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
          (integrableOn_const measure_closedBall_lt_top.ne)
      · filter_upwards [hl] with z hz
        simpa using hz.pow 2
    have h2 : Tendsto (fun i => zbForm hD (ρ i) (ρ i)) l (𝓝 0) := by
      refine squeeze_zero (fun i => by
        rw [zbForm_apply]; exact zeroGFFTestCov_self_nonneg hD _) (fun i => hcb (ρ i)) ?_
      simpa using h1.const_mul c
    refine ⟨h2, fun φ _ => ?_⟩
    refine squeeze_zero_norm (a := fun i => √(zbForm hD (ρ i) (ρ i)) *
      ‖zbRiesz D φ‖) (fun i => ?_) (by simpa using h2.sqrt.mul_const _)
    refine (norm_inner_le_norm (𝕜 := ℝ) (zbRiesz D (ρ i)) _).trans (le_of_eq ?_)
    congr 1
    exact norm_eq_sqrt_real_inner _

end MoT.S03F4
