import IGBlueprint.Lib.N11_1FinMar
import IGBlueprint.Lib.N11_1FinTr

/-! # Node 11.1: the conditional law of the field given the record -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1FinRec

open IGBlueprint IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Kernel IGBlueprint.Lib.N11_1FinKer
open IGBlueprint.Lib.N11_1FinHit IGBlueprint.Lib.N11_1FinMar IGBlueprint.Lib.N11_1FinCov
open IGBlueprint.Lib.N2_2Integrand (filt meanD integrand goodSet drvW drvζ meanD_apply)
open IGBlueprint.Lib.N2_2Adapt (testPk pkW)
open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg
open IGBlueprint.Lib.N4_1Diff (Ev ilimF ilimF_spec)
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {β : ℝ≥0 → Ω → ℝ}

theorem integrand_smul (c : ℝ) (φ : HTest) (ω : Ω) :
    integrand P X (c • φ) ω = fun u => c * integrand P X φ ω u := by
  funext u
  show -(∫ z, (c • φ) z * pkW (drvW X) (drvζ X) (goodSet P X) u (z, ω)) =
    c * -(∫ z, φ z * pkW (drvW X) (drvζ X) (goodSet P X) u (z, ω))
  rw [mul_neg, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show (c * φ z) * _ = c * (φ z * _)
  ring

theorem predSum_smul (Y : ℝ≥0 → Ω → ℝ) (c : ℝ) (φ : HTest) (n : ℕ) :
    predSum Y (integrand P X (c • φ)) n = fun ω => c * predSum Y (integrand P X φ) n ω := by
  funext ω
  unfold predSum elemSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : coef (integrand P X (c • φ)) n i ω = c * coef (integrand P X φ) n i ω := by
    unfold coef avgB
    rw [integrand_smul, intervalIntegral.integral_const_mul]
    ring
  rw [this]
  ring

theorem inMeasure_mul {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (h : TendstoInMeasure P f atTop g) (c : ℝ) :
    TendstoInMeasure P (fun n ω => c * f n ω) atTop fun ω => c * g ω := by
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  rcases eq_or_ne c 0 with rfl | hc
  · have : ∀ n, {x : Ω | ε ≤ ‖(0 : ℝ) * f n x - 0 * g x‖} = ∅ := fun n => by
      ext x
      simp [hε]
    simp only [this, measure_empty]
    exact tendsto_const_nhds
  · refine (h (ε / |c|) (div_pos hε (abs_pos.2 hc))).congr fun n => ?_
    congr 1
    ext x
    show ε / |c| ≤ ‖f n x - g x‖ ↔ ε ≤ ‖c * f n x - c * g x‖
    rw [← mul_sub, norm_mul, div_le_iff₀ (abs_pos.2 hc), mul_comm, Real.norm_eq_abs c]

theorem ilimF_smul (hE : Ev k w P F X β) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (filt F P) τ)
    (c : ℝ) (φ : HTest) : ilimF hE hτ (c • φ) =ᵐ[P] fun ω => c * ilimF hE hτ φ ω := by
  refine tendstoInMeasure_ae_unique (ilimF_spec hE hτ (c • φ)).2.2 ?_
  have h := inMeasure_mul (ilimF_spec hE hτ φ).2.2 c
  refine h.congr_left fun n => Eventually.of_forall fun ω => ?_
  exact (congrFun (predSum_smul _ c φ n) ω).symm

theorem meanD_smul (c : ℝ) (φ : HTest) : meanD w k (c • φ) = c * meanD w k φ := by
  rw [map_smul]; rfl

theorem meanAt_smul {hE : Ev k w P F X β} {σ : Ω → ℝ≥0}
    {hσ : IsStoppingTime (filt F P) fun ω => ((σ ω : ℝ≥0) : ℝ≥0∞)} {φ : HTest} {m : Ω → ℝ}
    (h : MeanAt hE σ hσ φ m) (c : ℝ) : MeanAt hE σ hσ (c • φ) fun ω => c * m ω := by
  refine ⟨h.meas.const_mul c, ?_⟩
  filter_upwards [h.eq, ilimF_smul hE hσ c φ] with ω h1 h2
  rw [h1, h2, meanD_smul]
  ring

theorem isOpen_off {a : Stage} (ha : Continuous a.η) (t : ℝ≥0) :
    IsOpen (IGBlueprint.H \ (IGBlueprint.H ∩ a.track t)) := by
  rw [diff_self_inter]
  exact (isOpen_lt continuous_const Complex.continuous_im).sdiff (isCompact_Icc.image ha).isClosed

theorem off_subset (a : Stage) (t : ℝ≥0) :
    IGBlueprint.H \ (IGBlueprint.H ∩ a.track t) ⊆ QuantumZipper.H := fun _ h => h.1

theorem offCov_smul {a : Stage} (ha : Continuous a.η) (t : ℝ≥0) (c : ℝ) (φ : HTest) :
    offCov a t (c • φ) = c ^ 2 * offCov a t φ := by
  unfold offCov
  have h1 := InteractingSLE.LocalExt.zeroGFFTestCov_smul_left (isOpen_off ha t) (off_subset a t)
  have h2 := InteractingSLE.LocalExt.zeroGFFTestCov_comm (isOpen_off ha t) (off_subset a t)
  show QuantumZipper.zeroGFFTestCov _ _ _ = _ * QuantumZipper.zeroGFFTestCov _ _ _
  rw [h1 c (c • φ) φ, h2 φ (c • φ), h1 c φ φ]
  ring

theorem cov_mono {D V : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ QuantumZipper.H) (hV : IsOpen V)
    (hVD : V ⊆ D) (φ : HTest) : greenCov V φ φ ≤ greenCov D φ φ := by
  have h := resid_sq hD hDH hV hVD φ
  have h2 := sq_nonneg ‖resid D V φ‖
  show QuantumZipper.zeroGFFTestCov _ _ _ ≤ QuantumZipper.zeroGFFTestCov _ _ _
  linarith

theorem offCov_nonneg {a : Stage} (ha : Continuous a.η) (t : ℝ≥0) (φ : HTest) :
    0 ≤ offCov a t φ := by
  have h := inner_proj (isOpen_off ha t) (off_subset a t) (isOpen_off ha t) subset_rfl φ φ
  unfold offCov
  show 0 ≤ QuantumZipper.zeroGFFTestCov _ _ _
  rw [← h]
  exact real_inner_self_nonneg

theorem offCov_anti {a : Stage} (ha : Continuous a.η) {s t : ℝ≥0} (h : s ≤ t) (φ : HTest) :
    offCov a t φ ≤ offCov a s φ :=
  cov_mono (isOpen_off ha s) (off_subset a s) (isOpen_off ha t)
    (fun z hz => ⟨hz.1, fun h1 => hz.2 ⟨h1.1, image_mono (Icc_subset_Icc_right h) h1.2⟩⟩) φ

/-- The covariance at the end of the record. -/
def endCov (G : Set Curve) (a : Stage) (φ : HTest) : ℝ := ⨅ n, offCov a (stopN G n a) φ

theorem tendsto_endCov (G : Set Curve) {a : Stage} (ha : Continuous a.η) (φ : HTest) :
    Tendsto (fun n => offCov a (stopN G n a) φ) atTop (𝓝 (endCov G a φ)) :=
  tendsto_atTop_ciInf (fun _ _ h => offCov_anti ha (stopN_mono G a h) φ)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact offCov_nonneg ha _ φ⟩

theorem endCov_nonneg (G : Set Curve) {a : Stage} (ha : Continuous a.η) (φ : HTest) :
    0 ≤ endCov G a φ := le_ciInf fun _ => offCov_nonneg ha _ φ

end IGBlueprint.Lib.N11_1FinRec
