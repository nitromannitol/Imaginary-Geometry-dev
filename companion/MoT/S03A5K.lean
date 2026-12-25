import MoT.S03A2B
import MoT.S03A12B
import MoT.S03F2C
import MoT.S03A1BG

/-!
# A5, part K: full support by the zero-one law

An event of the field which does not see the addition of the potentials of the tests has probability 0 or 1. For "the measure of `B` is
zero" the mean excludes 1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real

namespace MoT.S03A5

open MoT.Anc MoT.S03F1 MoT.S03A1B
open MoT.S03A12 (potL)

variable {U : Window} {g : ℂ → ℂ → ℝ} {σ : ℝ} {μ : Measure (Fld U)}

/-- The symmetric part. -/
def sg (g : ℂ → ℂ → ℝ) (z w : ℂ) : ℝ := (g z w + g w z) / 2

theorem sg_cont {S : Set ℂ} (hg : Cont2 g S) : Cont2 (sg g) S := by
  have h2 : ContinuousOn (fun p : ℂ × ℂ => g p.2 p.1) (S ×ˢ S) :=
    ContinuousOn.comp (g := fun p : ℂ × ℂ => g p.1 p.2) hg continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩
  exact (hg.add h2).div_const 2

/-- The covariance with a test is the pairing with the potential. -/
theorem pair_pot (hg : Cts U g) (hc : ∀ φ : Test U, ContinuousOn (potL (lk σ (sg g)) φ) (points U)) (φ ψ : Test U) (c : ℝ) :
    regular U (fun z => c * potL (lk σ (sg g)) φ z) ψ = c * pair (lk σ (sy U g)) ψ φ := by
  classical
  rw [S03A2.reg_apply (u := fun z => c * potL (lk σ (sg g)) φ z) (continuousOn_const.mul (hc φ))]
  unfold S03F1.pair
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ points U
  · simp only
    unfold potL
    rw [mul_assoc, ← integral_mul_const]; congr 1
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ points U
    · have e1 : lk σ (sg g) w z = lk σ (sy U g) z w := by
        rw [(ker_lk hg σ).symm z w]; unfold lk; rw [sy_eqK hw hz]
      simp only [e1]; ring
    · simp only [test_off φ hw]; ring
  · simp only [test_off ψ hz, mul_zero, zero_mul, integral_zero]
where
  sy_eqK {z w : ℂ} (hz : z ∈ points U) (hw : w ∈ points U) : sy U g z w = sg g z w := by
    classical
    unfold sy sg; exact ite_eq_left ⟨hz, hw⟩

theorem zero_one (hg : Cts U g) (H : IsGauss U (lk σ g) μ id) (hc : ∀ φ : Test U, ContinuousOn (potL (lk σ (sg g)) φ) (points U))
    {S : Set (Fld U)} (hS : MeasurableSet S)
    (hinv : ∀ (φ : Test U) (c : ℝ), ∀ᵐ h ∂μ, (h + regular U (fun z => c * potL (lk σ (sg g)) φ z) ∈ S ↔ h ∈ S)) : μ S = 0 ∨ μ S = 1 := by
  set X : Test U → Fld U → ℝ := Yp 1 (id : Fld U → Fld U) with hX
  obtain ⟨A, hA, hAS⟩ := S03F2.comap_field_le (id : Fld U → Fld U) S (by rw [MeasurableSpace.comap_id]; exact hS)
  have hXe : (fun (h : Fld U) (φ : Test U) => X φ h) = fun h φ => (id h) φ := by
    funext h φ; show 1 * h φ = h φ; rw [one_mul]
  have hXS : (fun (h : Fld U) (φ : Test U) => X φ h) ⁻¹' A = S := by rw [hXe]; exact hAS
  have hXm : ∀ φ, Measurable (X φ) := meas_Yp measurable_id
  have hpm : Measurable fun (h : Fld U) (φ : Test U) => X φ h := measurable_pi_iff.2 hXm
  have key := QuantumZipper.ZeroOneCM.measure_preimage_eq_zero_or_one_of_ratShift (gauss_Yp (lam := 1) hg H) hXm (cent_Yp hg H) hA ?_
  · rwa [hXS] at key
  intro φ q
  set v : Test U → ℝ := (q : ℝ) • fun j => covK X μ j φ with hv
  have hm : Measurable fun x : Test U → ℝ => x + v := measurable_id.add_const v
  have hms : MeasurableSet {x : Test U → ℝ | x + v ∈ A ↔ x ∈ A} := by
    have e : {x : Test U → ℝ | x + v ∈ A ↔ x ∈ A} = ((fun x => x + v) ⁻¹' A ∩ A) ∪ (((fun x => x + v) ⁻¹' A)ᶜ ∩ Aᶜ) := by
      ext x
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_compl_iff]
      tauto
    rw [e]
    exact ((hm hA).inter hA).union ((hm hA).compl.inter hA.compl)
  refine eventuallyEqSet_iff.2 ((ae_map_iff hpm.aemeasurable hms).2 ((hinv φ q).mono fun h hh => ?_))
  have e1 : (fun ψ => X ψ h) + v = fun ψ => X ψ (h + regular U (fun z => q * potL (lk σ (sg g)) φ z)) := by
    funext ψ
    show 1 * h ψ + (q : ℝ) * covK (Yp 1 (id : Fld U → Fld U)) μ ψ φ = 1 * (h ψ + regular U _ ψ)
    rw [covK_Yp hg H, pair_pot hg hc]; ring
  have e2 : ∀ h' : Fld U, (fun ψ => X ψ h') ∈ A ↔ h' ∈ S := fun h' => by rw [← hXS]; rfl
  show (fun ψ => X ψ h) + v ∈ A ↔ (fun ψ => X ψ h) ∈ A
  rw [e1, e2, e2]
  exact hh

/-- **Full support**: the zero-one law and a positive mean. -/
theorem full_support {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {ν : Measure X}
    [ν.IsOpenPosMeasure] {A : Set X} {R : X → ℝ} (hR : ∀ x, 0 < R x) (hRm : AEMeasurable R (ν.restrict A))
    (hg : Cts U g) (H : IsGauss U (lk σ g) μ id)
    (hc : ∀ φ : Test U, ContinuousOn (potL (lk σ (sg g)) φ) (points U)) {M : Fld U → Measure X} (hMm : Measurable M)
    (hmean : ∀ B ⊆ A, MeasurableSet B → ∫⁻ h, M h B ∂μ = ∫⁻ x in B, ENNReal.ofReal (R x) ∂ν)
    (hw : ∀ (φ : Test U) (c : ℝ), ∀ᵐ h ∂μ, ∀ B ⊆ A, MeasurableSet B →
      (M (h + regular U (fun z => c * potL (lk σ (sg g)) φ z)) B = 0 ↔ M h B = 0)) :
    ∀ᵐ h ∂μ, ∀ B ⊆ A, IsOpen B → B.Nonempty → 0 < M h B := by
  have hP := H.prob
  have h1 : ∀ B ∈ TopologicalSpace.countableBasis X, ∀ᵐ h ∂μ, B ⊆ A → B.Nonempty → 0 < M h B := by
    intro B hB
    have hBo := TopologicalSpace.isOpen_of_mem_countableBasis hB
    have hBm := hBo.measurableSet
    by_cases hBA : B ⊆ A
    swap
    · exact ae_of_all _ fun _ h => absurd h hBA
    by_cases hBn : B.Nonempty
    swap
    · exact ae_of_all _ fun _ _ h => absurd h hBn
    have hS : MeasurableSet {h : Fld U | M h B = 0} := ((Measure.measurable_coe hBm).comp hMm) (measurableSet_singleton 0)
    rcases zero_one hg H hc hS fun φ c => (hw φ c).mono fun h hh => hh B hBA hBm with h0 | h0
    · exact (measure_eq_zero_iff_ae_notMem.1 h0).mono fun h hh _ _ => pos_iff_ne_zero.2 hh
    · exfalso
      have hae : ∀ᵐ h ∂μ, M h B = 0 := (prob_compl_eq_zero_iff hS).2 h0
      have hz := hmean B hBA hBm
      rw [lintegral_congr_ae (g := fun _ => 0) hae, lintegral_zero, eq_comm,
        lintegral_eq_zero_iff' (hRm.mono_measure (Measure.restrict_mono_set _ hBA)).ennreal_ofReal] at hz
      have hf : ∀ᵐ x ∂ν.restrict B, False := hz.mono fun x hx => by
        have : ENNReal.ofReal (R x) = 0 := hx
        exact absurd (ENNReal.ofReal_eq_zero.1 this) (not_le.2 (hR x))
      have : ν.restrict B = 0 := by rwa [eventually_false_iff_eq_bot, ae_eq_bot] at hf
      rw [Measure.restrict_eq_zero] at this
      exact (hBo.measure_pos ν hBn).ne' this
  filter_upwards [(ae_ball_iff (TopologicalSpace.countable_countableBasis X)).2 h1] with h hh B hBA hBo ⟨x, hx⟩
  obtain ⟨B', hB', hxB', hBB'⟩ := (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open hx hBo
  exact (hh B' hB' (hBB'.trans hBA) ⟨x, hxB'⟩).trans_le (measure_mono hBB')

end MoT.S03A5
