import IGBlueprint.Lib.N29_7FinChar
import IGBlueprint.Lib.N42_1FinGauss
import IGBlueprint.Lib.N24_3FinPush
import QuantumZipper.Proofs.GFF.Existence.GaussianSeries

/-! A field with Gaussian characters around a mean: its values on tests inside different components
are independent. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric

/-- Gaussian characters around the mean `m`, with the Green form of `S`, for the tests in `W`. -/
def GaussOn (J : Measure PlaneField) (S W : Set ℂ) (m : ℂ → ℝ) : Prop :=
  ∀ φ : TestC, tsupport (φ : ℂ → ℝ) ⊆ W →
    ∫ g : PlaneField, cis (g φ) ∂J = charGaussian (∫ z, m z * φ z) (greenCov S φ φ)

/-- The value of the field minus the mean. -/
def cen (m : ℂ → ℝ) (φ : TestC) (g : PlaneField) : ℝ := g φ - ∫ z, m z * φ z

theorem measurable_cen (m : ℂ → ℝ) (φ : TestC) : Measurable (cen m φ) :=
  (LQGMetric.measurable_distOn_apply φ).sub_const _

variable {S W : Set ℂ} {m : ℂ → ℝ} {J : Measure PlaneField}

theorem cen_add (hW : IsOpen W) (hm : ContinuousOn m W) {φ ψ : TestC} (hφ : tsupport (φ : ℂ → ℝ) ⊆ W)
    (hψ : tsupport (ψ : ℂ → ℝ) ⊆ W) (g : PlaneField) : cen m (φ + ψ) g = cen m φ g + cen m ψ g := by
  unfold cen
  have h1 : ∫ z, m z * (φ + ψ : TestC) z = (∫ z, m z * φ z) + ∫ z, m z * ψ z := by
    rw [← integral_add (integrable_mul hW hm hφ) (integrable_mul hW hm hψ)]
    exact integral_congr_ae (ae_of_all _ fun z => mul_add _ _ _)
  rw [h1, map_add]; ring

theorem cen_smul (c : ℝ) (φ : TestC) (g : PlaneField) : cen m (c • φ) g = c * cen m φ g := by
  unfold cen
  have h1 : ∫ z, m z * (c • φ : TestC) z = c * ∫ z, m z * φ z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show m z * (c * φ z) = c * (m z * φ z)
    ring
  rw [h1, map_smul, smul_eq_mul]; ring

theorem supp_add {φ ψ : TestC} (hφ : tsupport (φ : ℂ → ℝ) ⊆ W) (hψ : tsupport (ψ : ℂ → ℝ) ⊆ W) :
    tsupport ((φ + ψ : TestC) : ℂ → ℝ) ⊆ W := (tsupport_add (φ : ℂ → ℝ) ψ).trans (union_subset hφ hψ)

theorem supp_smul (c : ℝ) {φ : TestC} (hφ : tsupport (φ : ℂ → ℝ) ⊆ W) :
    tsupport ((c • φ : TestC) : ℂ → ℝ) ⊆ W := (tsupport_smul_subset_right (fun _ : ℂ => c) (φ : ℂ → ℝ)).trans hφ

/-- A finite linear combination of centred values is a centred value. -/
theorem exists_comb (hW : IsOpen W) (hm : ContinuousOn m W) {ι : Type*} (I : Finset ι) (c : ι → ℝ) (P : ι → TestC)
    (hP : ∀ i ∈ I, tsupport (P i : ℂ → ℝ) ⊆ W) :
    ∃ Φ : TestC, tsupport (Φ : ℂ → ℝ) ⊆ W ∧ ∀ g, ∑ i ∈ I, c i * cen m (P i) g = cen m Φ g := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun g => ?_⟩
    · have : ((0 : TestC) : ℂ → ℝ) = 0 := rfl
      rw [this, tsupport_zero]; exact empty_subset _
    · unfold cen
      have h1 : ∫ z, m z * (0 : TestC) z = 0 := by
        rw [← integral_zero ℂ ℝ (μ := volume)]
        exact integral_congr_ae (ae_of_all _ fun z => mul_zero _)
      rw [h1, map_zero, Finset.sum_empty, sub_zero]
  | insert a I ha ih =>
    obtain ⟨Φ, h1, h2⟩ := ih fun i hi => hP i (Finset.mem_insert_of_mem hi)
    have h3 := supp_smul (c a) (hP a (Finset.mem_insert_self _ _))
    refine ⟨c a • P a + Φ, supp_add h3 h1, fun g => ?_⟩
    rw [Finset.sum_insert ha, h2, cen_add hW hm h3 h1, cen_smul]

variable [IsProbabilityMeasure J]

/-- The centred values are centred Gaussian variables. -/
theorem cen_law (hS : Pit S) (h : GaussOn J S W m) {φ : TestC} (hφ : tsupport (φ : ℂ → ℝ) ⊆ W) :
    J.map (cen m φ) = gaussianReal 0 (greenCov S φ φ).toNNReal := by
  refine N42_1Fin.law_of_char (measurable_cen m φ).aemeasurable (gc_nonneg (A := hS.op) hS.anch hS.ne φ) fun t => ?_
  have h1 := h (t • φ) (supp_smul t hφ)
  have h2 : ∀ g, cis (t * cen m φ g) = cis (g (t • φ)) * cis (-∫ z, m z * (t • φ : TestC) z) := fun g => by
    rw [← N42_1Fin.cis_add, ← cen_smul]; rfl
  simp_rw [h2]
  rw [integral_mul_const, h1, ← N24_3Fin.charG_add, add_neg_cancel, mul_zero, gc_smul' hS]

theorem cen_memLp (hS : Pit S) (h : GaussOn J S W m) {φ : TestC} (hφ : tsupport (φ : ℂ → ℝ) ⊆ W) :
    MemLp (cen m φ) 2 J := by
  have h1 : MemLp id 2 (J.map (cen m φ)) := by
    rw [cen_law hS h hφ]; exact memLp_id_gaussianReal 2
  exact h1.comp_of_map (measurable_cen m φ).aemeasurable

theorem cen_var (hS : Pit S) (h : GaussOn J S W m) {φ : TestC} (hφ : tsupport (φ : ℂ → ℝ) ⊆ W) :
    Var[cen m φ; J] = greenCov S φ φ := by
  have hG : 0 ≤ greenCov S φ φ := gc_nonneg (A := hS.op) hS.anch hS.ne φ
  have h1 : Var[id; J.map (cen m φ)] = Var[id ∘ cen m φ; J] :=
    variance_map aemeasurable_id (measurable_cen m φ).aemeasurable
  rw [cen_law hS h hφ, variance_id_gaussianReal] at h1
  rw [show cen m φ = id ∘ cen m φ from rfl, ← h1, Real.coe_toNNReal _ hG]

/-- The covariance of two centred values is the Green form. -/
theorem cen_cov (hS : Pit S) (hW : IsOpen W) (hm : ContinuousOn m W) (h : GaussOn J S W m) {φ ψ : TestC}
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ W) (hψ : tsupport (ψ : ℂ → ℝ) ⊆ W) :
    cov[cen m φ, cen m ψ; J] = greenCov S φ ψ := by
  have h1 := variance_add (cen_memLp hS h hφ) (cen_memLp hS h hψ)
  have h2 : cen m φ + cen m ψ = cen m (φ + ψ) := funext fun g => (cen_add hW hm hφ hψ g).symm
  rw [h2, cen_var hS h (supp_add hφ hψ), cen_var hS h hφ, cen_var hS h hψ] at h1
  have e1 : greenCov S (φ + ψ : TestC) (φ + ψ : TestC) = ‖rz hS.op φ + rz hS.op ψ‖ ^ 2 := by
    rw [← rz_add hS.anch hS.ne]; exact gc_self (A := hS.op) hS.anch (φ + ψ)
  have e2 : greenCov S φ φ = ‖rz hS.op φ‖ ^ 2 := gc_self (A := hS.op) hS.anch φ
  have e3 : greenCov S ψ ψ = ‖rz hS.op ψ‖ ^ 2 := gc_self (A := hS.op) hS.anch ψ
  have e4 : greenCov S φ ψ = ⟪rz hS.op φ, rz hS.op ψ⟫ := gc_eq (A := hS.op) hS.anch φ ψ
  rw [e1, e2, e3, norm_add_sq_real] at h1
  rw [e4]; linarith

theorem cen_process (hS : Pit S) (hW : IsOpen W) (hm : ContinuousOn m W) (h : GaussOn J S W m) {T : Type*}
    (P : T → TestC) (hP : ∀ t, tsupport (P t : ℂ → ℝ) ⊆ W) : IsGaussianProcess (fun t => cen m (P t)) J := by
  refine QuantumZipper.GFFExist.gs_isGaussianProcess (fun t => (measurable_cen m _).aemeasurable) fun I c => ?_
  obtain ⟨Φ, h1, h2⟩ := exists_comb hW hm (Finset.univ : Finset I) c (fun i => P i) fun i _ => hP i
  refine ⟨(greenCov S Φ Φ).toNNReal, ?_, ?_⟩
  · simp_rw [h2]; exact (measurable_cen m Φ).aemeasurable
  · simp_rw [h2]; exact cen_law hS h h1

/-- A test in an open set has finite dual norm. -/
theorem dual_lt (hS : Pit S) {φ : TestC} (hφ : tsupport (φ : ℂ → ℝ) ⊆ S) :
    QuantumZipper.dualNormSq S (QuantumZipper.zeroSpace S) (QuantumZipper.testMeasPos φ) < ⊤ ∧
      QuantumZipper.dualNormSq S (QuantumZipper.zeroSpace S) (QuantumZipper.testMeasNeg φ) < ⊤ := by
  have hSm : MeasurableSet Sᶜ := hS.closed.measurableSet
  have h0 : ∀ x ∈ Sᶜ, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hφ h)
  have h1 : (QuantumZipper.testMeasPos φ).restrict S = QuantumZipper.testMeasPos φ :=
    Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]; exact LQGMetric.GM.testMeasPos_eq_zero_of_eqOn hSm h0)
  have h2 : (QuantumZipper.testMeasNeg φ).restrict S = QuantumZipper.testMeasNeg φ :=
    Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]; exact LQGMetric.GM.testMeasNeg_eq_zero_of_eqOn hSm h0)
  have h3 := (anch_pos (A := hS.op) hS.anch φ).2.2
  have h4 := (anch_neg (A := hS.op) hS.anch φ).2.2
  exact ⟨by rw [← h1]; exact h3, by rw [← h2]; exact h4⟩

/-- Tests in different components of `S` have zero Green form. -/
theorem green_zero (hS : Pit S) {C C' : Set ℂ} (hC : IsComp S C) (hC' : Disjoint C C') {φ ψ : TestC}
    (hCS : C ⊆ S) (hC'S : C' ⊆ S) (hφ : tsupport (φ : ℂ → ℝ) ⊆ C) (hψ : tsupport (ψ : ℂ → ℝ) ⊆ C') :
    greenCov S φ ψ = 0 := by
  have hSo : IsOpen S := isClosed_compl_iff.1 hS.closed
  have hCo : IsOpen C := by obtain ⟨z, -, rfl⟩ := hC; exact hSo.connectedComponentIn
  exact LQGMetric.GM.zeroGFFTestCov_eq_zero_of_split (union_sdiff_cancel hCS).symm hCo
    (N4_5J.isOpen_diff_comp hSo hC) disjoint_sdiff_right
    (fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx.2 (hφ h))
    (fun x hx => image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_left.1 hC' hx (hψ h))
    (dual_lt hS (hφ.trans hCS)).1 (dual_lt hS (hφ.trans hCS)).2 (dual_lt hS (hψ.trans hC'S)).1
    (dual_lt hS (hψ.trans hC'S)).2

/-- The Green form of a test in a component is the Green form of the component. -/
theorem green_comp (hS : Pit S) {C : Set ℂ} (hC : IsComp S C) (hCS : C ⊆ S) {φ : TestC}
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ C) : greenCov S φ φ = greenCov C φ φ := by
  have hSo : IsOpen S := isClosed_compl_iff.1 hS.closed
  have hCo : IsOpen C := by obtain ⟨z, -, rfl⟩ := hC; exact hSo.connectedComponentIn
  have h0 : ∀ x ∈ S \ C, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx.2 (hφ h)
  exact LQGMetric.GM.zeroGFFTestCov_union_eq_left (union_sdiff_cancel hCS).symm hCo
    (N4_5J.isOpen_diff_comp hSo hC) disjoint_sdiff_right h0 h0

/-- **Centred values on tests in different components are independent.** -/
theorem cen_indep (hS : Pit S) (hW : IsOpen W) (hm : ContinuousOn m W) (h : GaussOn J S W m) {n : ℕ} {T : Type}
    (C : Fin n → Set ℂ) (hC : ∀ i, IsComp S (C i)) (hCS : ∀ i, C i ⊆ S) (hCW : ∀ i, C i ⊆ W)
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (P : Fin n → T → TestC)
    (hP : ∀ i t, tsupport (P i t : ℂ → ℝ) ⊆ C i) :
    iIndepFun (fun i g t => cen m (P i t) g) J :=
  IsGaussianProcess.iIndepFun_of_covariance_eq_zero (X := fun i t => cen m (P i t))
    (cen_process hS hW hm h (fun s : (_ : Fin n) × T => P s.1 s.2) fun s => (hP _ _).trans (hCW _))
    (fun i t => (measurable_cen m _).aemeasurable) fun i j hij s t => by
      rw [cen_cov hS hW hm h ((hP i s).trans (hCW i)) ((hP j t).trans (hCW j))]
      exact green_zero hS (hC i) (hd i j hij) (hCS i) (hCS j) (hP i s) (hP j t)

end IGBlueprint.Lib.N29_7Fin
