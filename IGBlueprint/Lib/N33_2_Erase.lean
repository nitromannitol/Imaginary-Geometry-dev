import IGBlueprint.S33VisitsData
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.N4_1Proj
import IGBlueprint.Lib.N24_1DiskSurvival

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 33.2, task 12: erasing a larger orthonormal family absorbs the smaller one, so the
completed sigma fields of the remainders decrease. -/

namespace IGBlueprint.Lib.N33_2

open Laplacian QuantumZipper.K3

theorem dirPair_eq_integral_dirTest {U : Window} (v w : Test U) :
    ∫ z, (v : ℂ → ℝ) z * dirTest w z = dirPair (points U) v w := by
  have hv2 : ContDiff ℝ 2 (v : ℂ → ℝ) := v.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hw2 : ContDiff ℝ 2 (w : ℂ → ℝ) := w.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hv1 : ContDiff ℝ 1 (v : ℂ → ℝ) := hv2.of_le one_le_two
  have hw1 : ContDiff ℝ 1 (w : ℂ → ℝ) := hw2.of_le one_le_two
  have hset : ∀ f : ℂ → ℝ, tsupport f ⊆ points U →
      ∫ z in points U, ‖fderiv ℝ f z‖ ^ 2 = ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
    intro f hf
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have : fderiv ℝ f z = 0 := by
      by_contra h
      exact hz (hf (support_fderiv_subset ℝ (Function.mem_support.2 h)))
    simp [this]
  have hsum : ContDiff ℝ 1 ((v : ℂ → ℝ) + (w : ℂ → ℝ)) := hv1.add hw1
  have hvs : tsupport (v : ℂ → ℝ) ⊆ points U := v.tsupport_subset
  have hws : tsupport (w : ℂ → ℝ) ⊆ points U := w.tsupport_subset
  have hvws : tsupport ((v : ℂ → ℝ) + (w : ℂ → ℝ)) ⊆ points U :=
    (tsupport_add _ _).trans (union_subset hvs hws)
  have hint : ∀ f g : ℂ → ℝ, ContDiff ℝ 1 f → ContDiff ℝ 1 g → HasCompactSupport g →
      Integrable (fun z => gradInner f g z) := by
    intro f g hf hg hc
    have h : ∀ d : ℂ, Integrable (fun z => fderiv ℝ f z d * fderiv ℝ g z d) := fun d =>
      (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hc.fderiv_apply (𝕜 := ℝ) d).mul_left
    exact (h 1).add (h Complex.I)
  have hexp : ∀ z, ‖fderiv ℝ ((v : ℂ → ℝ) + (w : ℂ → ℝ)) z‖ ^ 2 =
      ‖fderiv ℝ (v : ℂ → ℝ) z‖ ^ 2 + 2 * gradInner v w z + ‖fderiv ℝ (w : ℂ → ℝ) z‖ ^ 2 := by
    intro z
    simp only [norm_fderiv_sq_eq_gradInner, gradInner]
    rw [fderiv_add (hv1.differentiable one_ne_zero z) (hw1.differentiable one_ne_zero z)]
    simp only [ContinuousLinearMap.add_apply]
    ring
  have hsq : ∀ f : ℂ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun z => ‖fderiv ℝ f z‖ ^ 2) := by
    intro f hf hc
    simp only [norm_fderiv_sq_eq_gradInner]
    exact hint f f hf hf hc
  have hG : ∫ z, gradInner v w z = 2 * π * dirPair (points U) v w := by
    have hvsq := hsq v hv1 v.hasCompactSupport
    have hwsq := hsq w hw1 w.hasCompactSupport
    have hg2 : Integrable (fun z => 2 * gradInner v w z) :=
      (hint v w hv1 hw1 w.hasCompactSupport).const_mul 2
    have hfirst : Integrable
        (fun z => ‖fderiv ℝ (v : ℂ → ℝ) z‖ ^ 2 + 2 * gradInner v w z) := hvsq.add hg2
    have e : ∫ z, ‖fderiv ℝ ((v : ℂ → ℝ) + (w : ℂ → ℝ)) z‖ ^ 2 =
        (∫ z, ‖fderiv ℝ (v : ℂ → ℝ) z‖ ^ 2) + 2 * (∫ z, gradInner v w z) +
          ∫ z, ‖fderiv ℝ (w : ℂ → ℝ) z‖ ^ 2 := by
      simp only [hexp]
      rw [integral_add hfirst hwsq, integral_add hvsq hg2, integral_const_mul]
    unfold dirPair energy QuantumZipper.dirichletEnergyOn
    rw [hset _ hvws, hset _ hvs, hset _ hws, e]
    field_simp
    ring
  have hF := integral_gradInner_eq_neg_integral_mul_laplacian hv1 hw2 w.hasCompactSupport
  have e : (fun z => (v : ℂ → ℝ) z * dirTest w z) =
      fun z => (2 * π)⁻¹ * -((v : ℂ → ℝ) z * Δ (w : ℂ → ℝ) z) := by
    funext z
    rw [N24_1.dirTest_apply, N2_2Integrand.negLap_eq hw2]
    ring
  rw [e, integral_const_mul, integral_neg, ← hF, hG]
  field_simp

theorem regular_dirTest {U : Window} (v w : Test U) :
    regular U v (dirTest w) = dirPair (points U) v w := by
  rw [N25_2.regular_apply (v.continuous.continuousOn.locallyIntegrableOn U.isOpen.measurableSet),
    dirPair_eq_integral_dirTest]

theorem remainder_remainder {U : Window} {a b : ℕ} (v : Fin a → Test U) (w : Fin b → Test U)
    (hv : OrthonormalTests v) (hw : OrthonormalTests w) (hr : range v ⊆ range w)
    (m : ℂ → ℝ) (h : Fld U) :
    remainder w m (remainder v m h) = remainder w m h := by
  have hex : ∀ i, ∃ j, w j = v i := fun i => hr (mem_range_self i)
  choose σ hσ using hex
  set c := coefficients v m h with hc
  have hcoef : ∀ j, coefficients w m (remainder v m h) j =
      coefficients w m h j - ∑ i, c i * (if σ i = j then 1 else 0) := by
    intro j
    have e : remainder v m h - regular U m =
        (h - regular U m) - ∑ i, c i • regular U (v i) := by
      rw [remainder, ← hc]
      abel
    simp only [coefficients]
    rw [e, sub_apply, sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, regular_dirTest, ← hσ i, hw]
  have hsum : ∑ j, coefficients w m (remainder v m h) j • regular U (w j) =
      (∑ j, coefficients w m h j • regular U (w j)) - ∑ i, c i • regular U (v i) := by
    simp only [hcoef, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_ite, ite_smul, hσ i]
  have e2 : remainder v m h = h - ∑ i, c i • regular U (v i) := by rw [remainder, ← hc]
  calc remainder w m (remainder v m h)
      = remainder v m h - ∑ j, coefficients w m (remainder v m h) j • regular U (w j) := rfl
    _ = remainder w m h := by
        rw [hsum]
        nth_rewrite 1 [e2]
        rw [remainder]
        abel

/-- A set which agrees almost surely with a `J`-set belongs to `J`, when `J` contains a
completed sigma field. -/
theorem measurableSet_of_ae_eq_readSigma {Ω H : Type} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace H] (P : Measure Ω) (F : Ω → H) (J : MeasurableSpace Ω)
    (hJ : letI := mΩ; readSigma P F ≤ J) {A B : Set Ω} (hA : MeasurableSet[mΩ] A)
    (hB : MeasurableSet[mΩ] B)
    (hBJ : MeasurableSet[J] B) (hab : A =ᵐ[P] B) : MeasurableSet[J] A := by
  letI : MeasurableSpace Ω := mΩ
  have hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[J] N := by
    intro N hN h0
    refine hJ _ (MeasurableSpace.measurableSet_generateFrom ⟨hN, ∅, ?_, ?_⟩)
    · exact @MeasurableSet.empty Ω (observed F)
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
      simp [hx]
  have h1 := hnull (A \ B) (hA.diff hB) (ae_le_set.1 hab.le)
  have h2 := hnull (B \ A) (hB.diff hA) (ae_le_set.1 hab.symm.le)
  have e : A = (B ∪ (A \ B)) \ (B \ A) := by
    ext x
    by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;> simp [hx, hy]
  rw [e]
  exact (hBJ.union h1).diff h2

theorem Erase {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (U : Window) (m : ℂ → ℝ) (h : Ω → Fld U) (G : MeasurableSpace Ω) (W : Ω → Window)
    (hG : G ≤ mΩ) (hw : ∀ᵐ x ∂P, W x ≤ U) (hr : letI := mΩ; Recorded P G W)
    (hu : Greenian U) (hm : Harmonic (points U) m) (hh : letI := mΩ; GFF P h m)
    (ht : letI := mΩ; ProjectionTest P G h m (points ∘ W))
    (d : ℕ → ℕ) (v : ∀ i, Fin (d i) → Test U) (r : ℕ → Ω → ℕ)
    (hc : (∀ i, OrthonormalTests (v i)) ∧ (∀ n, Measurable[G] (r n)) ∧
    (∀ᵐ x ∂P, ∀ n, (∀ i, tsupport (v (r n x) i) ⊆ points (W x)) ∧
      range (v (r n x)) ⊆ range (v (r (n+1) x))) ∧
    ∀ φ : Test U, ∀ᵐ x ∂P,
      Tendsto (fun n => ∑ i, (against (v (r n x) i) φ)^2)
        atTop (𝓝 (greenCov (points (W x)) φ φ))) :
    let R := fun n x => remainder (v (r n x)) m (h x)
    let J := fun n => G ⊔ (letI := mΩ; readSigma P (R n))
    Antitone J ∧ (∀ n, G ≤ J n) ∧ (∀ n, J n ≤ mΩ) := by
  letI : MeasurableSpace Ω := mΩ
  intro R J
  obtain ⟨hon, hrm, hnest, -⟩ := hc
  have hhm : Measurable h := hh.2.1
  have hle : ∀ n, J n ≤ mΩ := fun n =>
    sup_le hG (MeasurableSpace.generateFrom_le fun A hA => hA.1)
  have hΦ : Measurable fun p : ℕ × Fld U => remainder (v p.1) m p.2 :=
    measurable_from_prod_countable_right fun k => N4_1.measurable_remainder (v k) m
  have hR : ∀ n, Measurable (R n) := fun n =>
    hΦ.comp (((hrm n).mono hG le_rfl).prodMk hhm)
  refine ⟨antitone_nat_of_succ_le fun n => sup_le le_sup_left ?_, fun n => le_sup_left, hle⟩
  refine MeasurableSpace.generateFrom_le fun A hA => ?_
  obtain ⟨hAm, B', hB', hAB⟩ := hA
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB'
  set Z : Ω → Fld U := fun x => remainder (v (r (n+1) x)) m (R n x) with hZ
  have hZR : ∀ᵐ x ∂P, Z x = R (n+1) x := by
    filter_upwards [hnest] with x hx
    exact remainder_remainder _ _ (hon _) (hon _) (hx n).2 m (h x)
  have hRn : Measurable[J n] (R n) := by
    refine measurable_iff_comap_le.2 ?_
    rintro _ ⟨C, hC, rfl⟩
    refine (le_sup_right : readSigma P (R n) ≤ J n) _
      (MeasurableSpace.measurableSet_generateFrom ⟨hR n hC, R n ⁻¹' C, ?_, .of_forall fun _ => Iff.rfl⟩)
    exact ⟨C, hC, rfl⟩
  have hZJ : Measurable[J n] Z :=
    hΦ.comp (((hrm (n+1)).mono le_sup_left le_rfl).prodMk hRn)
  refine measurableSet_of_ae_eq_readSigma P (R n) (J n) le_sup_right hAm
    (hle n _ (hZJ hB)) (hZJ hB) ?_
  refine eventuallyEq_set.2 ?_
  filter_upwards [hAB, hZR] with x h1 h2
  change x ∈ A ↔ Z x ∈ B
  rw [h2]
  exact h1

end IGBlueprint.Lib.N33_2
