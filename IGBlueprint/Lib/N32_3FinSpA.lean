import IGBlueprint.Lib.N30_4FinFldC
import IGBlueprint.Lib.N25_3FinDetPin
import IGBlueprint.Lib.N32_3FinDefs
import IGBlueprint.Lib.N2_2Law
import QuantumZipper.Proofs.GFF.K3.DisjointUnion

/-!
# Node 32.3, Gaussian steps: the covariance of two parts, and vanishing of integrals against characters

`gc_split`: the Green covariance of an open set with two open parts is the sum of those of the parts. `gc_off`, `gc_sum`: tests which
vanish on one part. `zeroC`: a complex function whose integrals against the events of `Z` and the characters of `W` vanish has
integral zero on every event of `(Z, W)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real RealInnerProductSpace Classical

namespace IGBlueprint.Lib.N32_3FinSp
open IGBlueprint IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N25_3Fin LQGMetric QuantumZipper QuantumZipper.K3
open IGBlueprint.Lib.N32_3Fin (Parts)

/-! ### The covariance of two parts -/

section Green
variable {O A B : Window}

theorem dn_fin (hO : ZBAdmissible O) (ρ : TestC) :
    dualNormSq (O : Set ℂ) (zeroSpace O) (testMeasPos ρ) ≠ ⊤ ∧ dualNormSq (O : Set ℂ) (zeroSpace O) (testMeasNeg ρ) ≠ ⊤ ∧
      dualNormSq (O : Set ℂ) (zeroSpace O) (testMeasPos ρ + testMeasPos ρ) ≠ ⊤ ∧
      dualNormSq (O : Set ℂ) (zeroSpace O) (testMeasPos ρ + testMeasNeg ρ) ≠ ⊤ ∧
      dualNormSq (O : Set ℂ) (zeroSpace O) (testMeasNeg ρ + testMeasPos ρ) ≠ ⊤ ∧
      dualNormSq (O : Set ℂ) (zeroSpace O) (testMeasNeg ρ + testMeasNeg ρ) ≠ ⊤ := by
  have : IsFiniteMeasure (testMeasPos ρ) := (K3.isGoodMeas_withDensity ρ.continuous ρ.hasCompactSupport).1
  have : IsFiniteMeasure (testMeasNeg ρ) := (K3.isGoodMeas_withDensity ρ.continuous.neg ρ.hasCompactSupport.neg).1
  obtain ⟨h1, h2⟩ := SupercriticalConformalCovariance.Markov.admissible_indicator_test hgm.1 hO ρ
  have hm := O.isOpen.measurableSet
  rw [InteractingSLE.GFF.testMeasPos_indicator hm] at h1
  rw [InteractingSLE.GFF.testMeasNeg_indicator hm] at h2
  have hD := isDNSpace_zeroSpace (O : Set ℂ)
  have key : ∀ μ : Measure ℂ, IsFiniteMeasure μ → IsAdmissibleDual O (zeroSpace O) (μ.restrict O) →
      dualNormSq (O : Set ℂ) (zeroSpace O) μ ≠ ⊤ := fun μ _ h => by
    rw [K3.dualNormSq_zeroSpace_restrict O.isOpen]
    exact h.2.2.ne
  have key2 : ∀ μ ν : Measure ℂ, IsFiniteMeasure μ → IsFiniteMeasure ν → IsAdmissibleDual O (zeroSpace O) (μ.restrict O) →
      IsAdmissibleDual O (zeroSpace O) (ν.restrict O) → dualNormSq (O : Set ℂ) (zeroSpace O) (μ + ν) ≠ ⊤ :=
    fun μ ν _ _ h h' => key _ inferInstance (by rw [Measure.restrict_add]; exact IsAdmissibleDual.add hD h h')
  exact ⟨key _ inferInstance h1, key _ inferInstance h2, key2 _ _ inferInstance inferInstance h1 h1,
    key2 _ _ inferInstance inferInstance h1 h2, key2 _ _ inferInstance inferInstance h2 h1,
    key2 _ _ inferInstance inferInstance h2 h2⟩

/-- **The Green covariance of an open set with two open parts.** -/
theorem gc_split (hO : ZBAdmissible O) (hP : Parts O A B) (ρ : PlaneTest) :
    greenCov (points O) ρ ρ = greenCov (points A) ρ ρ + greenCov (points B) ρ ρ := by
  have hA : A ≤ O := fun z hz => hP.1.symm.subset (Or.inl hz)
  have hB : B ≤ O := fun z hz => hP.1.symm.subset (Or.inr hz)
  have e : ∀ μ : Measure ℂ, dualNormSq (points O) (zeroSpace (points O)) μ =
      dualNormSq (points A) (zeroSpace (points A)) μ + dualNormSq (points B) (zeroSpace (points B)) μ := fun μ => by
    rw [hP.1]; exact dualNormSq_union_of_disjoint A.isOpen B.isOpen hP.2 μ
  have e2 : ∀ μ : Measure ℂ, dualNormSq (points O) (zeroSpace (points O)) μ ≠ ⊤ →
      (dualNormSq (points O) (zeroSpace (points O)) μ).toReal = (dualNormSq (points A) (zeroSpace (points A)) μ).toReal +
        (dualNormSq (points B) (zeroSpace (points B)) μ).toReal := fun μ h => by
    rw [e μ] at h ⊢
    exact ENNReal.toReal_add (ENNReal.add_ne_top.1 h).1 (ENNReal.add_ne_top.1 h).2
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dn_fin hO ρ
  unfold greenCov zeroGFFTestCov dualCov
  rw [e2 _ h1, e2 _ h2, e2 _ h3, e2 _ h4, e2 _ h5, e2 _ h6]
  ring

theorem gc_loc (hA : ZBAdmissible A) {ρ σ : PlaneTest} (h : ∀ z ∈ points A, ρ z = σ z) :
    greenCov (points A) ρ ρ = greenCov (points A) σ σ := by
  have h1 := norm_rv_sq hA ρ
  rw [rv_congr hA h, norm_rv_sq hA σ] at h1
  exact h1.symm

theorem gc_zero (hA : ZBAdmissible A) {ρ : PlaneTest} (h : ∀ z ∈ points A, ρ z = 0) : greenCov (points A) ρ ρ = 0 := by
  have h1 := norm_rv_sq hA ρ
  have h2 : rv A ρ = rv A ((0 : ℝ) • ρ) := rv_congr hA fun x hx => by
    show ρ x = 0 * ρ x
    rw [h x hx, zero_mul]
  rw [h2, rv_smul hA, zero_smul, norm_zero] at h1
  rw [← sq_eq_zero_iff (a := (0 : ℝ)) |>.2 rfl]
  exact h1.symm

theorem gc_nonneg (hA : ZBAdmissible A) (ρ : PlaneTest) : 0 ≤ greenCov (points A) ρ ρ := by
  have h1 := norm_rv_sq hA ρ
  exact (sq_nonneg _).trans h1.le

theorem adm_parts (hO : ZBAdmissible O) (hP : Parts O A B) : ZBAdmissible A ∧ ZBAdmissible B :=
  ⟨InteractingSLE.GFF.zbAdmissible_mono (fun _ hz => hP.1.symm.subset (Or.inl hz)) hO,
    InteractingSLE.GFF.zbAdmissible_mono (fun _ hz => hP.1.symm.subset (Or.inr hz)) hO⟩

/-- A test which vanishes on the first part. -/
theorem gc_off (hO : ZBAdmissible O) (hP : Parts O A B) {φ : PlaneTest} (hφ : ∀ z ∈ points A, φ z = 0) :
    greenCov (points O) φ φ = greenCov (points B) φ φ := by
  rw [gc_split hO hP, gc_zero (adm_parts hO hP).1 hφ, zero_add]

/-- The sum of a test which vanishes on the second part and a test which vanishes on the first part. -/
theorem gc_sum (hO : ZBAdmissible O) (hP : Parts O A B) {ψ φ : PlaneTest} (hψ : ∀ z ∈ points B, ψ z = 0)
    (hφ : ∀ z ∈ points A, φ z = 0) : greenCov (points O) (ψ + φ : PlaneTest) (ψ + φ : PlaneTest) =
      greenCov (points O) ψ ψ + greenCov (points B) φ φ := by
  obtain ⟨hA, hB⟩ := adm_parts hO hP
  rw [gc_split hO hP, gc_split hO hP ψ, gc_zero hB hψ, add_zero,
    gc_loc hA (σ := ψ) fun z hz => by show ψ z + φ z = ψ z; rw [hφ z hz, add_zero],
    gc_loc hB (σ := φ) fun z hz => by show ψ z + φ z = φ z; rw [hψ z hz, zero_add]]

theorem off_of_supp {φ : PlaneTest} {S T : Set ℂ} (h : tsupport (φ : ℂ → ℝ) ⊆ S) (hd : Disjoint S T) : ∀ z ∈ T, φ z = 0 :=
  fun _ hz => image_eq_zero_of_notMem_tsupport fun h1 => hd.le_bot ⟨h h1, hz⟩

end Green

/-! ### Integrals against characters -/

section Char
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Laws of families of numbers** are determined by the characters of the finite combinations. -/
theorem law_reads {ι : Type} {μ ν : Measure (ι → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ p : Finset ι × (ι → ℝ), ∫ w, cis (∑ i ∈ p.1, p.2 i * w i) ∂μ = ∫ w, cis (∑ i ∈ p.1, p.2 i * w i) ∂ν) : μ = ν := by
  let Pf : ∀ J : Finset ι, Measure (∀ j : J, ℝ) := fun J => μ.map J.restrict
  have hfin : ∀ J, IsFiniteMeasure (Pf J) := fun J => inferInstance
  refine IsProjectiveLimit.unique (P := Pf) (fun J => rfl) (fun J => ?_)
  show ν.map J.restrict = μ.map J.restrict
  have hJ : Measurable (J.restrict : (ι → ℝ) → (J → ℝ)) := Finset.measurable_restrict J
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_apply, charFunDual_apply]
  have hc : Continuous fun x : J → ℝ => Complex.exp (((L x : ℝ) : ℂ) * Complex.I) := by fun_prop
  rw [integral_map hJ.aemeasurable hc.aestronglyMeasurable, integral_map hJ.aemeasurable hc.aestronglyMeasurable]
  let u : ι → ℝ := fun i => if hi : i ∈ J then L (Pi.single ⟨i, hi⟩ 1) else 0
  have key : ∀ x : ι → ℝ, Complex.exp (((L (J.restrict x) : ℝ) : ℂ) * Complex.I) = cis (∑ i ∈ J, u i * x i) := by
    intro x
    unfold cis
    rw [N2_2Law.strongDual_apply_pi, ← Finset.sum_coe_sort J]
    congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u, i.2, dite_true, Finset.restrict]
    ring
  simp only [key]
  exact (h (J, u)).symm

/-- **Vanishing against characters.** -/
theorem zeroC {X Y ι : Type} [MeasurableSpace X] [MeasurableSpace Y] {Z : Ω → X} (hZ : Measurable Z) {W : Ω → Y}
    (hW : Measurable W) (c : ι → Y → ℂ) (hc : ∀ i, Measurable (c i)) (hc1 : ∀ i y, ‖c i y‖ ≤ 1)
    (hcj : ∀ i, ∃ j, ∀ y, c j y = (starRingEnd ℂ) (c i y))
    (hdet : ∀ μ ν : Measure Y, IsFiniteMeasure μ → IsFiniteMeasure ν → (∀ i, ∫ y, c i y ∂μ = ∫ y, c i y ∂ν) → μ = ν)
    {q : Ω → ℂ} (hq : Integrable q P)
    (h0 : ∀ B, MeasurableSet B → ∀ i, ∫ x, wt (Z ⁻¹' B) x * q x * c i (W x) ∂P = 0)
    {D : Set Ω} (hD : MeasurableSet[observed fun x => (Z x, W x)] D) : ∫ x in D, q x ∂P = 0 := by
  have hmeas : Measurable fun x => (Z x, W x) := hZ.prodMk hW
  have hwm : ∀ B, MeasurableSet B → Measurable (wt (Z ⁻¹' B)) := fun B hB =>
    Complex.measurable_ofReal.comp (measurable_const.indicator (hZ hB))
  have hint : ∀ B, MeasurableSet B → ∀ i, ∀ g : Ω → ℂ, Integrable g P → Integrable (fun x => wt (Z ⁻¹' B) x * g x * c i (W x)) P :=
    fun B hB i g hg => by
      have h1 : Integrable (fun x => wt (Z ⁻¹' B) x * g x) P :=
        hg.bdd_mul (hwm B hB).aestronglyMeasurable (ae_of_all _ fun x => norm_wt _ x)
      simp_rw [mul_comm _ (c i _)]
      exact h1.bdd_mul ((hc i).comp hW).aestronglyMeasurable (ae_of_all _ fun x => hc1 i _)
  -- the conjugate function
  have h0' : ∀ B, MeasurableSet B → ∀ i, ∫ x, wt (Z ⁻¹' B) x * (starRingEnd ℂ) (q x) * c i (W x) ∂P = 0 := fun B hB i => by
    obtain ⟨j, hj⟩ := hcj i
    have h1 := congrArg (starRingEnd ℂ) (h0 B hB j)
    rw [← integral_conj, map_zero] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show _ = (starRingEnd ℂ) (wt (Z ⁻¹' B) x * q x * c j (W x))
    rw [map_mul, map_mul, hj, Complex.conj_conj, show (starRingEnd ℂ) (wt (Z ⁻¹' B) x) = wt (Z ⁻¹' B) x from
      Complex.conj_ofReal _]
  have real : ∀ u : Ω → ℝ, Integrable u P → (∀ B, MeasurableSet B → ∀ i, ∫ x, wt (Z ⁻¹' B) x * (u x : ℂ) * c i (W x) ∂P = 0) →
      ∫ x in D, u x ∂P = 0 := fun u hu h => by
    have h1 : P[u | observed fun x => (Z x, W x)] =ᵐ[P] 0 := by
      refine condExp_zero_of_char hmeas (fun (i : {B : Set X // MeasurableSet B} × ι) p => wt i.1.1 p.1 * c i.2 p.2)
        (fun i => ?_) (fun i p => ?_) (joint_ext c hc hdet) hu fun i => ?_
      · exact ((Complex.measurable_ofReal.comp (measurable_const.indicator i.1.2)).comp measurable_fst).mul
          ((hc i.2).comp measurable_snd)
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_wt _ _)).trans (hc1 _ _)
      · rw [← h i.1.1 i.1.2 i.2]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        show (u x : ℂ) * (wt i.1.1 (Z x) * _) = wt (Z ⁻¹' i.1.1) x * (u x : ℂ) * _
        rw [show wt (Z ⁻¹' i.1.1) x = wt i.1.1 (Z x) from rfl]; ring
    refine (setIntegral_condExp hmeas.comap_le hu hD).symm.trans ?_
    refine (setIntegral_congr_ae (g := fun _ => 0) (hmeas.comap_le _ hD) (h1.mono fun x hx _ => hx)).trans ?_
    exact integral_zero _ _
  have hqc : Integrable (fun x => (starRingEnd ℂ) (q x)) P := (Complex.conjLIE.integrable_comp_iff).2 hq
  have hre := real (fun x => (q x).re) hq.re fun B hB i => by
    have h1 := congrArg₂ (· + ·) (h0 B hB i) (h0' B hB i)
    simp only [add_zero] at h1
    rw [← integral_add (hint B hB i q hq) (hint B hB i _ hqc)] at h1
    have h2 : ∀ x, wt (Z ⁻¹' B) x * q x * c i (W x) + wt (Z ⁻¹' B) x * (starRingEnd ℂ) (q x) * c i (W x) =
        2 * (wt (Z ⁻¹' B) x * ((q x).re : ℂ) * c i (W x)) := fun x => by
      rw [Complex.re_eq_add_conj]; ring
    simp only [h2] at h1
    rw [integral_const_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left two_ne_zero
  have him := real (fun x => (q x).im) hq.im fun B hB i => by
    have h1 := congrArg₂ (· - ·) (h0 B hB i) (h0' B hB i)
    simp only [sub_zero] at h1
    rw [← integral_sub (hint B hB i q hq) (hint B hB i _ hqc)] at h1
    have h2 : ∀ x, wt (Z ⁻¹' B) x * q x * c i (W x) - wt (Z ⁻¹' B) x * (starRingEnd ℂ) (q x) * c i (W x) =
        2 * Complex.I * (wt (Z ⁻¹' B) x * ((q x).im : ℂ) * c i (W x)) := fun x => by
      rw [Complex.im_eq_sub_conj]
      have := Complex.I_ne_zero
      field_simp
    simp only [h2] at h1
    rw [integral_const_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have h3 := integral_re_add_im (𝕜 := ℂ) (μ := P.restrict D) (f := q) hq.integrableOn
  refine h3.symm.trans ?_
  show ((∫ x in D, (q x).re ∂P : ℝ) : ℂ) + ((∫ x in D, (q x).im ∂P : ℝ) : ℂ) * Complex.I = 0
  rw [hre, him]; simp

end Char

end IGBlueprint.Lib.N32_3FinSp
