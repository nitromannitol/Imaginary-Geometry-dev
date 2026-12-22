import IGBlueprint.Lib.N2_2Cond
import QuantumZipper.Proofs.GFF.K3.BubbleGates
import InteractingSLE.Spec.Supplement.GW3LawJointIndep

/-! # Node 4.1, the stop kernel: the Green form of shrinking domains

If the open sets `D n ⊆ ℍ` contain the open set `U` and `D n \ U` lies in a closed disc of radius
`r n → 0` about a point off `ℍ`, then the zero-boundary Green forms of `D n` converge to that of
`U` (`tendsto_greenCov_shrink`). This is the gate lemma `K3.tendsto_dualNormSq_gates` applied to the
positive and negative parts of the test. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Kernel

open IGBlueprint QuantumZipper QuantumZipper.K3

variable {D : ℕ → Set ℂ} {U : Set ℂ} {p : ℂ} {r : ℕ → ℝ}

/-- The dual norms of a density that vanishes near the closing point converge. -/
theorem tendsto_dualNormSq_shrink (hD : ∀ n, IsOpen (D n)) (hDH : ∀ n, D n ⊆ QuantumZipper.H)
    (hU : IsOpen U) (hUD : ∀ n, U ⊆ D n) (hp : p.im ≤ 0) (hr0 : ∀ n, 0 < r n)
    (hr : Tendsto r atTop (𝓝 0)) (hgate : ∀ n, D n \ U ⊆ Metric.closedBall p (r n))
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) {M : ℝ≥0∞} (hM : M < ⊤) (hgM : ∀ z, g z ≤ M)
    {δ : ℝ} (hδ : 0 < δ) (hgδ : ∀ z ∈ Metric.closedBall p δ, g z = 0)
    (hgb : Bornology.IsBounded (support g)) :
    Tendsto (fun n => dualNormSq (D n) (zeroSpace (D n)) (volume.withDensity g)) atTop
      (𝓝 (dualNormSq U (zeroSpace U) (volume.withDensity g))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually (Iio_mem_nhds hδ))
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  set g' : ℂ → ℝ≥0∞ := U.indicator g with hg'
  have hg'm : Measurable g' := hg.indicator hU.measurableSet
  have hgfin : ∀ z, g z < ⊤ := fun z => (hgM z).trans_lt hM
  have hg'le : ∀ z, g' z ≤ g z := fun z => indicator_le_self _ _ _
  have hg'fin : ∀ z, g' z < ⊤ := fun z => (hg'le z).trans_lt (hgfin z)
  -- the two densities give the same integrals of the tests of a domain
  have key : ∀ V : Set ℂ, (∀ z ∈ V \ U, g z = 0) →
      dualNormSq V (zeroSpace V) (volume.withDensity g) =
        dualNormSq V (zeroSpace V) (volume.withDensity g') := by
    intro V hV
    refine InteractingSLE.Theorem14.GW3Joint.dualNormSq_congr_integral fun f hf => ?_
    rw [integral_withDensity_eq_integral_toReal_smul hg (Eventually.of_forall hgfin),
      integral_withDensity_eq_integral_toReal_smul hg'm (Eventually.of_forall hg'fin)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (g z).toReal • f z = (g' z).toReal • f z
    by_cases hzU : z ∈ U
    · rw [hg', indicator_of_mem hzU]
    by_cases hzV : z ∈ V
    · rw [hV z ⟨hzV, hzU⟩, hg', indicator_of_notMem hzU]
    · have : f z = 0 := by
        by_contra h
        exact hzV (hf.2.2 (subset_tsupport f h))
      rw [this, smul_zero, smul_zero]
  have hUU := key U (fun z hz => absurd hz.1 hz.2)
  have hDD : ∀ n, dualNormSq (D (n + N)) (zeroSpace (D (n + N))) (volume.withDensity g) =
      dualNormSq (D (n + N)) (zeroSpace (D (n + N))) (volume.withDensity g') := fun n =>
    key _ fun z hz => hgδ z (Metric.closedBall_subset_closedBall
      (hN (n + N) (Nat.le_add_left _ _)).le (hgate _ hz))
  rw [hUU]
  simp only [hDD]
  refine tendsto_dualNormSq_gates (D := fun n => D (n + N)) (r := fun n => r (n + N)) (d := 1)
    (fun n => hD _) (fun n => hDH _) hU (fun n => hUD _) (p := p) (fun n => hr0 _)
    ((tendsto_add_atTop_iff_nat N).2 hr) ?_ one_pos ?_ hg'm
    ⟨M, hM, fun z => (hg'le z).trans (hgM z)⟩ (fun z hz => indicator_of_notMem hz _)
    (hgb.subset fun z hz => fun h0 => hz (le_antisymm ((hg'le z).trans h0.le) bot_le))
  · rintro n z ⟨hzf, hzD⟩
    refine hgate _ ⟨hzD, fun hzU => ?_⟩
    rw [hU.frontier_eq] at hzf
    exact hzf.2 hzU
  · intro n s hs
    have hs0 : 0 < s := (mul_pos two_pos (hr0 _)).trans hs.1
    refine ⟨p + (s : ℂ), by simp [abs_of_pos hs0], fun h => ?_⟩
    have h1 : 0 < (p + (s : ℂ)).im := hDH _ h
    simp only [Complex.add_im, Complex.ofReal_im, add_zero] at h1
    exact absurd h1 (not_lt.2 hp)

/-- The dual norms of a continuous density with compact support in `ℍ` converge, as reals. -/
theorem tendsto_toReal_dualNormSq (hD : ∀ n, IsOpen (D n)) (hDH : ∀ n, D n ⊆ QuantumZipper.H)
    (hU : IsOpen U) (hUD : ∀ n, U ⊆ D n) (hp : p.im ≤ 0) (hr0 : ∀ n, 0 < r n)
    (hr : Tendsto r atTop (𝓝 0)) (hgate : ∀ n, D n \ U ⊆ Metric.closedBall p (r n))
    {f : ℂ → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hfH : tsupport f ⊆ QuantumZipper.H) :
    Tendsto (fun n => (dualNormSq (D n) (zeroSpace (D n)) (testMeasPos f)).toReal) atTop
      (𝓝 (dualNormSq U (zeroSpace U) (testMeasPos f)).toReal) := by
  have hpn : p ∈ (tsupport f)ᶜ := fun h => by
    have : 0 < p.im := hfH h
    exact absurd this (not_lt.2 hp)
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isClosed_tsupport f).isOpen_compl.mem_nhds hpn)
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfs
  have hadm := isAdmissibleH_testMeasPos_of hf hfs
    (hfH.trans QuantumZipper.K3.H_subset_Hbar_K3)
  have hfin : dualNormSq U (zeroSpace U) (testMeasPos f) ≠ ⊤ :=
    ((dualNormSq_zeroSpace_mono hU ((hUD 0).trans (hDH 0))).trans_lt
      (isAdmissibleDual_H_of_isAdmissibleH hadm).2.2).ne
  refine (ENNReal.tendsto_toReal hfin).comp ?_
  have hz : ∀ z, f z = 0 → ENNReal.ofReal (f z) = 0 := fun z h => by rw [h, ENNReal.ofReal_zero]
  refine tendsto_dualNormSq_shrink hD hDH hU hUD hp hr0 hr hgate
    (ENNReal.measurable_ofReal.comp hf.measurable) (M := ENNReal.ofReal C) ENNReal.ofReal_lt_top
    (fun z => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC z))) hδ
    (fun z hz' => hz z (image_eq_zero_of_notMem_tsupport (hball hz')))
    (hfs.isBounded.subset fun z hz' => subset_tsupport f fun h => hz' (hz z h))

/-- The positive part of `θ ∘ φ` as a measure adds up over nonnegative `θ`. -/
theorem testMeasPos_add {φ : ℂ → ℝ} (hφ : Continuous φ) {θ₁ θ₂ : ℝ → ℝ} (hθ₁ : Continuous θ₁)
    (h₁ : ∀ x, 0 ≤ θ₁ x) (h₂ : ∀ x, 0 ≤ θ₂ x) :
    testMeasPos (fun z => θ₁ (φ z)) + testMeasPos (fun z => θ₂ (φ z)) =
      testMeasPos fun z => θ₁ (φ z) + θ₂ (φ z) := by
  have hm : Measurable fun z => ENNReal.ofReal (θ₁ (φ z)) :=
    ENNReal.measurable_ofReal.comp (hθ₁.comp hφ).measurable
  have h := withDensity_add_left (μ := volume) hm fun z => ENNReal.ofReal (θ₂ (φ z))
  unfold testMeasPos
  refine h.symm.trans ?_
  congr 1
  funext z
  exact (ENNReal.ofReal_add (h₁ _) (h₂ _)).symm

/-- The dual covariances of the nonnegative densities `θ₁ ∘ φ` and `θ₂ ∘ φ` converge. -/
theorem tendsto_dualCov_shrink (hD : ∀ n, IsOpen (D n)) (hDH : ∀ n, D n ⊆ QuantumZipper.H)
    (hU : IsOpen U) (hUD : ∀ n, U ⊆ D n) (hp : p.im ≤ 0) (hr0 : ∀ n, 0 < r n)
    (hr : Tendsto r atTop (𝓝 0)) (hgate : ∀ n, D n \ U ⊆ Metric.closedBall p (r n)) (φ : HTest)
    {θ₁ θ₂ : ℝ → ℝ} (c₁ : Continuous θ₁) (c₂ : Continuous θ₂) (z₁ : θ₁ 0 = 0) (z₂ : θ₂ 0 = 0)
    (h₁ : ∀ x, 0 ≤ θ₁ x) (h₂ : ∀ x, 0 ≤ θ₂ x) :
    Tendsto (fun n => dualCov (D n) (zeroSpace (D n)) (testMeasPos fun z => θ₁ (φ z))
        (testMeasPos fun z => θ₂ (φ z))) atTop
      (𝓝 (dualCov U (zeroSpace U) (testMeasPos fun z => θ₁ (φ z))
        (testMeasPos fun z => θ₂ (φ z)))) := by
  have hφc : Continuous (φ : ℂ → ℝ) := φ.continuous
  have hS : ∀ θ : ℝ → ℝ, Continuous θ → θ 0 = 0 →
      Tendsto (fun n => (dualNormSq (D n) (zeroSpace (D n)) (testMeasPos fun z => θ (φ z))).toReal)
        atTop (𝓝 (dualNormSq U (zeroSpace U) (testMeasPos fun z => θ (φ z))).toReal) := by
    intro θ hθ h0
    exact tendsto_toReal_dualNormSq hD hDH hU hUD hp hr0 hr hgate (hθ.comp hφc)
      (φ.hasCompactSupport.comp_left h0)
      ((tsupport_comp_subset h0 _).trans φ.tsupport_subset)
  unfold dualCov
  rw [testMeasPos_add hφc c₁ h₁ h₂]
  exact (((hS (fun x => θ₁ x + θ₂ x) (c₁.add c₂) (by simp [z₁, z₂])).sub (hS _ c₁ z₁)).sub
    (hS _ c₂ z₂)).div_const 2

/-- The positive part. -/
def posP (x : ℝ) : ℝ := max x 0

/-- The negative part. -/
def negP (x : ℝ) : ℝ := max (-x) 0

theorem testMeasPos_eq (φ : ℂ → ℝ) : testMeasPos φ = testMeasPos fun z => posP (φ z) := by
  unfold testMeasPos posP
  congr 1; funext z
  simp [ENNReal.ofReal_max]

theorem testMeasNeg_eq (φ : ℂ → ℝ) : testMeasNeg φ = testMeasPos fun z => negP (φ z) := by
  unfold testMeasPos testMeasNeg negP
  congr 1; funext z
  simp [ENNReal.ofReal_max]

/-- **The Green forms of shrinking domains converge.** -/
theorem tendsto_greenCov_shrink (hD : ∀ n, IsOpen (D n)) (hDH : ∀ n, D n ⊆ QuantumZipper.H)
    (hU : IsOpen U) (hUD : ∀ n, U ⊆ D n) (hp : p.im ≤ 0) (hr0 : ∀ n, 0 < r n)
    (hr : Tendsto r atTop (𝓝 0)) (hgate : ∀ n, D n \ U ⊆ Metric.closedBall p (r n)) (φ : HTest) :
    Tendsto (fun n => greenCov (D n) φ φ) atTop (𝓝 (greenCov U φ φ)) := by
  have c₁ : Continuous posP := continuous_id.max continuous_const
  have c₂ : Continuous negP := continuous_neg.max continuous_const
  have z₁ : posP 0 = 0 := by simp [posP]
  have z₂ : negP 0 = 0 := by simp [negP]
  have h₁ : ∀ x : ℝ, 0 ≤ posP x := fun x => le_max_right _ _
  have h₂ : ∀ x : ℝ, 0 ≤ negP x := fun x => le_max_right _ _
  have t₁₁ := tendsto_dualCov_shrink hD hDH hU hUD hp hr0 hr hgate φ c₁ c₁ z₁ z₁ h₁ h₁
  have t₁₂ := tendsto_dualCov_shrink hD hDH hU hUD hp hr0 hr hgate φ c₁ c₂ z₁ z₂ h₁ h₂
  have t₂₁ := tendsto_dualCov_shrink hD hDH hU hUD hp hr0 hr hgate φ c₂ c₁ z₂ z₁ h₂ h₁
  have t₂₂ := tendsto_dualCov_shrink hD hDH hU hUD hp hr0 hr hgate φ c₂ c₂ z₂ z₂ h₂ h₂
  have e : ∀ V : Set ℂ, greenCov V φ φ =
      dualCov V (zeroSpace V) (testMeasPos fun z => posP (φ z)) (testMeasPos fun z => posP (φ z))
      - dualCov V (zeroSpace V) (testMeasPos fun z => posP (φ z)) (testMeasPos fun z => negP (φ z))
      - dualCov V (zeroSpace V) (testMeasPos fun z => negP (φ z)) (testMeasPos fun z => posP (φ z))
      + dualCov V (zeroSpace V) (testMeasPos fun z => negP (φ z))
          (testMeasPos fun z => negP (φ z)) := fun V => by
    rw [greenCov, zeroGFFTestCov, testMeasPos_eq φ, testMeasNeg_eq φ]
  simp only [e]
  exact ((t₁₁.sub t₁₂).sub t₂₁).add t₂₂

end IGBlueprint.Lib.N4_1Kernel
