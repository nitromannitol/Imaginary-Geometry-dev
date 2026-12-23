import IGBlueprint.Lib.N78_1GreenSum
import SupercriticalConformalCovariance.Markov.SignedEnergy
import SupercriticalConformalCovariance.Markov.DensityBound
import QuantumZipper.Proofs.GFF.K3.KernelForm4

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology QuantumZipper
open scoped NNReal ENNReal

/-! Gluing of the Gaussian identities of the chambers of node 78.1 (`glue_cells`): if in each of countably many
disjoint cells the average over an independent moving piece of the Gaussian characteristic function of the cut cell is
that of the cell, then the same holds for the union. -/

namespace IGBlueprint.E3Cells

open IGBlueprint IGBlueprint.E3Green

/-- Countably many independent unit-bounded factors: the integral of the product is the product of the integrals. -/
theorem chambers_product {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ι → Type} [∀ i, MeasurableSpace (E i)] (X : ∀ i, Ω → E i) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (c : ∀ i, E i → ℂ) (hc : ∀ i, Measurable (c i)) (hb : ∀ i x, ‖c i x‖ ≤ 1)
    (hmul : ∀ᵐ ω ∂μ, Multipliable fun i => c i (X i ω)) :
    HasProd (fun i => ∫ ω, c i (X i ω) ∂μ) (∫ ω, ∏' i, c i (X i ω) ∂μ) := by
  classical
  have hfin : ∀ s : Finset ι, ∫ ω, ∏ i ∈ s, c i (X i ω) ∂μ = ∏ i ∈ s, ∫ ω, c i (X i ω) ∂μ := by
    intro s
    have hsub : iIndepFun (fun i : s => fun ω => c i (X i ω)) μ :=
      (hind.precomp Subtype.val_injective).comp (fun i : s => c i) (fun i => hc i)
    have := hsub.integral_fun_prod_eq_prod_integral
      (fun i => ((hc i).comp (hX i)).aestronglyMeasurable)
    simpa only [← Finset.prod_coe_sort s] using this
  change Tendsto (fun s : Finset ι => ∏ i ∈ s, ∫ ω, c i (X i ω) ∂μ) atTop (𝓝 _)
  simp only [← hfin]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun s => (Finset.measurable_prod s fun i _ => (hc i).comp (hX i)).aestronglyMeasurable
  · refine Eventually.of_forall fun s => Eventually.of_forall fun ω => ?_
    rw [norm_prod]
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      exact mul_le_one₀ (hb _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _) ih
  · filter_upwards [hmul] with ω hω
    exact hω.hasProd

/-! ### Finiteness and sign of the covariance -/


theorem N_lt_top_H {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ H) (ψ : ℂ → ℝ) (hψc : Continuous ψ)
    (hψs : HasCompactSupport ψ) : N V (testMeasPos ψ) < ⊤ := by
  rw [← dualNormSq_eq]
  refine (K3.dualNormSq_zeroSpace_mono hV hVH).trans_lt ?_
  have hid : K3.IsConformalOnto id H H :=
    ⟨isOpen_H, differentiableOn_id, injOn_id _, image_id _, fun z _ => by simp⟩
  obtain ⟨C, hC⟩ := hψs.exists_bound_of_continuous hψc
  obtain ⟨R', hR'⟩ := hψs.isCompact.isBounded.subset_closedBall 0
  have hu : K3.BddDens (fun z => ENNReal.ofReal (ψ z)) (ENNReal.ofReal C) R' :=
    ⟨hψc.measurable.ennreal_ofReal, ENNReal.ofReal_lt_top,
      fun z => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC z)), fun z hz => by
        have : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hR' h)
        simp [this]⟩
  exact K3.dualNormSq_withDensity_lt_top hid subset_rfl hu

theorem N_lt_top {V : Set ℂ} (hV : IsOpen V) (hb : Bornology.IsBounded V) (φ : ℂ → ℝ) (hφ : Continuous φ)
    (hs : HasCompactSupport φ) : N V (testMeasPos φ) < ⊤ := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  set c : ℂ := Complex.I * ((|R| + 1 : ℝ) : ℂ) with hc
  set ψ : ℂ → ℝ := fun z => φ (z - c) with hψ
  set V' : Set ℂ := (fun z => z - c) ⁻¹' V with hV'
  have hψc : Continuous ψ := hφ.comp (continuous_id.sub continuous_const)
  have hψs : HasCompactSupport ψ := hs.comp_homeomorph (Homeomorph.subRight c)
  have hV'o : IsOpen V' := hV.preimage (continuous_id.sub continuous_const)
  have hV'H : V' ⊆ H := by
    intro z hz
    have h1 : ‖z - c‖ ≤ R := mem_closedBall_zero_iff.1 (hR hz)
    have h2 : |(z - c).im| ≤ R := (Complex.abs_im_le_norm _).trans h1
    have h3 : (z - c).im = z.im - (|R| + 1) := by simp [hc]
    rw [h3] at h2
    have h4 := (abs_le.1 h2).1
    have h5 := le_abs_self R
    change 0 < z.im
    linarith
  have hint : ∀ (g ρ : ℂ → ℝ), Continuous ρ →
      ∫ x, g x ∂testMeasPos ρ = ∫ x, (ENNReal.ofReal (ρ x)).toReal * g x := by
    intro g ρ hρ
    rw [testMeasPos, integral_withDensity_eq_integral_toReal_smul
      hρ.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rfl
  have h1 : N V (testMeasPos φ) ≤ N V' (testMeasPos ψ) := by
    refine iSup₂_le fun f hf => ?_
    have hg : (fun z => f (z - c)) ∈ zeroSpace V' := by
      refine ⟨hf.1.comp (contDiff_id.sub contDiff_const), hf.2.1.comp_homeomorph (Homeomorph.subRight c), ?_⟩
      exact (tsupport_comp_subset_preimage f (continuous_id.sub continuous_const)).trans
        (preimage_mono hf.2.2)
    refine le_iSup₂_of_le _ hg (le_of_eq ?_)
    have e1 : ∫ x, f (x - c) ∂testMeasPos ψ = ∫ x, f x ∂testMeasPos φ := by
      rw [hint _ _ hψc, hint _ _ hφ]
      exact integral_sub_right_eq_self (fun x => (ENNReal.ofReal (φ x)).toReal * f x) c
    have e2 : energyAll (fun z => f (z - c)) = energyAll f := by
      unfold energyAll
      simp only [fderiv_comp_sub]
      rw [integral_sub_right_eq_self (fun x => ‖fderiv ℝ f x‖ ^ 2) c]
    unfold val
    rw [e1, e2]
  exact h1.trans_lt (N_lt_top_H hV'o hV'H ψ hψc hψs)

theorem N_mono {U V : Set ℂ} (h : U ⊆ V) (μ : Measure ℂ) : N U μ ≤ N V μ :=
  iSup₂_le fun f hf => le_iSup₂_of_le f ⟨hf.1, hf.2.1, hf.2.2.trans h⟩ le_rfl

/-- Finiteness on any admissible domain, bounded or not. -/
theorem N_lt_top_adm {V : Set ℂ} (hV : IsOpen V) (ha : LQGMetric.ZBAdmissible ⟨V, hV⟩) (ρ : ℂ → ℝ)
    (hρ : Continuous ρ) (hs : HasCompactSupport ρ) : N V (testMeasPos ρ) < ⊤ := by
  rcases V.eq_empty_or_nonempty with he | hne
  · have : N V (testMeasPos ρ) ≤ 0 := iSup₂_le fun f hf => by
      have hf0 : f = 0 := funext fun x =>
        image_eq_zero_of_notMem_tsupport fun hx => by simpa [he] using hf.2.2 hx
      simp [val, hf0]
    exact this.trans_lt ENNReal.zero_lt_top
  obtain ⟨Ω, _, P, h, hP, hh⟩ := LQGMetric.GFFExist.exists_wholePlaneGFF
  letI := hP
  obtain ⟨β, hβV, hβ1⟩ := LQGMetric.HarmLoc.exists_unit_test hV hne
  let βV : LQGMetric.TestOn ⟨V, hV⟩ := ⟨β, β.contDiff, β.hasCompactSupport, hβV⟩
  have hβ1' : ∫ x, βV x = 1 := hβ1
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hρ
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  have hρ' : LQGMetric.GFFExist.BddSupp (V.indicator ρ) C R :=
    ⟨hρ.measurable.indicator hV.measurableSet, fun x => by
      by_cases hx : x ∈ V
      · rw [indicator_of_mem hx]; exact hC x
      · rw [indicator_of_notMem hx, abs_zero]; exact (norm_nonneg _).trans (hC x), fun x hx => by
      by_cases hxV : x ∈ V
      · rw [indicator_of_mem hxV]
        exact image_eq_zero_of_notMem_tsupport fun h => by
          have := hR h; rw [mem_closedBall_zero_iff] at this; linarith
      · exact indicator_of_notMem hxV _⟩
  have hfin := (SupercriticalConformalCovariance.Markov.admissible_bddSupp hh ha
    (QuantumZipper.K3.exists_pos_energy_zeroSpace_m7d hV hne) βV hβ1' hρ'
    (fun x hx => indicator_of_notMem hx _)).1.2.2
  rw [dualNormSq_eq] at hfin
  have hint : ∀ (g σ : ℂ → ℝ), Measurable σ →
      ∫ x, g x ∂testMeasPos σ = ∫ x, (ENNReal.ofReal (σ x)).toReal * g x := by
    intro g σ hσ
    rw [testMeasPos, integral_withDensity_eq_integral_toReal_smul
      hσ.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rfl
  refine lt_of_le_of_lt (iSup₂_le fun f hf => le_iSup₂_of_le f hf (le_of_eq ?_)) hfin
  unfold val
  congr 3
  rw [hint f ρ hρ.measurable, hint f _ (hρ.measurable.indicator hV.measurableSet)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ V
  · simp only [indicator_of_mem hx]
  · have : f x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hf.2.2 h)
    simp [this]

theorem finite_pos (φ : ℂ → ℝ) (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    IsFiniteMeasure (testMeasPos φ) := by
  have h : Integrable φ := hφ.integrable_of_hasCompactSupport hs
  exact ⟨by
    rw [testMeasPos, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono fun z => Real.ofReal_le_enorm (φ z)).trans_lt h.2⟩

theorem testMeasNeg_eq (φ : ℂ → ℝ) : testMeasNeg φ = testMeasPos (-φ) := rfl

theorem finite_neg (φ : ℂ → ℝ) (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    IsFiniteMeasure (testMeasNeg φ) :=
  testMeasNeg_eq φ ▸ finite_pos _ hφ.neg hs.neg

theorem val_add_le (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {U : Set ℂ} {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace U) : val (μ + ν) f ≤ 2 * val μ f + 2 * val ν f := by
  unfold val
  rw [integral_add_measure (integ hf μ) (integ hf ν)]
  have e := energy_nonneg f
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  refine div_le_div_of_nonneg_right ?_ e
  nlinarith [sq_nonneg ((∫ x, f x ∂μ) - ∫ x, f x ∂ν)]

theorem N_two (U : Set ℂ) (μ : Measure ℂ) [IsFiniteMeasure μ] : N U (μ + μ) = 4 * N U μ := by
  unfold N
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun f => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun hf => ?_
  unfold val
  rw [integral_add_measure (integ hf μ) (integ hf μ),
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- The variance is not negative. -/
theorem cov_self_nonneg (U : Set ℂ) (φ : ℂ → ℝ) [IsFiniteMeasure (testMeasPos φ)]
    [IsFiniteMeasure (testMeasNeg φ)] (hp : N U (testMeasPos φ) < ⊤) (hn : N U (testMeasNeg φ) < ⊤) :
    0 ≤ zeroGFFTestCov U φ φ := by
  set p := testMeasPos φ
  set n := testMeasNeg φ
  have hsum : N U (p + n) ≤ 2 * N U p + 2 * N U n := iSup₂_le fun f hf =>
    (val_add_le p n hf).trans (add_le_add (mul_le_mul' le_rfl (le_iSup₂_of_le f hf le_rfl))
      (mul_le_mul' le_rfl (le_iSup₂_of_le f hf le_rfl)))
  have hfin : 2 * N U p + 2 * N U n < ⊤ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) hp, ENNReal.mul_lt_top (by norm_num) hn⟩
  have hR : (N U (p + n)).toReal ≤ 2 * (N U p).toReal + 2 * (N U n).toReal := by
    have := ENNReal.toReal_mono hfin.ne hsum
    rwa [ENNReal.toReal_add (ENNReal.mul_lt_top (by norm_num) hp).ne
      (ENNReal.mul_lt_top (by norm_num) hn).ne, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofNat] at this
  have hcomm : n + p = p + n := add_comm _ _
  unfold zeroGFFTestCov dualCov
  simp only [dualNormSq_eq]
  rw [show testMeasPos φ = p from rfl, show testMeasNeg φ = n from rfl, hcomm, N_two, N_two,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  linarith

/-! ### The gluing -/

theorem norm_charGaussian_le {a v : ℝ} (hv : 0 ≤ v) : ‖charGaussian a v‖ ≤ 1 := by
  rw [charGaussian, Complex.norm_exp]
  refine Real.exp_le_one_iff.2 ?_
  have e : (Complex.I * (a : ℂ) - (v : ℂ) / 2).re = -(v / 2) := by simp
  rw [e]; linarith

theorem hasProd_charGaussian {ι : Type} {a v : ι → ℝ} {A V : ℝ} (ha : HasSum a A) (hv : HasSum v V) :
    HasProd (fun i => charGaussian (a i) (v i)) (charGaussian A V) :=
  (((Complex.hasSum_ofReal.2 ha).mul_left Complex.I).sub ((Complex.hasSum_ofReal.2 hv).div_const 2)).cexp

/-- Gluing of countably many cells with independent moving pieces. -/
theorem glue_cells {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (V : Set ℂ)
    (hfinV : ∀ ρ : ℂ → ℝ, Continuous ρ → HasCompactSupport ρ → N V (testMeasPos ρ) < ⊤) (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise (Function.onFun Disjoint U)) (hUV : ⋃ i, U i = V)
    {E : ι → Type} [∀ i, MeasurableSpace (E i)] (X : ∀ i, Ω → E i) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X ν) (K : ∀ i, E i → Set ℂ) (hK : ∀ i x, IsClosed (K i x))
    (W : Ω → Set ℂ) (hW : ∀ᵐ ω ∂ν, W ω = ⋃ i, U i \ K i (X i ω))
    (m : ℂ → ℝ) (m' : Ω → ℂ → ℝ) (M : ∀ i, E i → ℂ → ℝ)
    (hM : ∀ᵐ ω ∂ν, ∀ i, EqOn (m' ω) (M i (X i ω)) (U i))
    (φ : ℂ → ℝ) (hφ : Continuous φ) (hs : HasCompactSupport φ)
    (hm : IntegrableOn (fun z => m z * φ z) V) (hm' : ∀ᵐ ω ∂ν, IntegrableOn (fun z => m' ω z * φ z) V)
    (hmeas : ∀ i, Measurable fun x => charGaussian (∫ z in U i, M i x z * φ z) (zeroGFFTestCov (U i \ K i x) φ φ))
    (hcell : ∀ i, ∫ ω, charGaussian (∫ z in U i, M i (X i ω) z * φ z) (zeroGFFTestCov (U i \ K i (X i ω)) φ φ) ∂ν =
      charGaussian (∫ z in U i, m z * φ z) (zeroGFFTestCov (U i) φ φ)) :
    ∫ ω, charGaussian (∫ z in V, m' ω z * φ z) (zeroGFFTestCov (W ω) φ φ) ∂ν =
      charGaussian (∫ z in V, m z * φ z) (zeroGFFTestCov V φ φ) := by
  have := finite_pos φ hφ hs
  have := finite_neg φ hφ hs
  have hfin : ∀ G : Set ℂ, IsOpen G → G ⊆ V → N G (testMeasPos φ) < ⊤ ∧ N G (testMeasNeg φ) < ⊤ :=
    fun G _ h => ⟨(N_mono h _).trans_lt (hfinV φ hφ hs),
      testMeasNeg_eq φ ▸ (N_mono h _).trans_lt (hfinV _ hφ.neg hs.neg)⟩
  have hUsub : ∀ i, U i ⊆ V := fun i => hUV ▸ subset_iUnion U i
  have hcut : ∀ i x, IsOpen (U i \ K i x) := fun i x => (hU i).sdiff (hK i x)
  have hcsub : ∀ i x, U i \ K i x ⊆ V := fun i x => sdiff_subset.trans (hUsub i)
  -- the sum over the cells, for one set of pieces
  have hsum : ∀ (g : ℂ → ℝ), IntegrableOn (fun z => g z * φ z) V →
      HasSum (fun i => ∫ z in U i, g z * φ z) (∫ z in V, g z * φ z) := fun g hg => by
    rw [← hUV] at hg ⊢
    exact hasSum_integral_iUnion (fun i => (hU i).measurableSet) hd hg
  have hcov : ∀ (G : ι → Set ℂ), (∀ i, IsOpen (G i)) → (∀ i, G i ⊆ U i) →
      HasSum (fun i => zeroGFFTestCov (G i) φ φ) (zeroGFFTestCov (⋃ i, G i) φ φ) := fun G hG hGU => by
    have hsub : ⋃ i, G i ⊆ V := hUV ▸ iUnion_mono hGU
    have h := hfin _ (isOpen_iUnion hG) hsub
    exact green_hasSum G hG (fun i j hij => (hd hij).mono (hGU i) (hGU j)) φ φ h.1 h.2 h.1 h.2
  set c : ∀ i, E i → ℂ := fun i x =>
    charGaussian (∫ z in U i, M i x z * φ z) (zeroGFFTestCov (U i \ K i x) φ φ) with hc
  have hb : ∀ i x, ‖c i x‖ ≤ 1 := fun i x => by
    have h := hfin _ (hcut i x) (hcsub i x)
    exact norm_charGaussian_le (cov_self_nonneg _ φ h.1 h.2)
  have hprod : ∀ᵐ ω ∂ν, HasProd (fun i => c i (X i ω))
      (charGaussian (∫ z in V, m' ω z * φ z) (zeroGFFTestCov (W ω) φ φ)) := by
    filter_upwards [hW, hM, hm'] with ω hWω hMω hmω
    refine hasProd_charGaussian ?_ ?_
    · refine (hsum (m' ω) hmω).congr_fun fun i => ?_
      exact setIntegral_congr_fun (hU i).measurableSet fun z hz => by
        show M i (X i ω) z * φ z = m' ω z * φ z
        rw [hMω i hz]
    · rw [hWω]
      exact hcov _ (fun i => hcut i _) (fun i => sdiff_subset)
  have h1 := chambers_product X hX hind c hmeas hb (hprod.mono fun ω h => h.multipliable)
  have h2 : HasProd (fun i => ∫ ω, c i (X i ω) ∂ν) (charGaussian (∫ z in V, m z * φ z) (zeroGFFTestCov V φ φ)) := by
    have e : (fun i => ∫ ω, c i (X i ω) ∂ν) =
        fun i => charGaussian (∫ z in U i, m z * φ z) (zeroGFFTestCov (U i) φ φ) := funext hcell
    rw [e]
    refine hasProd_charGaussian (hsum m hm) ?_
    rw [← hUV]
    exact hcov U hU fun i => subset_rfl
  rw [← h1.unique h2]
  exact integral_congr_ae (hprod.mono fun ω h => h.tprod_eq.symm)


end IGBlueprint.E3Cells
