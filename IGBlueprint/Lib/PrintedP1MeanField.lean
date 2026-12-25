import IGBlueprint.Lib.PrintedP1Quadrant
import IGBlueprint.Lib.N30_2EnergyTesting
import IGBlueprint.Lib.N30_2ZeroBoundaryIso
import IGBlueprint.Lib.N30_2BoundaryHilbertSchmidt
import LQGMetric.Field.Measurable
import LQGMetric.Field.StandardBorelRange
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! The conditional mean of a zero-boundary Gaussian free field given an arbitrary
sub-sigma-algebra is a distribution: there is a measurable distribution-valued map whose
pairing with each test function is the conditional expectation of the pairing of the field. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped RealInnerProductSpace ENNReal ContDiff Distributions
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.PrintedIV.MeanField

open IGBlueprint.PrintedIV.Quadrant
open IGBlueprint.Lib.N30_2PlanarSquare IGBlueprint.Lib.N30_2LocalEnergySpace
open IGBlueprint.Lib.N30_2EnergyTesting IGBlueprint.Lib.N30_2MultiplierRiesz
open IGBlueprint.Lib.N30_2ZeroBoundaryIso IGBlueprint.Lib.N30_2BasisLocalization
open IGBlueprint.Lib.N30_2BoundaryHilbertSchmidt

/-- the class of `f` in `L²`, or zero -/
def lift (ν : Measure ℂ) (f : ℂ → ℝ) : Lp ℝ 2 ν :=
  open Classical in if h : MemLp f 2 ν then h.toLp f else 0

theorem lift_of_memLp {ν : Measure ℂ} {f : ℂ → ℝ} (h : MemLp f 2 ν) : lift ν f = h.toLp f :=
  dif_pos h

theorem memLp_mixed (ν : Measure ℂ) [IsFiniteMeasure ν] {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : MemLp (mixed f) 2 ν :=
  (continuous_mixed hf).memLp_of_hasCompactSupport (hasCompactSupport_mixed hc)

theorem square_condMean {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Opens ℂ} {h : Ω → DistOn U} (hh : IsZeroBoundaryGFF U h μ)
    (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) (G : MeasurableSpace Ω)
    {a c l : ℝ} (hl : 0 < l) (χ : TestOn U) (hχK : tsupport (χ : ℂ → ℝ) ⊆ meshSquare a c l)
    (hχone : ∫ z, χ z = 1) [IsFiniteMeasure (volume.restrict (meshSquare a c l))] :
    ∃ Z : Ω → Lp ℝ 2 (volume.restrict (meshSquare a c l)), StronglyMeasurable[G] Z ∧
      ∀ φ : TestOn U, tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l →
        (fun om => ⟪lift (volume.restrict (meshSquare a c l)) (mixed φ), Z om⟫)
          =ᵐ[μ] μ[fun om => h om φ | G] := by
  letI : MeasurableSpace Ω := mΩ
  set ν := volume.restrict (meshSquare a c l) with hν
  let P : gradClosure U (zeroSpace U) →L[ℝ] Lp ℝ 2 ν := localSquareL2 U a c l
  obtain ⟨C, hC, hHS⟩ := tail_hilbertSchmidt ν P
  obtain ⟨Y, hY⟩ := exists_localized_isometry (zbIso hh hU) ((tail ν).comp P) hC hHS
  have hYi : Integrable (fun om => Y om) μ := (Lp.memLp Y).integrable one_le_two
  refine ⟨μ[fun om => Y om | G], stronglyMeasurable_condExp, fun φ hφ => ?_⟩
  have hm := memLp_mixed ν φ.contDiff φ.hasCompactSupport
  have hfm : MemLp (φ : ℂ → ℝ) 2 ν :=
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  rw [lift_of_memLp hm]
  have hadj : ((tail ν).comp P).adjoint (hm.toLp _) = testVector φ := by
    refine ext_inner_right ℝ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply,
      inner_testVector_square hUne hU hl χ hχK hχone φ hφ v]
    exact inner_mixed_tail φ.contDiff φ.hasCompactSupport hφ hm hfm (P v)
  have hpair : (fun om => ⟪hm.toLp _, Y om⟫) =ᵐ[μ] fun om => h om φ := by
    have h1 := ContinuousLinearMap.coeFn_compLp (innerSL ℝ (hm.toLp _)) Y
    rw [hY, hadj] at h1
    have h2 : zbIso hh hU (testVector φ) = (memLp_eval hh φ).toLp _ := zbIso_riesz hh hU φ
    rw [h2] at h1
    filter_upwards [h1, (memLp_eval hh φ).coeFn_toLp] with om ha hb
    rw [innerSL_apply_apply] at ha
    rw [← ha, hb]
  refine EventuallyEq.trans ?_ (condExp_congr_ae hpair)
  exact ContinuousLinearMap.comp_condExp_comm hYi (innerSL ℝ (hm.toLp _))

/-- the product of two test functions -/
def mulT {U : Opens ℂ} (ρ φ : TestOn U) : TestOn U :=
  ⟨fun z => ρ z * φ z, ρ.contDiff.mul φ.contDiff, ρ.hasCompactSupport.mul_right,
    (tsupport_mul_subset_left (g := (φ : ℂ → ℝ))).trans ρ.tsupport_subset⟩

theorem coe_mulT {U : Opens ℂ} (ρ φ : TestOn U) :
    (mulT ρ φ : ℂ → ℝ) = fun z => ρ z * φ z := rfl

/-- a bound of the mixed derivative of a product by the derivatives of the second factor -/
theorem abs_mixed_mul_le {ρ e : ℂ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (he : ContDiff ℝ ∞ e)
    {B E : ℕ → ℝ} (hB : ∀ i z, i ≤ 2 → ‖iteratedFDeriv ℝ i ρ z‖ ≤ B i)
    (hE : ∀ i z, i ≤ 2 → ‖iteratedFDeriv ℝ i e z‖ ≤ E i) (z : ℂ) :
    |mixed (fun w => ρ w * e w) z|
      ≤ ∑ i ∈ Finset.range 3, (Nat.choose 2 i : ℝ) * B i * E (2 - i) := by
  have h1 : |mixed (fun w => ρ w * e w) z|
      ≤ ‖iteratedFDeriv ℝ 2 (fun w => ρ w * e w) z‖ := by
    rw [← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
    simp [Fin.prod_univ_two]
  refine h1.trans ((norm_iteratedFDeriv_mul_le (N := ∞) hρ he z (n := 2)
    (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).trans (Finset.sum_le_sum fun i hi => ?_))
  have hi2 : i ≤ 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  refine mul_le_mul (mul_le_mul_of_nonneg_left (hB i z hi2) (Nat.cast_nonneg _))
    (hE _ z (Nat.sub_le _ _)) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hB i z hi2)))

theorem continuous_lift_mixed_mul (ν : Measure ℂ) [IsFiniteMeasure ν] {U : Opens ℂ}
    (ρ : TestOn U) (K : Compacts ℂ) (hK : (K : Set ℂ) ⊆ (U : Set ℂ)) :
    Continuous fun e : 𝓓^{⊤}_{K}(ℂ, ℝ) =>
      lift ν (mixed (mulT ρ (TestFunction.ofSupportedIn hK e))) := by
  have hB : ∀ i : ℕ, ∃ B : ℝ, ∀ z, ‖iteratedFDeriv ℝ i (ρ : ℂ → ℝ) z‖ ≤ B := fun i =>
    (ρ.hasCompactSupport.iteratedFDeriv i).exists_bound_of_continuous
      (ρ.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose B hB using hB
  refine continuous_iff_seqContinuous.2 fun s x hs => ?_
  let β : 𝓓^{⊤}_{K}(ℂ, ℝ) → ℝ := fun e => ∑ i ∈ Finset.range 3, (Nat.choose 2 i : ℝ) * B i *
    ‖ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ (2 - i) e‖
  have hβ : Tendsto (fun j => β (s j - x)) atTop (𝓝 0) := by
    have h0 : ∀ i : ℕ, Tendsto (fun j =>
        ‖ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i (s j - x)‖) atTop (𝓝 0) := by
      intro i
      have hs0 : Tendsto (fun j => s j - x) atTop (𝓝 0) := tendsto_sub_nhds_zero_iff.2 hs
      have h := tendsto_iff_dist_tendsto_zero.1
        (((ContDiffMapSupportedIn.structureMapCLM (E := ℂ) (F := ℝ) (K := K) ℝ ⊤ i
          ).continuous.tendsto 0).comp hs0)
      refine h.congr fun j => ?_
      rw [Function.comp_apply, map_zero]
      exact (BoundedContinuousFunction.norm_def _).symm
    have h := tendsto_finsetSum (Finset.range 3) fun i _ =>
      (h0 (2 - i)).const_mul ((Nat.choose 2 i : ℝ) * B i)
    simp only [mul_zero, Finset.sum_const_zero] at h
    exact h
  have hmem : ∀ e : 𝓓^{⊤}_{K}(ℂ, ℝ),
      MemLp (mixed (mulT ρ (TestFunction.ofSupportedIn hK e))) 2 ν := fun e =>
    memLp_mixed ν (mulT ρ _).contDiff (mulT ρ _).hasCompactSupport
  have hbound : ∀ j, ‖lift ν (mixed (mulT ρ (TestFunction.ofSupportedIn hK (s j))))
      - lift ν (mixed (mulT ρ (TestFunction.ofSupportedIn hK x)))‖
      ≤ (measureUnivNNReal ν : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * β (s j - x) := by
    intro j
    rw [lift_of_memLp (hmem _), lift_of_memLp (hmem _), ← MemLp.toLp_sub]
    refine Lp.norm_le_of_ae_bound (Finset.sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hB i 0))) (by positivity)) ?_
    filter_upwards [((hmem (s j)).sub (hmem x)).coeFn_toLp] with z hz
    rw [hz, Pi.sub_apply, Real.norm_eq_abs]
    have hsub : mixed (mulT ρ (TestFunction.ofSupportedIn hK (s j))) z
        - mixed (mulT ρ (TestFunction.ofSupportedIn hK x)) z
        = mixed (fun w => ρ w * (s j - x : 𝓓^{⊤}_{K}(ℂ, ℝ)) w) z := by
      have e : (mulT ρ (TestFunction.ofSupportedIn hK (s j)) : ℂ → ℝ)
          = (fun w => ρ w * (s j - x : 𝓓^{⊤}_{K}(ℂ, ℝ)) w)
            + (mulT ρ (TestFunction.ofSupportedIn hK x) : ℂ → ℝ) := by
        funext w
        change ρ w * s j w = ρ w * (s j w - x w) + ρ w * x w
        ring
      rw [e, mixed_add (f := fun w => ρ w * (s j - x : 𝓓^{⊤}_{K}(ℂ, ℝ)) w)
        (ρ.contDiff.mul (s j - x).contDiff) (mulT ρ _).contDiff, Pi.add_apply,
        add_sub_cancel_right]
    rw [hsub]
    refine abs_mixed_mul_le ρ.contDiff (s j - x).contDiff
      (E := fun i => ‖ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i (s j - x)‖)
      (fun i w _ => hB i w) (fun i w _ => ?_) z
    have h := (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i (s j - x)).norm_coe_le_norm w
    rwa [ContDiffMapSupportedIn.structureMapCLM_top_apply] at h
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hbound ?_)
  simpa using hβ.const_mul ((measureUnivNNReal ν : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹)

theorem exists_condMeanField {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Opens ℂ} {h : Ω → DistOn U} (hh : IsZeroBoundaryGFF U h μ)
    (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U) (G : MeasurableSpace Ω) :
    ∃ M : Ω → DistOn U, Measurable[G] M ∧
      ∀ φ : TestOn U, (fun om => M om φ) =ᵐ[μ] μ[fun om => h om φ | G] := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨χ, hχ⟩ := exists_unit_anchor hUne
  have hθ : ∀ n, ∃ θ : TestOn U, (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧ EqOn θ 1 (exhaustK U n) := fun n =>
    InteractingSLE.Sobolev.exists_cutoff_testOn (D := U) (exhaustK U n).isCompact
      (exhaustK_subset U n)
  choose θ _ hθ1 using hθ
  let ρ : ℕ → TestOn U := fun n => Nat.casesOn n (θ 0) fun k => θ (k + 1) - θ k
  have hρsum : ∀ N z, ∑ m ∈ Finset.range (N + 1), ρ m z = θ N z := by
    intro N z
    induction N with
    | zero => simp [ρ]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      change θ N z + (θ (N + 1) z - θ N z) = θ (N + 1) z
      ring
  have hR : ∀ m, ∃ R : ℝ, 0 ≤ R ∧
      tsupport (ρ m : ℂ → ℝ) ∪ tsupport (χ : ℂ → ℝ) ⊆ Metric.closedBall 0 R := by
    intro m
    obtain ⟨R, hR⟩ := ((ρ m).hasCompactSupport.isCompact.union
      χ.hasCompactSupport.isCompact).isBounded.subset_closedBall 0
    exact ⟨max R 0, le_max_right _ _, hR.trans (Metric.closedBall_subset_closedBall
      (le_max_left _ _))⟩
  choose R hR0 hR using hR
  let Q : ℕ → Set ℂ := fun m => meshSquare (-(R m + 1)) (-(R m + 1)) (2 * R m + 2)
  have hQ : ∀ m, Metric.closedBall (0 : ℂ) (R m) ⊆ Q m := by
    intro m z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
    exact ⟨⟨show -(R m + 1) < z.re by linarith [h1.1],
        show z.re ≤ -(R m + 1) + (2 * R m + 2) by linarith [h1.2]⟩,
      ⟨show -(R m + 1) < z.im by linarith [h2.1],
        show z.im ≤ -(R m + 1) + (2 * R m + 2) by linarith [h2.2]⟩⟩
  have hfin : ∀ m, IsFiniteMeasure (volume.restrict (Q m)) := by
    intro m
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    have hb : Q m ⊆ Complex.measurableEquivRealProd ⁻¹'
        (Icc (-(R m + 1)) (R m + 1) ×ˢ Icc (-(R m + 1)) (R m + 1)) := by
      intro z hz
      have e : -(R m + 1) + (2 * R m + 2) = R m + 1 := by ring
      rcases hz with ⟨h1, h2⟩
      rw [e] at h1 h2
      exact ⟨Ioc_subset_Icc_self h1, Ioc_subset_Icc_self h2⟩
    refine (measure_mono hb).trans_lt ?_
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
    exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hZ : ∀ m, ∃ Z : Ω → Lp ℝ 2 (volume.restrict (Q m)), StronglyMeasurable[G] Z ∧
      ∀ φ : TestOn U, tsupport (φ : ℂ → ℝ) ⊆ Q m →
        (fun om => ⟪lift (volume.restrict (Q m)) (mixed φ), Z om⟫)
          =ᵐ[μ] μ[fun om => h om φ | G] := fun m => by
    have := hfin m
    exact square_condMean hh hUne hU G (by linarith [hR0 m]) χ
      ((subset_union_right.trans (hR m)).trans (hQ m)) hχ
  choose Z hZm hZ using hZ
  let T : ℕ → Ω → TestOn U → ℝ := fun m om φ =>
    ⟪lift (volume.restrict (Q m)) (mixed (mulT (ρ m) φ)), Z m om⟫
  have hρQ : ∀ m (φ : TestOn U), tsupport (mulT (ρ m) φ : ℂ → ℝ) ⊆ Q m := fun m φ =>
    ((tsupport_mul_subset_left (g := (φ : ℂ → ℝ))).trans
      (subset_union_left.trans (hR m))).trans (hQ m)
  have hvanish : ∀ (N : ℕ) (φ : TestOn U), tsupport (φ : ℂ → ℝ) ⊆ exhaustK U N →
      ∀ m om, N < m → T m om φ = 0 := by
    intro N φ hφ m om hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h0 : (mulT (ρ (k + 1)) φ : ℂ → ℝ) = 0 := by
      funext z
      change (θ (k + 1) z - θ k z) * φ z = 0
      by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
      · rw [hθ1 (k + 1) (exhaustK_mono U (by omega : N ≤ k + 1) (hφ hz)),
          hθ1 k (exhaustK_mono U (by omega : N ≤ k) (hφ hz)), sub_self, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    have hm0 : mixed (mulT (ρ (k + 1)) φ) = 0 := by
      funext z
      simp [mixed, h0, iteratedFDeriv_zero_fun]
    have hl0 : lift (volume.restrict (Q (k + 1))) 0 = 0 := by
      have := hfin (k + 1)
      rw [lift_of_memLp MemLp.zero]
      exact MemLp.toLp_zero _
    change ⟪lift _ (mixed (mulT (ρ (k + 1)) φ)), Z (k + 1) om⟫ = 0
    rw [hm0, hl0, inner_zero_left]
  let F : Ω → TestOn U → ℝ := fun om φ => ∑ᶠ m, T m om φ
  have hF : ∀ (N : ℕ) (φ : TestOn U), tsupport (φ : ℂ → ℝ) ⊆ exhaustK U N → ∀ om,
      F om φ = ∑ m ∈ Finset.range (N + 1), T m om φ := by
    intro N φ hφ om
    refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
    rw [Finset.coe_range, mem_Iio]
    by_contra hlt
    exact hm (hvanish N φ hφ m om (by omega))
  have hex : ∀ φ : TestOn U, ∃ N, tsupport (φ : ℂ → ℝ) ⊆ exhaustK U N := fun φ =>
    exists_exhaustK_superset U φ.hasCompactSupport.isCompact φ.tsupport_subset
  have hlin : ∀ m (φ ψ : TestOn U) (r : ℝ) om,
      T m om (φ + ψ) = T m om φ + T m om ψ ∧ T m om (r • φ) = r * T m om φ := by
    intro m φ ψ r om
    have := hfin m
    have hmem : ∀ e : TestOn U, MemLp (mixed (mulT (ρ m) e)) 2 (volume.restrict (Q m)) :=
      fun e => memLp_mixed _ (mulT (ρ m) e).contDiff (mulT (ρ m) e).hasCompactSupport
    constructor
    · have e : mixed (mulT (ρ m) (φ + ψ)) = mixed (mulT (ρ m) φ) + mixed (mulT (ρ m) ψ) := by
        rw [← mixed_add (mulT (ρ m) φ).contDiff (mulT (ρ m) ψ).contDiff]
        congr 1
        funext z
        change ρ m z * (φ z + ψ z) = ρ m z * φ z + ρ m z * ψ z
        ring
      simp only [T]
      rw [lift_of_memLp (hmem _), lift_of_memLp (hmem _), lift_of_memLp (hmem _),
        ← inner_add_left, ← MemLp.toLp_add]
      exact congrArg (fun v => ⟪v, Z m om⟫) (MemLp.toLp_congr _ _ (Eventually.of_forall
        fun z => by rw [e]))
    · have e : mixed (mulT (ρ m) (r • φ)) = r • mixed (mulT (ρ m) φ) := by
        rw [← mixed_smul (mulT (ρ m) φ).contDiff]
        congr 1
        funext z
        change ρ m z * (r * φ z) = r * (ρ m z * φ z)
        ring
      simp only [T]
      rw [lift_of_memLp (hmem _), lift_of_memLp (hmem _), ← real_inner_smul_left,
        ← MemLp.toLp_const_smul]
      exact congrArg (fun v => ⟪v, Z m om⟫) (MemLp.toLp_congr _ _ (Eventually.of_forall
        fun z => by rw [e]))
  have hadd : ∀ om (φ ψ : TestOn U), F om (φ + ψ) = F om φ + F om ψ := by
    intro om φ ψ
    obtain ⟨N, hN⟩ := exists_exhaustK_superset U
      (φ.hasCompactSupport.isCompact.union ψ.hasCompactSupport.isCompact)
      (union_subset φ.tsupport_subset ψ.tsupport_subset)
    have hs : tsupport ((φ + ψ : TestOn U) : ℂ → ℝ) ⊆ exhaustK U N :=
      (tsupport_add (φ : ℂ → ℝ) ψ).trans hN
    rw [hF N _ hs, hF N φ (subset_union_left.trans hN), hF N ψ (subset_union_right.trans hN),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => (hlin m φ ψ 0 om).1
  have hsmul : ∀ om (r : ℝ) (φ : TestOn U), F om (r • φ) = r • F om φ := by
    intro om r φ
    change (∑ᶠ m, T m om (r • φ)) = r • ∑ᶠ m, T m om φ
    rw [smul_finsum' r]
    · exact finsum_congr fun m => (hlin m φ φ r om).2
    · obtain ⟨N, hN⟩ := hex φ
      refine (finite_Iio (N + 1)).subset fun m hm => ?_
      by_contra hlt
      exact hm (hvanish N φ hN m om (by rw [mem_Iio] at hlt; omega))
  have hcont : ∀ om (K : Compacts ℂ) (hK : (K : Set ℂ) ⊆ (U : Set ℂ)),
      Continuous (F om ∘ TestFunction.ofSupportedIn hK) := by
    intro om K hK
    obtain ⟨N, hN⟩ := exists_exhaustK_superset U K.isCompact hK
    have e : F om ∘ TestFunction.ofSupportedIn hK
        = fun e => ∑ m ∈ Finset.range (N + 1), T m om (TestFunction.ofSupportedIn hK e) := by
      funext e
      exact hF N _ ((e.tsupport_subset).trans hN) om
    rw [e]
    refine continuous_finsetSum _ fun m _ => ?_
    have := hfin m
    exact (continuous_lift_mixed_mul (volume.restrict (Q m)) (ρ m) K hK).inner continuous_const
  let M : Ω → DistOn U := fun om => TestFunction.mkCLM ℝ (F om) (hadd om) (hsmul om) (hcont om)
  have hMF : ∀ om φ, M om φ = F om φ := fun _ _ => rfl
  refine ⟨M, ?_, fun φ => ?_⟩
  · have key : ∀ φ : TestOn U, Measurable[G] fun om => M om φ := by
      intro φ
      obtain ⟨N, hN⟩ := hex φ
      have e : (fun om => M om φ) = fun om => ∑ m ∈ Finset.range (N + 1), T m om φ := by
        funext om
        rw [hMF, hF N φ hN]
      rw [e]
      refine Finset.measurable_sum _ fun m _ => ?_
      have := hfin m
      exact (stronglyMeasurable_const.inner (hZm m)).measurable
    letI : MeasurableSpace Ω := G
    exact measurable_distOn_iff.2 key
  · obtain ⟨N, hN⟩ := hex φ
    have hstep : ∀ m, (fun om => T m om φ) =ᵐ[μ] μ[fun om => h om (mulT (ρ m) φ) | G] :=
      fun m => hZ m _ (hρQ m φ)
    have hsum : ∑ m ∈ Finset.range (N + 1), mulT (ρ m) φ = φ := by
      refine TestFunction.ext fun z => ?_
      have hz : (∑ m ∈ Finset.range (N + 1), mulT (ρ m) φ : TestOn U) z
          = ∑ m ∈ Finset.range (N + 1), ρ m z * φ z := by
        induction Finset.range (N + 1) using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          rfl
      rw [hz, ← Finset.sum_mul, hρsum]
      by_cases hz' : z ∈ tsupport (φ : ℂ → ℝ)
      · rw [hθ1 N (hN hz'), Pi.one_apply, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hz', mul_zero]
    have hint : ∀ m ∈ Finset.range (N + 1), Integrable (fun om => h om (mulT (ρ m) φ)) μ :=
      fun m _ => (memLp_eval hh _).integrable one_le_two
    have h1 := condExp_finsetSum hint G
    have e1 : (∑ m ∈ Finset.range (N + 1), fun om => h om (mulT (ρ m) φ)) = fun om => h om φ := by
      funext om
      rw [Finset.sum_apply, ← map_sum, hsum]
    rw [e1] at h1
    refine EventuallyEq.trans ?_ h1.symm
    filter_upwards [ae_all_iff.2 hstep] with om hom
    rw [hMF, hF N φ hN, Finset.sum_apply]
    exact Finset.sum_congr rfl fun m _ => hom m

end IGBlueprint.PrintedIV.MeanField
