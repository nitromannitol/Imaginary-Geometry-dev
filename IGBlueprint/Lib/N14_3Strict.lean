import IGBlueprint.Lib.N14_3StrictMeanLimit
import IGBlueprint.Lib.N14_3StrictCoupling
import IGBlueprint.Lib.N14_3Recovery
import IGBlueprint.Lib.N14_1Kernel
import IGBlueprint.Lib.N14_1Right
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N14_1Given
import IGBlueprint.Lib.N14_1PocketUnique
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N6_3Init
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.PathMeasurable
import InteractingSLE.Spec.Supplement.SB4SewCompare
import InteractingSLE.Spec.Supplement.SB4SewSides
import InteractingSLE.Spec.Sec7.R7Aux131Good
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Node 14.3 strict proof: `Bichord 2 (.one .right x 1) (N14_1.pairLaw 2 (.one .right x 1))`

This module closes the strict (`[propext, Classical.choice, Quot.sound]` only, zero `sorryAx`,
zero external axioms) proof of Node 14.3 (`IGBlueprint.n14_3`) by combining:

1. Ordering of the disjoint `κ = 2` flow-line pair (`Seal.Final.IsFlowLine_stays_right_of_lt`,
   `SB4SewCompare.available_subset_closedLeftSide_of_prefix_comparisons`,
   `SB4SewSides.leftSide_inter_H_subset_leftSideOf`) showing `η₂((0, ∞)) ⊆ leftComponent η₁R`.
2. Universal Schwarz-reflection boundary limit of `fwdMapInv W T` left of `chartAL W T`.
3. `N14_3StrictMeanLimit.exists_isCouplingCharFun_of_disjointFlowPair2` +
   `N14_3StrictCoupling.exists_ae_isIntegratedSLEEvolution_of_charFun_pos` +
   `StageLaw.evolves_driveOf` + `N6_3Init.chordal_eq_raw` to identify the conditional law of the
   second curve given the first under `condExpKernel` in both the direct (`(ηR, ηL)`) and reflected
   (`(refl ηL, refl ηR)`) directions.
4. Explicit Borel measurability of the left and right `shoreLaw` kernels via the canonical
   constant-clock parametrization `Curve.run` (`N1_1.measurable_run`), `exists_measurable_leftUniformizer`,
   and `N61_1.chordal_wdil'`.
5. `N14_1.pairLaw_bichord_of_conditionals` and `N14_3.n14_3_of_pairLaws` yielding `n14_3_strict`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open Function (invFunOn)
open Bornology (cobounded)
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N14_3Strict

open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper QuantumZipper.CA
open QuantumZipper.CA.Uniformizer QuantumZipper.CA.Kernel
open InteractingSLE.Sec7 InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal InteractingSLE.Sec7.PocketAdapt
open InteractingSLE.Sec7.PocketMeas InteractingSLE.Sec7.PocketCoupling
open InteractingSLE.Sec7.PhaseSel (condSub isProbabilityMeasure_condSub)
open InteractingSLE.Supp9B (leftSide)
open IGBlueprint.Lib.N1_1 (cmap)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

private theorem mirror_injective' : Function.Injective mirror :=
  Function.LeftInverse.injective N1_1.mirror_mirror

private theorem measurable_raw_of_eval {α : Type*} [MeasurableSpace α] {f : α → RawCurve}
    (h : ∀ u : unitInterval, Measurable fun a => f a u) : Measurable f :=
  ContinuousMap.measurable_iff_eval.2 h

private theorem eqOn_Hbar_of_H {f g : ℂ → ℂ} (hH : EqOn f g H)
    (hf : ContinuousOn f Hbar) (hg : ContinuousOn g Hbar) : EqOn f g Hbar := by
  intro z hz
  have hcl : z ∈ closure QuantumZipper.H := by rwa [Car.closure_H_eq_Hbar]
  haveI : (𝓝[QuantumZipper.H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h1 : Tendsto f (𝓝[QuantumZipper.H] z) (𝓝 (f z)) :=
    (hf z hz).tendsto.mono_left (nhdsWithin_mono z fun w hw => show 0 ≤ w.im from hw.le)
  have h2 : Tendsto g (𝓝[QuantumZipper.H] z) (𝓝 (g z)) :=
    (hg z hz).tendsto.mono_left (nhdsWithin_mono z fun w hw => show 0 ≤ w.im from hw.le)
  exact tendsto_nhds_unique h1 (h2.congr' (eventually_nhdsWithin_of_forall fun w hw => (hH hw).symm))

private theorem setLIntegral_condExpKernel' {Ω : Type} {𝓦 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (h𝓦 : 𝓦 ≤ mΩ)
    {A B : Set Ω} (hA : MeasurableSet[𝓦] A) (hB : MeasurableSet B) :
    ∫⁻ ω₀ in A, condExpKernel P 𝓦 ω₀ B ∂P = P (A ∩ B) := by
  have h1 := ProbabilityTheory.compProd_trim_condExpKernel (μ := P) h𝓦
  have h2 : (P.trim h𝓦 ⊗ₘ condExpKernel P 𝓦) (A ×ˢ B) = P (A ∩ B) := by
    have hdiag : Measurable[mΩ, 𝓦.prod mΩ] (Function.diag : Ω → Ω × Ω) :=
      ((@measurable_id Ω mΩ).mono le_rfl h𝓦).prodMk measurable_id
    rw [h1, @Measure.map_apply Ω (Ω × Ω) mΩ (𝓦.prod mΩ) _ _ hdiag _ (hA.prod hB)]
    rfl
  rw [← h2, Measure.compProd_apply_prod hA hB]
  exact (setLIntegral_trim h𝓦 (Kernel.measurable_coe (condExpKernel P 𝓦) hB) hA).symm

private theorem measure_inter_eq_of_compl_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S G : Set Ω} (hGm : MeasurableSet G) (hGc : P Gᶜ = 0) :
    P (S ∩ G) = P S := by
  have h0 : P (S \ G) = 0 := measure_mono_null (fun _ h => h.2) hGc
  rw [← measure_inter_add_diff S hGm, h0, add_zero]

private theorem sph_eq_pole_or_pt (p : Sph) : p = pole ∨ ∃ z : ℂ, p = pt z :=
  OnePoint.rec (Or.inl rfl) (fun z => Or.inr ⟨z, rfl⟩) p

private theorem denseRange_rat_toNNReal : Dense (Set.range fun q : ℚ => Real.toNNReal (q : ℝ)) :=
  Metric.dense_iff.2 fun t r hr => by
    have hlt : max 0 ((t : ℝ) - r) < (t : ℝ) + r := by
      have ht := t.coe_nonneg
      rcases max_cases (0 : ℝ) ((t : ℝ) - r) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := (le_max_left (0 : ℝ) ((t : ℝ) - r)).trans hq1.le
    refine ⟨Real.toNNReal (q : ℝ), ?_, ⟨q, rfl⟩⟩
    rw [Metric.mem_ball, NNReal.dist_eq, Real.coe_toNNReal _ hq0, abs_lt]
    have hle := le_max_right (0 : ℝ) ((t : ℝ) - r)
    constructor <;> linarith

private theorem pt_mem_closure_half_iff {z : ℂ} : pt z ∈ closure half ↔ 0 ≤ z.im := by
  constructor
  · intro hz
    have hcl : z ∈ closure QuantumZipper.H := by
      have hpre : pt ⁻¹' half = QuantumZipper.H := by ext w; exact N17_2Chart.mem_half
      rw [← hpre]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_subset_closure_preimage hz
    rwa [QuantumZipper.CA.Car.closure_H_eq_Hbar] at hcl
  · intro hz
    have hzcl : z ∈ closure QuantumZipper.H := by
      rw [QuantumZipper.CA.Car.closure_H_eq_Hbar]; exact hz
    exact closure_mono (fun w hw => by obtain ⟨u, hu, rfl⟩ := hw; exact N17_2Chart.mem_half.2 hu)
      (image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hzcl, rfl⟩)

private theorem regular_of_isSimpleChord {η : ℝ → ℂ} (hη : IsSimpleChord η) :
    N5_2.Regular (fun t : ℝ≥0 => η t) ⊤ := by
  refine ⟨(hη.2.1.comp_continuous continuous_subtype_val fun t => NNReal.coe_nonneg t).continuousOn,
    fun _ => ?_⟩
  change Tendsto ((((↑) : ℂ → OnePoint ℂ) ∘ fun t : ℝ≥0 => η t)) atTop (𝓝 (OnePoint.infty : OnePoint ℂ))
  rw [← tendsto_comap_iff, OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact,
    ← Metric.cobounded_eq_cocompact]
  exact tendsto_norm_atTop_iff_cobounded.1 (hη.2.2.2.2.comp (NNReal.tendsto_coe_atTop.2 tendsto_id))

private theorem good_chordCurve {η : ℝ → ℂ} (hη : IsSimpleChord η) :
    (chordCurve η).Simple ∧ (chordCurve η).run 0 = pt 0 ∧ (chordCurve η).run 1 = pole ∧
      (chordCurve η).trace ⊆ closure half ∧ Disjoint (chordCurve η).realTrace Side.left.ray := by
  have hreg := regular_of_isSimpleChord hη
  have hF := N5_2.continuousOn_ctFun hreg
  have hL := N5_2.clock_pos hreg
  set p := N5_2.rawOf (N5_2.ctFun (fun t : ℝ≥0 => η t) ⊤)
  have hpu : ∀ u : unitInterval, p u = N5_2.ctFun (fun t : ℝ≥0 => η t) ⊤ u := N1_2.ofFun_spec hF
  have hfin : (chordCurve η).finiteTrace = η '' Ici (0 : ℝ) := by
    rw [chordCurve, N5_2.finiteTrace_completed hreg]
    ext z; simp only [mem_image, mem_setOf_eq, le_top, true_and, mem_Ici]
    exact ⟨fun ⟨t, ht⟩ => ⟨t, NNReal.coe_nonneg t, ht⟩, fun ⟨t, ht, h⟩ => ⟨⟨t, ht⟩, h⟩⟩
  have hct_inj : ∀ u v : unitInterval, p u = p v → u = v := fun u v heq => by
    rw [hpu u, hpu v] at heq
    simp only [N5_2.ctFun] at heq
    by_cases hu1 : (u : ℝ) < 1 <;> by_cases hv1 : (v : ℝ) < 1
    · rw [if_pos hu1, if_pos hv1] at heq
      have hu_nn : 0 ≤ (u : ℝ) / (1 - (u : ℝ)) := div_nonneg u.2.1 (sub_pos.2 hu1).le
      have hv_nn : 0 ≤ (v : ℝ) / (1 - (v : ℝ)) := div_nonneg v.2.1 (sub_pos.2 hv1).le
      have h1 : (u : ℝ) / (1 - (u : ℝ)) = (v : ℝ) / (1 - (v : ℝ)) := by
        have h2 := OnePoint.coe_injective heq
        simp only [min_eq_right le_top, ENNReal.toNNReal_coe] at h2
        have h3 := hη.2.2.1 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) h2
        simpa [Real.coe_toNNReal _ hu_nn, Real.coe_toNNReal _ hv_nn] using h3
      have hdu : 1 - (u : ℝ) ≠ 0 := (sub_pos.2 hu1).ne'
      have hdv : 1 - (v : ℝ) ≠ 0 := (sub_pos.2 hv1).ne'
      rw [div_eq_div_iff hdu hdv] at h1
      exact Subtype.ext (by linarith)
    · rw [if_pos hu1, if_neg hv1] at heq; exact absurd heq (OnePoint.coe_ne_infty _)
    · rw [if_neg hu1, if_pos hv1] at heq; exact absurd heq.symm (OnePoint.coe_ne_infty _)
    · exact Subtype.ext (by linarith [u.2.2, v.2.2, not_lt.1 hu1, not_lt.1 hv1])
  have hsimple : (chordCurve η).Simple := by
    intro a ha b hb heq
    obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj p hL ⟨a, ha⟩
    obtain ⟨v, hv⟩ := N4_3Rep.Phi_surj p hL ⟨b, hb⟩
    have hae : a = (N4_3Rep.Phi p u : ℝ) := congrArg Subtype.val hu.symm
    have hbe : b = (N4_3Rep.Phi p v : ℝ) := congrArg Subtype.val hv.symm
    rw [hae, hbe, chordCurve, N5_2.completedTrace_eq, N5_2.run_Phi hF hL, N5_2.run_Phi hF hL] at heq
    have huv : u = v := hct_inj u v (by rw [hpu u, hpu v]; exact heq)
    rw [hae, hbe, huv]
  have h0 : (chordCurve η).run 0 = pt 0 := by
    have h0e : (0 : ℝ) = (N4_3Rep.Phi p 0 : ℝ) := by rw [N4_3Rep.Phi_zero p hL]; rfl
    rw [h0e, chordCurve, N5_2.completedTrace_eq, N5_2.run_Phi hF hL]
    simp [N5_2.ctFun, hη.1]
  have h1 : (chordCurve η).run 1 = pole := by
    have h1e : (1 : ℝ) = (N4_3Rep.Phi p 1 : ℝ) := by rw [N4_3Rep.Phi_one p hL]; rfl
    rw [h1e, chordCurve, N5_2.completedTrace_eq, N5_2.run_Phi hF hL]
    simp [N5_2.ctFun]
  have hcl : (chordCurve η).trace ⊆ closure half := by
    rintro z ⟨a, ha, rfl⟩
    obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj p hL ⟨a, ha⟩
    have hae : a = (N4_3Rep.Phi p u : ℝ) := congrArg Subtype.val hu.symm
    rw [hae, chordCurve, N5_2.completedTrace_eq, N5_2.run_Phi hF hL]
    simp only [N5_2.ctFun]
    split_ifs with hu1
    · refine pt_mem_closure_half_iff.2 ?_
      set t := ((u : ℝ) / (1 - (u : ℝ))).toNNReal
      rcases (zero_le : (0 : ℝ≥0) ≤ t).eq_or_lt with ht0 | htpos
      · simp [← ht0, hη.1]
      · exact (hη.2.2.2.1 t htpos).le
    · exact N17_2Chart.pole_mem
  have hav : Disjoint (chordCurve η).realTrace Side.left.ray := by
    rw [Set.disjoint_left]
    intro x hx hxr
    have hxf : (x : ℂ) ∈ (chordCurve η).finiteTrace := hx
    rw [hfin] at hxf
    obtain ⟨t, ht, htx⟩ := hxf
    rcases (show (0 : ℝ) ≤ t from ht).lt_or_eq with hpos | rfl
    · have h1 : (0 : ℝ) < (η t).im := hη.2.2.2.1 t hpos
      rw [htx] at h1; simp at h1
    · rw [hη.1] at htx
      have hx0 : x = 0 := by exact_mod_cast htx.symm
      have : 0 < -1 * x := hxr
      linarith
  exact ⟨hsimple, h0, h1, hcl, hav⟩

open scoped ComplexOrder in
private theorem isLeftUniformizer_unique {η : ℝ → ℂ} {φ₁ φ₂ : ℂ → ℂ}
    (hη : IsSimpleChord η) (h₁ : IsLeftUniformizer η φ₁) (h₂ : IsLeftUniformizer η φ₂) :
    EqOn φ₁ φ₂ (leftComponent η) := by
  obtain ⟨Ψ₁, hDo, hΨ₁d, hΨ₁b, hΨ₁m1, hΨ₁dpos, hΨ₁eq⟩ := leftReflection η φ₁ hη h₁
  obtain ⟨Ψ₂, -, hΨ₂d, hΨ₂b, hΨ₂m1, hΨ₂dpos, hΨ₂eq⟩ := leftReflection η φ₂ hη h₂
  have hS_conf : SupercriticalConformalCovariance.IsConformalBijection slitDiskMap (ball (0 : ℂ) 1) slitNeg :=
    ⟨differentiableOn_slitDiskMap, ⟨mapsTo_slitDiskMap, injOn_slitDiskMap, image_slitDiskMap.symm.subset⟩⟩
  have hΨ₁_inv := isConformalBijection_invFunOn hDo ⟨hΨ₁d, hΨ₁b⟩
  have hΨ₂_inv := isConformalBijection_invFunOn hDo ⟨hΨ₂d, hΨ₂b⟩
  set f₁ : ℂ → ℂ := invFunOn Ψ₁ (leftDoubled η) ∘ slitDiskMap
  set f₂ : ℂ → ℂ := invFunOn Ψ₂ (leftDoubled η) ∘ slitDiskMap
  have hf₁_conf : SupercriticalConformalCovariance.IsConformalBijection f₁ (ball (0 : ℂ) 1) (leftDoubled η) :=
    ⟨hΨ₁_inv.1.comp hS_conf.1 hS_conf.2.mapsTo, hΨ₁_inv.2.comp hS_conf.2⟩
  have hf₂_conf : SupercriticalConformalCovariance.IsConformalBijection f₂ (ball (0 : ℂ) 1) (leftDoubled η) :=
    ⟨hΨ₂_inv.1.comp hS_conf.1 hS_conf.2.mapsTo, hΨ₂_inv.2.comp hS_conf.2⟩
  have hm1_mem : (-1 : ℂ) ∈ leftDoubled η := neg_one_mem_leftDoubled η
  have hf₁0 : f₁ 0 = -1 := by
    show invFunOn Ψ₁ (leftDoubled η) (slitDiskMap 0) = -1
    conv_lhs => rw [slitDiskMap_zero, ← hΨ₁m1]
    exact hΨ₁b.invOn_invFunOn.1 hm1_mem
  have hf₂0 : f₂ 0 = -1 := by
    show invFunOn Ψ₂ (leftDoubled η) (slitDiskMap 0) = -1
    conv_lhs => rw [slitDiskMap_zero, ← hΨ₂m1]
    exact hΨ₂b.invOn_invFunOn.1 hm1_mem
  have hSdpos : 0 < deriv slitDiskMap 0 := by
    rw [deriv_slitDiskMap_zero]; exact Complex.lt_def.2 ⟨by norm_num, by simp⟩
  have hS0d : HasDerivAt slitDiskMap (deriv slitDiskMap 0) 0 :=
    (differentiableOn_slitDiskMap.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hf₁d : 0 < deriv f₁ 0 := by
    have hd1 : HasDerivAt (invFunOn Ψ₁ (leftDoubled η)) (deriv Ψ₁ (-1))⁻¹ (Ψ₁ (-1)) :=
      Koebe.hasDerivAt_invFunOn_of_injOn hDo hΨ₁d hΨ₁b.injOn hm1_mem
    have hd1' : HasDerivAt (invFunOn Ψ₁ (leftDoubled η)) (deriv Ψ₁ (-1))⁻¹ (slitDiskMap 0) :=
      (hΨ₁m1.trans slitDiskMap_zero.symm) ▸ hd1
    rw [(hd1'.comp 0 hS0d).deriv]
    exact inv_mul_pos_of_pos hΨ₁dpos hSdpos
  have hf₂d : 0 < deriv f₂ 0 := by
    have hd2 : HasDerivAt (invFunOn Ψ₂ (leftDoubled η)) (deriv Ψ₂ (-1))⁻¹ (Ψ₂ (-1)) :=
      Koebe.hasDerivAt_invFunOn_of_injOn hDo hΨ₂d hΨ₂b.injOn hm1_mem
    have hd2' : HasDerivAt (invFunOn Ψ₂ (leftDoubled η)) (deriv Ψ₂ (-1))⁻¹ (slitDiskMap 0) :=
      (hΨ₂m1.trans slitDiskMap_zero.symm) ▸ hd2
    rw [(hd2'.comp 0 hS0d).deriv]
    exact inv_mul_pos_of_pos hΨ₂dpos hSdpos
  have hfeq : EqOn f₁ f₂ (ball (0 : ℂ) 1) :=
    eqOn_of_image_eq_of_deriv_pos hf₁_conf.1 hf₁_conf.2.injOn hf₂_conf.1 hf₂_conf.2.injOn
      (hf₁_conf.2.image_eq.trans hf₂_conf.2.image_eq.symm) (hf₁0.trans hf₂0.symm) hf₁d hf₂d
  intro z hz
  have hzd : z ∈ leftDoubled η := leftComponent_subset_leftDoubled η hz
  have hΨ₁z : Ψ₁ z ∈ slitNeg := hΨ₁b.mapsTo hzd
  obtain ⟨w, hw, hSw⟩ := hS_conf.2.surjOn hΨ₁z
  have hzw1 : f₁ w = z := by
    show invFunOn Ψ₁ (leftDoubled η) (slitDiskMap w) = z
    rw [hSw]; exact hΨ₁b.invOn_invFunOn.1 hzd
  have hzw2 : f₂ w = z := (hfeq hw).symm.trans hzw1
  have hΨ₂z : Ψ₂ z = slitDiskMap w := by
    rw [← hzw2]; exact hΨ₂b.invOn_invFunOn.2 (hS_conf.2.mapsTo hw)
  rw [← hΨ₁eq hz, ← hΨ₂eq hz, hΨ₂z, hSw]

private theorem dilation_comp_apply {a b : ℝ} (z : Sph) :
    dilation a (dilation b z) = dilation (a * b) z := by
  induction z using OnePoint.rec with
  | infty => simp [dilation, atInfinity]
  | coe w =>
    show pt ((a : ℂ) * ((b : ℂ) * w)) = pt (((a * b : ℝ) : ℂ) * w)
    push_cast; ring_nf

/-! ### Section 1: Ordering implies `η₂((0, ∞)) ⊆ leftComponent η₁R` -/

/-- A continuous, transient, injective `η₁ : ℝ≥0 → ℂ` with `η₁ 0 = 0` and `η₁((0, ∞)) ⊆ ℍ` is a
`Supp9B.IsProperCurve`. -/
private theorem isProperCurve_of_good {η : ℝ≥0 → ℂ} (hc : Continuous η)
    (htr : Tendsto (pt ∘ η) atTop (𝓝 pole)) (hinj : Function.Injective η)
    (h0 : η 0 = 0) (hH : ∀ t : ℝ≥0, 0 < t → η t ∈ H) :
    Supp9B.IsProperCurve η := by
  have hinf : Tendsto (fun s : ℝ≥0 => ‖η s‖) atTop atTop := by
    have h2 : Tendsto η atTop (Filter.comap ((↑) : ℂ → OnePoint ℂ) (𝓝 (OnePoint.infty : OnePoint ℂ))) :=
      tendsto_comap_iff.2 htr
    rw [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact] at h2
    exact tendsto_norm_cocompact_atTop.comp h2
  refine ⟨hc, hinj, fun t => ?_, hinf⟩
  rcases (zero_le : (0 : ℝ≥0) ≤ t).eq_or_lt with rfl | ht
  · rw [h0]; simp
  · exact (hH t ht).le

/-- Deterministic ordering-to-`leftComponent`: if `(η₁, η₂)` are disjoint continuous injective
transient curves in `ℍ` starting at `0` with `HasOrderedProperCompletions η₁ s η₂ a` at all
`(s, a)`, then `η₂ t ∈ leftComponent (fun s => η₁ s.toNNReal)` for every `t > 0`. -/
theorem mem_leftComponent_of_ordered {η₁ η₂ : ℝ≥0 → ℂ}
    (hc₁ : Continuous η₁) (hc₂ : Continuous η₂)
    (htr₁ : Tendsto (pt ∘ η₁) atTop (𝓝 pole)) (htr₂ : Tendsto (pt ∘ η₂) atTop (𝓝 pole))
    (hinj₁ : Function.Injective η₁) (hinj₂ : Function.Injective η₂)
    (h0₁ : η₁ 0 = 0) (h0₂ : η₂ 0 = 0)
    (hH₁ : ∀ t : ℝ≥0, 0 < t → η₁ t ∈ H) (hH₂ : ∀ t : ℝ≥0, 0 < t → η₂ t ∈ H)
    (hdisj : ∀ s t : ℝ≥0, 0 < s → 0 < t → η₁ s ≠ η₂ t)
    (hord : ∀ s a : ℝ≥0, HasOrderedProperCompletions η₁ s η₂ a) :
    ∀ t : ℝ≥0, 0 < t → η₂ t ∈ leftComponent (fun s : ℝ => η₁ s.toNNReal) := by
  have hP₁ : Supp9B.IsProperCurve η₁ := isProperCurve_of_good hc₁ htr₁ hinj₁ h0₁ hH₁
  have hη₁R : IsSimpleChord (fun s : ℝ => η₁ s.toNNReal) :=
    isSimpleChord_of_nnreal hc₁ htr₁ hinj₁ h0₁ hH₁
  have hS1 : ∀ s a : ℝ≥0, (a : ℝ≥0∞) ≤ ⊤ →
      Theorem14.SB.IsOneSided (η₁ '' Icc 0 s ∪ ((↑) : ℝ → ℂ) '' Icc (0 : ℝ) 0) η₂ a := by
    intro s a _
    obtain ⟨α', β', hα', hβ', hsub⟩ := hord s a
    have hPα := Supp9B.isProperCurve_of_isProperCompletion hα'
    have hPβ := Supp9B.isProperCurve_of_isProperCompletion hβ'
    have hα0 : α' 0 = 0 := (hα'.2.2.2.2 0 zero_le).trans h0₁
    have hβ0 : β' 0 = 0 := (hβ'.2.2.2.2 0 zero_le).trans h0₂
    have hdual : range α' ⊆ Supp9B.closedRightSide β' :=
      Supp9B.range_subset_closedRightSide hPα hPβ (by rw [hα0]; rfl) (by rw [hβ0]; rfl)
        (by rw [hα0, hβ0]) hsub
    refine ⟨β', hβ', ?_⟩
    rintro z (⟨u, ⟨hu0, hus⟩, rfl⟩ | ⟨r, ⟨hr1, hr2⟩, rfl⟩)
    · exact hdual ⟨u, hα'.2.2.2.2 u hus⟩
    · have hr0 : r = 0 := le_antisymm hr2 hr1
      subst hr0
      exact Or.inr (Or.inl ⟨0, hβ0⟩)
  have hclL : η₂ '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ⊤} ⊆ closedLeftSide η₁ :=
    Theorem14.SB.available_subset_closedLeftSide_of_prefix_comparisons hP₁ h0₁ le_rfl
      (by simpa using h0₂) hS1
  have hrange_eq : range η₁ = (fun s : ℝ => η₁ s.toNNReal) '' Ici (0 : ℝ) := by
    ext z
    simp only [mem_range, mem_image, mem_Ici]
    exact ⟨fun ⟨s, hs⟩ => ⟨(s : ℝ), s.coe_nonneg, by simpa using hs⟩,
      fun ⟨s, _, hs⟩ => ⟨s.toNNReal, hs⟩⟩
  intro t ht
  have hmem : η₂ t ∈ closedLeftSide η₁ := hclL ⟨t, show (t : ℝ≥0∞) ≤ ⊤ from le_top, rfl⟩
  have hH2t : η₂ t ∈ H := hH₂ t ht
  have hnotS : η₂ t ∉ seedRayClosure η₁ := by
    rintro (⟨s, hs⟩ | ⟨_, him⟩)
    · rcases (zero_le : (0 : ℝ≥0) ≤ s).eq_or_lt with rfl | hspos
      · rw [h0₁] at hs
        have : (0 : ℝ) < (η₂ t).im := hH2t
        rw [← hs] at this; simp at this
      · exact hdisj s t hspos ht hs
    · rw [h0₁] at him
      have : (0 : ℝ) < (η₂ t).im := hH2t
      simp at him
      linarith
  have hL : η₂ t ∈ leftSide η₁ ∩ H := ⟨hmem.resolve_right hnotS, hH2t⟩
  have hLO : η₂ t ∈ leftSideOf (range η₁) :=
    Theorem14.SB.leftSide_inter_H_subset_leftSideOf hP₁ h0₁ hL
  obtain ⟨hmem_diff, x, hxneg, _, hxcl⟩ := hLO
  obtain ⟨δ, hδ, hnear⟩ := mem_leftComponent_of_near_neg hη₁R hxneg
  obtain ⟨z, hzC, hzd⟩ := Metric.mem_closure_iff.1 hxcl δ hδ
  have hz_diff : z ∈ H \ range η₁ := connectedComponentIn_subset _ _ hzC
  have hzL : z ∈ leftComponent (fun s : ℝ => η₁ s.toNNReal) :=
    hnear z hz_diff.1 (by rwa [dist_comm])
  rw [leftComponent_eq hη₁R] at hzL ⊢
  rw [hrange_eq] at hzC hmem_diff
  have hcc1 : connectedComponentIn (slitH (fun s : ℝ => η₁ s.toNNReal)) (η₂ t) =
      connectedComponentIn (slitH (fun s : ℝ => η₁ s.toNNReal)) z :=
    connectedComponentIn_eq hzC
  have hcc2 : connectedComponentIn (slitH (fun s : ℝ => η₁ s.toNNReal))
      (zStar (fun s : ℝ => η₁ s.toNNReal)) =
      connectedComponentIn (slitH (fun s : ℝ => η₁ s.toNNReal)) z :=
    connectedComponentIn_eq hzL
  rw [hcc2, ← hcc1]
  exact mem_connectedComponentIn hmem_diff

/-- Every `DisjointFlowPair2` almost surely satisfies `D.η₂ ω t ∈ leftComponent (D.η₁ ω)` for `t > 0`. -/
theorem ae_mem_leftComponent_of_disjointFlowPair2 {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (D : DisjointFlowPair2 Ω P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → D.η₂ ω t ∈ leftComponent (fun s : ℝ => D.η₁ ω s.toNNReal) := by
  have hsr := Seal.Final.IsFlowLine_stays_right_of_lt (hκ := by norm_num) (hκ4 := by norm_num)
    (hb := D.hb) (hx := le_rfl) (hθ := D.hθ) (hh := D.hh) (hη₁ := D.hfl₁) (hη₂ := D.hfl₂)
  filter_upwards [D.hae, hsr.1] with ω hω hord
  rcases hω with ⟨hζ₁, hζ₂, hc₁, hc₂, htr₁, htr₂, hinj₁, hinj₂, h0₁, h0₂, hH₁, hH₂, hdisj, -⟩
  rw [hζ₁, hζ₂] at hord
  exact mem_leftComponent_of_ordered hc₁ hc₂ htr₁ htr₂ hinj₁ hinj₂ h0₁ h0₂ hH₁ hH₂ hdisj
    fun s a => hord s a ENNReal.coe_lt_top ENNReal.coe_lt_top

/-! ### Section 2: Universal boundary limit of `fwdMapInv W T` left of `chartAL W T` -/

/-- For any continuous Loewner driver `W` with `W 0 = 0`, any `T ≥ 0`, and any `t < chartAL W T`,
there is a unique alive point `y > 0` for `-W` at time `T` with `rightImg (-W) y T = -t - W T`,
and the inverse Loewner map `fwdMapInv W T` satisfies `extendFrom H (fwdMapInv W T) t = -y`. -/
theorem extendFrom_fwdMapInv_eq_of_lt_chartAL {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t < WangWu.chartAL W T) :
    ∃ y : ℝ, 0 < y ∧ MartChar.RealFlow.Alive (fun s => -W s) y T ∧
      MartChar.RealFlow.rightImg (fun s => -W s) y T = -t - W T ∧
      extendFrom H (fwdMapInv W T) (t : ℂ) = (-y : ℂ) := by
  have hWn : Continuous fun s => -W s := hW.neg
  have hM : MartChar.RealFlow.rightImg (fun s => -W s) 0 T < -t - W T := by
    rw [WangWu.chartAL] at ht; linarith
  obtain ⟨y, hy0, hyA, hyg⟩ := Restart.RetAux79.exists_alive_gImg_eq hWn hT hM
  have hyR : MartChar.RealFlow.rightImg (fun s => -W s) y T = -t - W T :=
    (MartChar.RealFlow.rightImg_eq_gImg hWn hT hyA).trans hyg
  -- Also pick a slightly smaller alive point `y_R < y` so every real point near `-y` is alive
  set tR : ℝ := (t + WangWu.chartAL W T) / 2 with htR_def
  have htR : tR < WangWu.chartAL W T := by linarith
  have hMR : MartChar.RealFlow.rightImg (fun s => -W s) 0 T < -tR - W T := by
    rw [WangWu.chartAL] at htR; linarith
  obtain ⟨yR, hyR0, hyRA, hyRg⟩ := Restart.RetAux79.exists_alive_gImg_eq hWn hT hMR
  have hyR_lt : yR < y := by
    by_contra hle
    have hyyR : y ≤ yR := not_lt.1 hle
    have h1 : MartChar.RealFlow.rightImg (fun s => -W s) y T ≤
        MartChar.RealFlow.rightImg (fun s => -W s) yR T :=
      MartChar.RealFlow.rightImg_mono_index hWn hT hyyR
    rw [hyR, MartChar.RealFlow.rightImg_eq_gImg hWn hT hyRA, hyRg] at h1
    linarith
  -- Construct the forward solution from `-y` and Schwarz-reflect `fwdMap W T` around `-y`
  have hsol : ∃ u, QuantumZipper.IsForwardSol W ((-y : ℝ) : ℂ) T u ∧ u T = (t : ℂ) := by
    have h1 : QuantumZipper.IsForwardSol W ((-y : ℝ) : ℂ) T
        (fun s => -((MartChar.RealFlow.cflow (fun s => -W s) y s : ℝ) : ℂ)) := by
      rw [Complex.ofReal_neg]; exact WangWu.isForwardSol_neg_of_alive hW hyA
    refine ⟨_, h1, ?_⟩
    rcases Restart.RetAux79.isForwardSol_real_cases hW hW0 hT h1 with ⟨hpos, -, -⟩ | ⟨-, -, huT⟩
    · linarith
    · rw [neg_neg, hyg] at huT
      rw [huT]; push_cast; ring
  obtain ⟨u, hu, huT⟩ := hsol
  obtain ⟨δ, hδ, hlow⟩ := InteractingSLE.exists_two_mul_le_norm_of_isForwardSol hT hu
  set E : ℝ := Real.exp (2 / δ ^ 2 * T)
  have hE : 0 < E := Real.exp_pos _
  set r₀ : ℝ := min (y - yR) (δ / (2 * E))
  have hr₀ : 0 < r₀ := lt_min (by linarith) (by positivity)
  have hsub_off : ∀ z ∈ H ∩ ball ((-y : ℝ) : ℂ) r₀, z ∉ fwdHull W T := by
    intro z ⟨hzH, hzB⟩
    have hzd : ‖z - ((-y : ℝ) : ℂ)‖ < δ / (2 * E) :=
      (mem_ball.1 hzB).trans_le (min_le_right _ _) |> fun h => by rwa [dist_eq_norm] at h
    have hzp : ‖z - ((-y : ℝ) : ℂ)‖ * E < δ := by
      have h1 := mul_lt_mul_of_pos_right hzd hE
      have h2 : δ / (2 * E) * E = δ / 2 := by field_simp [hE.ne']
      linarith
    exact InteractingSLE.not_mem_fwdHull_of_isForwardSol hW hu hδ hlow hzH hzp
  have hreal_alive : ∀ x : ℝ, (x : ℂ) ∈ ball ((-y : ℝ) : ℂ) r₀ →
      ∃ ux, QuantumZipper.IsForwardSol W (x : ℂ) T ux ∧ (ux T).im = 0 := by
    intro x hxB
    have hxd : |x - (-y)| < y - yR := by
      have h1 := (mem_ball.1 hxB).trans_le (min_le_left _ _)
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1
    have hx_neg : yR ≤ -x := by linarith [(abs_lt.1 hxd).2]
    have hxA : MartChar.RealFlow.Alive (fun s => -W s) (-x) T := hyRA.of_le hWn hx_neg hT
    have hux : QuantumZipper.IsForwardSol W (x : ℂ) T
        (fun s => -((MartChar.RealFlow.cflow (fun s => -W s) (-x) s : ℝ) : ℂ)) := by
      have h1 := WangWu.isForwardSol_neg_of_alive hW hxA
      simpa only [Complex.ofReal_neg, neg_neg] using h1
    exact ⟨_, hux, InteractingSLE.im_eq_zero_of_isForwardSol_real hW hux ⟨hT, le_rfl⟩⟩
  set g : ℂ → ℂ := extendFrom H (fwdMap W T)
  have hgeqH : ∀ z ∈ H ∩ ball ((-y : ℝ) : ℂ) r₀, g z = fwdMap W T z := fun z hz => by
    have h1 : ContinuousAt (fwdMap W T) z :=
      ((QuantumZipper.FwdHolo.differentiableOn_fwdMap hW hT).continuousOn.mono
        fun w hw => ⟨hw.1, hsub_off w hw⟩).continuousAt ((isOpen_H.inter isOpen_ball).mem_nhds hz)
    exact extendFrom_eq (subset_closure hz.1) (h1.tendsto.mono_left nhdsWithin_le_nhds)
  have hgd : DifferentiableOn ℂ g (H ∩ ball ((-y : ℝ) : ℂ) r₀) :=
    ((QuantumZipper.FwdHolo.differentiableOn_fwdMap hW hT).mono
      fun z hz => ⟨hz.1, hsub_off z hz⟩).congr hgeqH
  have hgeqR : ∀ x : ℝ, (x : ℂ) ∈ ball ((-y : ℝ) : ℂ) r₀ →
      Tendsto (fwdMap W T) (𝓝[H] (x : ℂ)) (𝓝 (g (x : ℂ))) ∧ (g (x : ℂ)).im = 0 := by
    intro x hxB
    obtain ⟨ux, hux, him⟩ := hreal_alive x hxB
    have hlim := InteractingSLE.tendsto_fwdMap_of_isForwardSol hW hT hux
    have hgx : g (x : ℂ) = ux T :=
      extendFrom_eq (by show (x : ℂ) ∈ closure QuantumZipper.H; rw [Car.closure_H_eq_Hbar]; simp [Hbar]) hlim
    rw [hgx]
    exact ⟨hlim, him⟩
  have hgc : ContinuousOn g (Hbar ∩ ball ((-y : ℝ) : ℂ) r₀) := by
    intro z ⟨hzHb, hzB⟩
    rcases (show 0 ≤ z.im from hzHb).lt_or_eq with hzpos | hzim0
    · have h1 : ContinuousAt (fwdMap W T) z :=
        ((QuantumZipper.FwdHolo.differentiableOn_fwdMap hW hT).continuousOn.mono
          fun w hw => ⟨hw.1, hsub_off w hw⟩).continuousAt ((isOpen_H.inter isOpen_ball).mem_nhds ⟨hzpos, hzB⟩)
      have h2 : ContinuousAt g z := h1.congr (Filter.eventuallyEq_of_mem
        ((isOpen_H.inter isOpen_ball).mem_nhds ⟨hzpos, hzB⟩) fun w hw => (hgeqH w hw).symm)
      exact h2.continuousWithinAt
    · have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim0])
      rw [hzr] at hzB ⊢
      have hlim := (hgeqR z.re hzB).1
      -- Extend `Tendsto` from `𝓝[H]` to `𝓝[Hbar ∩ B]` using `Metric.tendsto_nhdsWithin_nhds`
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlim (ε / 2) (half_pos hε)
      obtain ⟨ρ', hρ', hρ'_sub⟩ := Metric.isOpen_iff.1 isOpen_ball (z.re : ℂ) hzB
      refine ⟨min ρ ρ', lt_min hρ hρ', fun w ⟨hwHb, hwB⟩ hwd => ?_⟩
      rcases (show 0 ≤ w.im from hwHb).lt_or_eq with hwpos | hwim0
      · rw [hgeqH w ⟨hwpos, hwB⟩]
        exact (hρ_ball hwpos (hwd.trans_le (min_le_left _ _))).trans (half_lt_self hε)
      · have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simp [hwim0])
        rw [hwr] at hwB hwd ⊢
        have hlimw := (hgeqR w.re hwB).1
        obtain ⟨σ, hσ, hσ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlimw (ε / 2) (half_pos hε)
        set η_pt : ℂ := (w.re : ℂ) + (min (σ / 2) ((min ρ ρ' - dist (w.re : ℂ) (z.re : ℂ)) / 2) : ℝ) * I
        have hmin_pos : 0 < min (σ / 2) ((min ρ ρ' - dist (w.re : ℂ) (z.re : ℂ)) / 2) :=
          lt_min (half_pos hσ) (half_pos (sub_pos.2 hwd))
        have hηH : η_pt ∈ H := by show 0 < η_pt.im; simp [η_pt, hmin_pos]
        have hdw : dist η_pt (w.re : ℂ) < σ := by
          rw [dist_eq_norm]; simp only [η_pt, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_of_nonneg hmin_pos.le]
          exact (min_le_left _ _).trans_lt (half_lt_self hσ)
        have hdz : dist η_pt (z.re : ℂ) < ρ := by
          have h1 : dist η_pt (w.re : ℂ) < min ρ ρ' - dist (w.re : ℂ) (z.re : ℂ) := by
            rw [dist_eq_norm]; simp only [η_pt, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_of_nonneg hmin_pos.le]
            exact (min_le_right _ _).trans_lt (half_lt_self (sub_pos.2 hwd))
          have h2 := dist_triangle η_pt (w.re : ℂ) (z.re : ℂ)
          linarith [min_le_left ρ ρ']
        have h1 := hσ_ball hηH hdw
        have h2 := hρ_ball hηH hdz
        have h3 := dist_triangle (g (w.re : ℂ)) (fwdMap W T η_pt) (g (z.re : ℂ))
        rw [dist_comm (g (w.re : ℂ)) (fwdMap W T η_pt)] at h3
        linarith
  have hreal : ∀ z ∈ ball ((-y : ℝ) : ℂ) r₀, z.im = 0 → (g z).im = 0 := by
    intro z hzB hzim
    have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
    rw [hzr] at hzB ⊢
    exact (hgeqR z.re hzB).2
  obtain ⟨G, hGd, hGeq, hGconj⟩ := QuantumZipper.CA.exists_reflection_extension hgd hgc hreal
  have hGy : G ((-y : ℝ) : ℂ) = (t : ℂ) := by
    rw [hGeq ⟨by simp [Hbar], mem_ball_self hr₀⟩]
    exact (extendFrom_eq (by show ((-y : ℝ) : ℂ) ∈ closure QuantumZipper.H; rw [Car.closure_H_eq_Hbar]; simp [Hbar])
      (InteractingSLE.tendsto_fwdMap_of_isForwardSol hW hT hu)).trans huT
  have hGan : AnalyticAt ℂ G ((-y : ℝ) : ℂ) :=
    hGd.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr₀))
  have hnot_const : ¬ (G =ᶠ[𝓝 ((-y : ℝ) : ℂ)] fun _ => G ((-y : ℝ) : ℂ)) := by
    intro hconst
    obtain ⟨ρ, hρ, hρ_eq⟩ := Metric.eventually_nhds_iff.1 hconst
    set z₁ : ℂ := ((-y : ℝ) : ℂ) + (min (ρ / 2) (r₀ / 2) : ℝ) * I
    have hmpos : 0 < min (ρ / 2) (r₀ / 2) := lt_min (half_pos hρ) (half_pos hr₀)
    have hz₁H : z₁ ∈ H := by show 0 < z₁.im; simp [z₁, hmpos]
    have hz₁B : z₁ ∈ ball ((-y : ℝ) : ℂ) r₀ := by
      rw [mem_ball, dist_eq_norm]
      simp only [z₁, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hmpos.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hr₀)
    have hz₁ρ : dist z₁ ((-y : ℝ) : ℂ) < ρ := by
      rw [dist_eq_norm]
      simp only [z₁, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hmpos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hρ)
    have hGz₁ : G z₁ = fwdMap W T z₁ := by
      rw [hGeq ⟨show 0 ≤ z₁.im from hz₁H.le, hz₁B⟩, hgeqH z₁ ⟨hz₁H, hz₁B⟩]
    have him1 : 0 < (G z₁).im := by
      rw [hGz₁]
      exact QuantumZipper.FwdHolo.mapsTo_fwdMap hW hT ⟨hz₁H, hsub_off z₁ ⟨hz₁H, hz₁B⟩⟩
    have heq := hρ_eq hz₁ρ
    rw [hGy] at heq
    rw [heq] at him1
    simp at him1
  have hopen := hGan.eventually_constant_or_nhds_le_map_nhds.resolve_left hnot_const
  have hlim_inv : Tendsto (fwdMapInv W T) (𝓝[H] (t : ℂ)) (𝓝 ((-y : ℝ) : ℂ)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set ε' := min ε r₀
    have hε' : 0 < ε' := lt_min hε hr₀
    have hmem_nhds : G '' ball ((-y : ℝ) : ℂ) ε' ∈ 𝓝 (t : ℂ) := by
      rw [← hGy]
      have h1 : ball ((-y : ℝ) : ℂ) ε' ∈ 𝓝 ((-y : ℝ) : ℂ) := ball_mem_nhds _ hε'
      have h2 := hopen (Filter.image_mem_map h1)
      exact h2
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.1 hmem_nhds
    refine ⟨ρ, hρ, fun w hwH hwd => ?_⟩
    obtain ⟨z, hzB', rfl⟩ := hρ_sub (Metric.mem_ball.2 hwd)
    have hzB : z ∈ ball ((-y : ℝ) : ℂ) r₀ := Metric.ball_subset_ball (min_le_right _ _) hzB'
    have hzH : z ∈ H := by
      by_contra hnot
      have hle : z.im ≤ 0 := not_lt.1 hnot
      rcases hle.lt_or_eq with hneg | hzero
      · have hczH : conj z ∈ H := by show 0 < (conj z).im; simp; linarith
        have hczB : conj z ∈ ball ((-y : ℝ) : ℂ) r₀ := QuantumZipper.CA.conj_mem_ball_ofReal hzB
        have hGcz : G (conj z) = fwdMap W T (conj z) := by
          rw [hGeq ⟨show 0 ≤ (conj z).im from hczH.le, hczB⟩, hgeqH _ ⟨hczH, hczB⟩]
        have hpos : 0 < (G (conj z)).im := by
          rw [hGcz]; exact QuantumZipper.FwdHolo.mapsTo_fwdMap hW hT ⟨hczH, hsub_off _ ⟨hczH, hczB⟩⟩
        have h1 := hGconj z hzB
        have h2 : (G z).im = -(G (conj z)).im := by
          have := congrArg Complex.im h1; simp at this; linarith
        have h3 : 0 < (G z).im := hwH
        linarith
      · have h1 : (G z).im = 0 := by
          rw [hGeq ⟨by simp [Hbar, hzero], hzB⟩]; exact hreal z hzB hzero
        have h3 : 0 < (G z).im := hwH
        linarith
    have hGz : G z = fwdMap W T z := by
      rw [hGeq ⟨show 0 ≤ z.im from hzH.le, hzB⟩, hgeqH z ⟨hzH, hzB⟩]
    rw [hGz, QuantumZipper.RS.fwdMapInv_fwdMap hW hW0 hT ⟨hzH, hsub_off z ⟨hzH, hzB⟩⟩]
    exact (mem_ball.1 hzB').trans_le (min_le_left _ _)
  rw [Complex.ofReal_neg] at hlim_inv
  exact ⟨y, hy0, hyA, hyR,
    extendFrom_eq (by show (t : ℂ) ∈ closure QuantumZipper.H; rw [Car.closure_H_eq_Hbar]; simp [Hbar]) hlim_inv⟩

/-! ### Section 3: Curve reparametrization, `Stage` construction, and `Given` from `condExpKernel` -/

/-- Two `RawCurve`s related by an order-isomorphism of `unitInterval` represent the same `Curve`. -/
private theorem ofRaw_eq_of_orderIso {p q : RawCurve} (e : unitInterval ≃o unitInterval)
    (h : ∀ u : unitInterval, p u = q (e u)) : Curve.ofRaw p = Curve.ofRaw q := by
  refine Quot.sound ?_
  show matchCost p q = 0
  have hmem : (0 : ℝ) ∈ {r | ∃ e' : unitInterval ≃o unitInterval,
      r = sSup (range fun u => sdist (p u) (q (e' u)))} := by
    refine ⟨e, ?_⟩
    have heq : (range fun u => sdist (p u) (q (e u))) = {0} := by
      ext x; simp only [mem_range, mem_singleton_iff]
      exact ⟨fun ⟨u, hu⟩ => by rw [← hu, h u, N1_2.sdist_self], fun hx => ⟨0, by rw [h 0, N1_2.sdist_self, hx]⟩⟩
    rw [heq, csSup_singleton]
  have hnn : ∀ r ∈ {r | ∃ e' : unitInterval ≃o unitInterval,
      r = sSup (range fun u => sdist (p u) (q (e' u)))}, 0 ≤ r := by
    rintro r ⟨e', rfl⟩
    exact (N1_2.sdist_nonneg (p 0) (q (e' 0))).trans
      (le_csSup ⟨Real.pi, by rintro _ ⟨u, rfl⟩; exact N1_2.sdist_le_pi _ _⟩ ⟨0, rfl⟩)
  exact le_antisymm (csInf_le ⟨0, hnn⟩ hmem) (le_csInf ⟨0, hmem⟩ hnn)

/-- For a driven curve `γ` with `capLife γ = ⊤`, `γ 0 = 0`, `γ((0, ∞)) ⊆ ℍ`, and `γ(t) → ∞`,
its capacity reparametrization `capTrace γ` represents the exact same unparametrized `Curve` as `γ`. -/
theorem completedTrace_capTrace_eq {γ : ℝ → ℂ} (hγ : IsDrivenCurve γ) (hL : capLife γ = ⊤)
    (h0 : γ 0 = 0) (htr : Tendsto (pt ∘ fun t : ℝ≥0 => γ t) atTop (𝓝 pole)) :
    completedTrace (capTrace γ) ⊤ = completedTrace (fun t : ℝ≥0 => γ t) ⊤ := by
  have hc_γ : Continuous (fun t : ℝ≥0 => γ t) :=
    hγ.continuousOn.comp_continuous continuous_subtype_val (fun t => t.coe_nonneg)
  have hc_ct : Continuous (capTrace γ) := continuous_iff_continuousAt.2 fun s =>
    hγ.continuousAt_capTrace (by rw [hL]; exact ENNReal.coe_lt_top)
  have htr_ct : Tendsto (pt ∘ capTrace γ) atTop (𝓝 pole) := by
    have hinv := R7Aux131.tendsto_capInv_of_capLife_eq_top hγ hL
    have heq : (pt ∘ capTrace γ) = (pt ∘ fun t : ℝ≥0 => γ t) ∘ fun t : ℝ≥0 => (capInv γ t).toNNReal := by
      funext t
      simp only [Function.comp_apply, capTrace, Real.coe_toNNReal _ (capInv_nonneg γ t)]
    rw [heq]
    exact htr.comp (tendsto_real_toNNReal_atTop.comp hinv)
  have hreg1 : N5_2.Regular (capTrace γ) ⊤ := ⟨hc_ct.continuousOn, fun _ => htr_ct⟩
  have hreg2 : N5_2.Regular (fun t : ℝ≥0 => γ t) ⊤ := ⟨hc_γ.continuousOn, fun _ => htr⟩
  let p : RawCurve := ⟨fun u => N5_2.ctFun (capTrace γ) ⊤ u,
    (N5_2.continuousOn_ctFun hreg1).comp_continuous continuous_subtype_val Subtype.prop⟩
  let q : RawCurve := ⟨fun u => N5_2.ctFun (fun t : ℝ≥0 => γ t) ⊤ u,
    (N5_2.continuousOn_ctFun hreg2).comp_continuous continuous_subtype_val Subtype.prop⟩
  have hp : completedTrace (capTrace γ) ⊤ = Curve.ofRaw p := by
    rw [N5_2.completedTrace_eq]; exact N1_2.ofFun_eq_ofRaw fun _ => rfl
  have hq : completedTrace (fun t : ℝ≥0 => γ t) ⊤ = Curve.ofRaw q := by
    rw [N5_2.completedTrace_eq]; exact N1_2.ofFun_eq_ofRaw fun _ => rfl
  -- Order-isomorphism `e : I ≃o I` sending `u < 1` to `capInv γ (u / (1 - u)) / (1 + capInv γ (u / (1 - u)))`
  let f : unitInterval → unitInterval := fun u =>
    if (u : ℝ) < 1 then
      let t := capInv γ ((u : ℝ) / (1 - (u : ℝ)))
      ⟨t / (1 + t), div_nonneg (capInv_nonneg γ _) (by linarith [capInv_nonneg γ ((u : ℝ) / (1 - (u : ℝ)))]),
        (div_le_one (by linarith [capInv_nonneg γ ((u : ℝ) / (1 - (u : ℝ)))])).2 (by linarith)⟩
    else 1
  have hcapInv_strict : StrictMonoOn (capInv γ) (Ici 0) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    have hs₁' : ENNReal.ofReal s₁ < capLife γ := by rw [hL]; exact ENNReal.ofReal_lt_top
    have hs₂' : ENNReal.ofReal s₂ < capLife γ := by rw [hL]; exact ENNReal.ofReal_lt_top
    obtain ⟨h01, he1⟩ := hγ.capInv_spec hs₁ hs₁'
    obtain ⟨h02, he2⟩ := hγ.capInv_spec hs₂ hs₂'
    by_contra hge
    have hle : capInv γ s₂ ≤ capInv γ s₁ := not_lt.1 hge
    rcases hle.lt_or_eq with hlt' | heq'
    · have := hγ.strictMonoOn_capClock h02 h01 hlt'
      linarith
    · rw [heq'] at he2; linarith
  have hratio_strict : ∀ {a b : ℝ}, 0 ≤ a → a < b → a / (1 + a) < b / (1 + b) := by
    intro a b ha hab
    have h1 : 0 < 1 + a := by linarith
    have h2 : 0 < 1 + b := by linarith
    rw [div_lt_div_iff₀ h1 h2]; nlinarith
  have hf_strict : StrictMono f := by
    intro u v huv
    have huv' : (u : ℝ) < (v : ℝ) := huv
    have hu1 : (u : ℝ) < 1 := huv'.trans_le v.2.2
    by_cases hv1 : (v : ℝ) < 1
    · show (f u : ℝ) < (f v : ℝ)
      simp only [f, hu1, hv1, ↓reduceIte]
      have hru : 0 ≤ (u : ℝ) / (1 - (u : ℝ)) := div_nonneg u.2.1 (sub_pos.2 hu1).le
      have hrv : 0 ≤ (v : ℝ) / (1 - (v : ℝ)) := div_nonneg v.2.1 (sub_pos.2 hv1).le
      have hrlt : (u : ℝ) / (1 - (u : ℝ)) < (v : ℝ) / (1 - (v : ℝ)) := by
        rw [div_lt_div_iff₀ (sub_pos.2 hu1) (sub_pos.2 hv1)]; nlinarith
      exact hratio_strict (capInv_nonneg γ _) (hcapInv_strict hru hrv hrlt)
    · show (f u : ℝ) < (f v : ℝ)
      simp only [f, hu1, hv1, ↓reduceIte, Set.Icc.coe_one]
      have ht := capInv_nonneg γ ((u : ℝ) / (1 - (u : ℝ)))
      rw [div_lt_one (by linarith)]; linarith
  have hf_surj : Function.Surjective f := by
    intro w
    by_cases hw1 : (w : ℝ) < 1
    · set t : ℝ := (w : ℝ) / (1 - (w : ℝ))
      have ht0 : 0 ≤ t := div_nonneg w.2.1 (sub_pos.2 hw1).le
      set s : ℝ := capClock γ t
      have hs0 : 0 ≤ s := hγ.capClock_nonneg ht0
      set u : unitInterval := ⟨s / (1 + s), div_nonneg hs0 (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩
      have hu1 : (u : ℝ) < 1 := by
        show s / (1 + s) < 1; rw [div_lt_one (by linarith)]; linarith
      have hur : (u : ℝ) / (1 - (u : ℝ)) = s := by
        show (s / (1 + s)) / (1 - s / (1 + s)) = s
        have h1 : (1 + s : ℝ) ≠ 0 := by linarith
        field_simp [h1]; ring
      refine ⟨u, Subtype.ext ?_⟩
      show (f u : ℝ) = (w : ℝ)
      simp only [f, hu1, ↓reduceIte, hur]
      rw [show capInv γ s = t from hγ.capInv_eq ht0]
      have hdw : (1 - (w : ℝ)) ≠ 0 := (sub_pos.2 hw1).ne'
      simp only [t]; field_simp [hdw]; ring
    · refine ⟨1, Subtype.ext ?_⟩
      have hw_eq : (w : ℝ) = 1 := le_antisymm w.2.2 (not_lt.1 hw1)
      simp only [f, hw_eq, Set.Icc.coe_one, lt_self_iff_false, ↓reduceIte]
  let e : unitInterval ≃o unitInterval := StrictMono.orderIsoOfSurjective f hf_strict hf_surj
  rw [hp, hq]
  refine ofRaw_eq_of_orderIso e fun u => ?_
  show N5_2.ctFun (capTrace γ) ⊤ u = N5_2.ctFun (fun t : ℝ≥0 => γ t) ⊤ (e u)
  by_cases hu1 : (u : ℝ) < 1
  · have heu : (e u : ℝ) = capInv γ ((u : ℝ) / (1 - (u : ℝ))) / (1 + capInv γ ((u : ℝ) / (1 - (u : ℝ)))) := by
      show (f u : ℝ) = _; simp only [f, hu1, ↓reduceIte]
    have ht0 : 0 ≤ capInv γ ((u : ℝ) / (1 - (u : ℝ))) := capInv_nonneg γ _
    have heu1 : (e u : ℝ) < 1 := by rw [heu, div_lt_one (by linarith)]; linarith
    have her : (e u : ℝ) / (1 - (e u : ℝ)) = capInv γ ((u : ℝ) / (1 - (u : ℝ))) := by
      rw [heu]
      have h1 : 1 + capInv γ ((u : ℝ) / (1 - (u : ℝ))) ≠ 0 := by linarith
      field_simp [h1]; ring
    have hur0 : 0 ≤ (u : ℝ) / (1 - (u : ℝ)) := div_nonneg u.2.1 (sub_pos.2 hu1).le
    simp only [N5_2.ctFun, hu1, heu1, ↓reduceIte, min_eq_right le_top, ENNReal.toNNReal_coe,
      capTrace, her, Real.coe_toNNReal _ hur0, Real.coe_toNNReal _ ht0]
  · have hu_eq : (u : ℝ) = 1 := le_antisymm u.2.2 (not_lt.1 hu1)
    have heu : (e u : ℝ) = 1 := by
      show (f u : ℝ) = 1; simp only [f, hu1, ↓reduceIte, Set.Icc.coe_one]
    simp [N5_2.ctFun, hu_eq, heu]

/-- On `G = {ω | capLife (γ ω) = ⊤}`, `ω ↦ capInv (γ ω) t` is measurable for every `t : ℝ≥0`. -/
theorem measurable_capInv_on {Ω : Type} [MeasurableSpace Ω] {γ : Ω → ℝ → ℂ}
    (hγ : ∀ ω, IsDrivenCurve (γ ω)) (hγm : ∀ u : ℝ, 0 ≤ u → Measurable fun ω => γ ω u)
    {G : Set Ω} (hlife : ∀ ω : G, capLife (γ ω) = ⊤) (t : ℝ≥0) :
    Measurable fun ω : G => capInv (γ ω) t := by
  refine measurable_of_Iic fun u => ?_
  by_cases hu : u < 0
  · have hemp : (fun ω : G => capInv (γ ω) t) ⁻¹' Iic u = ∅ := by
      ext ω; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hu.trans_le (capInv_nonneg _ _)
    rw [hemp]; exact MeasurableSet.empty
  · have hu0 : 0 ≤ u := not_lt.1 hu
    have heq : (fun ω : G => capInv (γ ω) t) ⁻¹' Iic u =
        {ω : G | (t : ℝ) ≤ capClock (γ ω) u} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_setOf_eq]
      have htop : ENNReal.ofReal (t : ℝ) < capLife (γ ω) := by
        rw [hlife ω]; exact ENNReal.ofReal_lt_top
      obtain ⟨h0, hspec⟩ := (hγ ω).capInv_spec t.coe_nonneg htop
      constructor
      · intro hle
        rcases hle.lt_or_eq with hlt | heq'
        · exact hspec.symm.trans_le ((hγ ω).strictMonoOn_capClock h0 hu0 hlt).le
        · rw [← heq', hspec]
      · intro hle
        by_contra hgt
        have hlt := (hγ ω).strictMonoOn_capClock hu0 h0 (not_le.1 hgt)
        rw [hspec] at hlt; linarith
    rw [heq]
    have hcm : Measurable fun ω : G => capClock (γ ω) u :=
      (PocketMeas.measurable_capClock hγ hγm hu0).comp measurable_subtype_coe
    exact measurableSet_le measurable_const hcm

/-- On `G = {ω | capLife (γ ω) = ⊤}`, `ω ↦ capTrace (γ ω)` is measurable into `ℝ≥0 → ℂ`. -/
theorem measurable_capTrace_on {Ω : Type} [MeasurableSpace Ω] {γ : Ω → ℝ → ℂ}
    (hγ : ∀ ω, IsDrivenCurve (γ ω)) (hγ0 : ∀ ω, γ ω 0 = 0)
    (hγneg : ∀ ω u, u ≤ 0 → γ ω u = 0)
    (hγm : ∀ u : ℝ, 0 ≤ u → Measurable fun ω => γ ω u)
    {G : Set Ω} (hlife : ∀ ω : G, capLife (γ ω) = ⊤) :
    Measurable fun ω : G => capTrace (γ ω) := by
  refine measurable_pi_iff.2 fun t => ?_
  have hc : ∀ ω : G, Continuous (γ ω) := fun ω => by
    have h1 : ContinuousOn (γ ω) (Ici 0) := (hγ ω).continuousOn
    have h2 : ContinuousOn (γ ω) (Iic 0) := continuousOn_const.congr fun u hu => hγneg ω u hu
    rw [continuous_iff_continuousAt]
    intro u
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · exact h2.continuousAt (Iic_mem_nhds hlt)
    · rw [continuousAt_iff_continuous_left'_right']
      exact ⟨(h2 0 (mem_Iic.2 le_rfl)).mono Iio_subset_Iic_self,
        (h1 0 (mem_Ici.2 le_rfl)).mono Ioi_subset_Ici_self⟩
    · exact h1.continuousAt (Ici_mem_nhds hgt)
  have hm : ∀ u : ℝ, Measurable fun ω : G => γ ω u := fun u => by
    by_cases hu : 0 ≤ u
    · exact (hγm u hu).comp measurable_subtype_coe
    · have : (fun ω : G => γ ω u) = fun _ => 0 := funext fun ω => hγneg ω u (not_le.1 hu).le
      rw [this]; exact measurable_const
  have hjoint : Measurable (fun p : G × ℝ => γ p.1 p.2) :=
    (measurable_uncurry_of_continuous_of_measurable (u := fun u (ω : G) => γ ω u) hc hm).comp
      measurable_swap
  exact hjoint.comp (measurable_id.prodMk (measurable_capInv_on hγ hγm hlife t))

/-- From an `IsIntegratedSLEEvolution` for `w` under a probability measure `μ₀` on `G` whose driver
`W'` agrees `μ₀`-a.e. with `segDriver (γ ω)`, the pushforward of `μ₀` by
`ω ↦ completedTrace (fun t : ℝ≥0 => γ ω t) ⊤` equals `chordal 2 w`. -/
theorem chordal_eq_map_completedTrace_of_evol {Ω : Type} [MeasurableSpace Ω]
    {G : Set Ω} {γ : Ω → ℝ → ℂ}
    (hγ : ∀ ω, IsDrivenCurve (γ ω))
    (hγ0 : ∀ ω, γ ω 0 = 0)
    (hγneg : ∀ ω u, u ≤ 0 → γ ω u = 0)
    (hγH : ∀ ω u, 0 < u → γ ω u ∈ H)
    (hγtr : ∀ ω, Tendsto (pt ∘ fun t : ℝ≥0 => γ ω t) atTop (𝓝 pole))
    (hγm : ∀ u : ℝ, 0 ≤ u → Measurable fun ω => γ ω u)
    (hlife : ∀ ω : G, capLife (γ ω) = ⊤)
    {w : Word} (hw : w.ordered)
    {μ₀ : Measure G} [IsProbabilityMeasure μ₀]
    {𝓖 : Filtration ℝ≥0 (inferInstance : MeasurableSpace G)}
    {W' : ℝ≥0 → G → ℝ} {VL' : Fin w.left.length → ℝ≥0 → G → ℝ}
    {VR' : Fin w.right.length → ℝ≥0 → G → ℝ} {B' : ℝ≥0 → G → ℝ}
    (hE : InteractingSLE.IsIntegratedSLEEvolution 2 w.xL w.xR w.ρL w.ρR μ₀ 𝓖 W' VL' VR' B' (fun _ => ⊤))
    (hWeq : ∀ᵐ ω ∂μ₀, ∀ t : ℝ≥0, W' t ω = segDriver (γ ω) t) :
    chordal 2 w = μ₀.map (fun ω : G => completedTrace (fun t : ℝ≥0 => γ ω t) ⊤) := by
  let Y : G → Stage := fun ω =>
    { toDrive := StageLaw.driveOf w W' VL' VR' (fun _ => ⊤) ω,
      η := capTrace (γ ω) }
  have hηm : Measurable (fun ω : G => capTrace (γ ω)) :=
    measurable_capTrace_on hγ hγ0 hγneg hγm hlife
  have hηc : ∀ ω : G, Continuous (capTrace (γ ω)) := fun ω => continuous_iff_continuousAt.2 fun s =>
    (hγ ω).continuousAt_capTrace (by rw [hlife ω]; exact ENNReal.coe_lt_top)
  have hYm : Measurable Y := by
    refine StageLaw.measurable_of_comap ?_
    have hdec : Measurable fun ω : G => decide (Continuous (capTrace (γ ω))) := by
      have : (fun ω : G => decide (Continuous (capTrace (γ ω)))) = fun _ => true :=
        funext fun ω => decide_eq_true (hηc ω)
      rw [this]; exact measurable_const
    exact (StageLaw.measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1).prodMk (hηm.prodMk hdec)
  obtain ⟨hEv, hfr⟩ := StageLaw.evolves_driveOf (by norm_num : (0 : ℝ) < 2) hE
  have hgood : ∀ᵐ ω ∂μ₀, StageLaw.Good 2 w (fun t => B' t ω) ⊤ (fun t => W' t ω)
      (fun i t => VL' i t ω) (fun j t => VR' j t ω) := by
    filter_upwards [hE.2.2.2.2, InteractingSLE.IsIntegratedSLEEvolution.ae_tendsto_threshold hE (by norm_num)]
      with ω hp hl
    exact StageLaw.mkDrive_good hp fun x hx hT => by
      obtain ⟨a, b, c, hh, -⟩ := hl x hx hT
      exact ⟨a, b, c, hh⟩
  have hgen : ∀ᵐ ω ∂μ₀, (Y ω).generated := by
    filter_upwards [hWeq, hgood] with ω hWω hgω
    have hgt0 : IsGeneratingTrace (segDriver (γ ω)) ⊤ (capTrace (γ ω)) :=
      R7Aux131.isGeneratingTrace_top_of_capLife_eq_top (hγ ω) (hlife ω)
    have hgt1 : IsGeneratingTrace (fun t => W' t ω) ⊤ (capTrace (γ ω)) :=
      InteractingSLE.Sec7.IsGeneratingTrace.congr_lt hgt0 fun t _ => hWω t
    have hgt2 : IsGeneratingTrace (Y ω).W ⊤ (capTrace (γ ω)) :=
      InteractingSLE.Sec7.IsGeneratingTrace.congr_lt hgt1 fun t ht => (hgω.2.2 t ht).1
    refine ⟨hgt2, fun t _ => ?_, fun t ht => absurd ht (not_le.2 ENNReal.coe_lt_top), fun _ => ?_⟩
    · have hinv0 : 0 ≤ capInv (γ ω) t := capInv_nonneg _ _
      rcases hinv0.eq_or_lt with h0 | hpos
      · show 0 ≤ (capTrace (γ ω) t).im
        simp [capTrace, ← h0, hγ0 ω]
      · exact (hγH ω _ hpos).le
    · have hinv := R7Aux131.tendsto_capInv_of_capLife_eq_top (hγ ω) (hlife ω)
      have heq : (pt ∘ capTrace (γ ω)) =
          (pt ∘ fun t : ℝ≥0 => γ ω t) ∘ fun t : ℝ≥0 => (capInv (γ ω) t).toNNReal := by
        funext t; simp [Function.comp_apply, capTrace, Real.coe_toNNReal _ (capInv_nonneg _ _)]
      rw [heq]
      exact (hγtr ω).comp (tendsto_real_toNNReal_atTop.comp hinv)
  have hR : Runs 2 w μ₀ Y := ⟨hYm, ⟨_, B', hEv⟩, hfr.and hgen⟩
  rw [N6_3.chordal_eq_raw (e := ⟨G, inferInstance, μ₀⟩) (by norm_num) hw hR]
  refine Measure.map_congr ?_
  filter_upwards [hgen] with ω hω
  have hgoodY : Y ω ∈ PathMeasurable.good := PathMeasurable.good_of_generated hω
  rw [← PathMeasurable.path_eq_raw hgoodY]
  have hpath_eq : (Y ω).path = completedTrace (capTrace (γ ω)) ⊤ := by
    rw [N5_2.completedTrace_eq]
    congr 1
  rw [hpath_eq, completedTrace_capTrace_eq (hγ ω) (hlife ω) (hγ0 ω) (hγtr ω)]

/-- Mapping `completedTrace (fun t => γ t) ⊤` by `q.chart ∘ dilation a` recovers `completedTrace η₂ ⊤`. -/
theorem completedTrace_pocket_map {η₁ η₂ : ℝ≥0 → ℂ}
    (hc₁ : Continuous η₁) (hc₂ : Continuous η₂)
    (htr₁ : Tendsto (pt ∘ η₁) atTop (𝓝 pole)) (htr₂ : Tendsto (pt ∘ η₂) atTop (𝓝 pole))
    (hinj₁ : Function.Injective η₁)
    (h0₁ : η₁ 0 = 0) (h0₂ : η₂ 0 = 0)
    (hH₁ : ∀ t : ℝ≥0, 0 < t → η₁ t ∈ H)
    (hin : ∀ t : ℝ≥0, 0 < t → η₂ t ∈ leftComponent (fun s : ℝ => η₁ s.toNNReal))
    {ψ_L : ℂ → ℂ} (hψ : IsLeftUniformizer (fun s : ℝ => η₁ s.toNNReal) ψ_L)
    {q : Pocket} (hq : q.ofChord (chordCurve (fun s : ℝ => η₁ s.toNNReal)))
    (hqs : q.side = .left) {a : ℝ} (ha : 0 < a)
    (heq : EqOn (fun w => q.chart (pt (a * w)))
      (fun w => pt (invFunOn ψ_L (leftComponent (fun s : ℝ => η₁ s.toNNReal)) w)) H) :
    let γ : ℝ → ℂ := fun t => if t ≤ 0 then 0 else ψ_L (η₂ t.toNNReal)
    (completedTrace (fun t : ℝ≥0 => γ t) ⊤).map (q.chart ∘ dilation a) = completedTrace η₂ ⊤ := by
  intro γ
  have hη₁ : IsSimpleChord (fun s : ℝ => η₁ s.toNNReal) :=
    isSimpleChord_of_nnreal hc₁ htr₁ hinj₁ h0₁ hH₁
  have htrγ : Tendsto (pt ∘ fun t : ℝ≥0 => γ t) atTop (𝓝 pole) := by
    have hinf2 : Tendsto (fun t : ℝ≥0 => ‖η₂ t‖) atTop atTop := by
      have h2 : Tendsto η₂ atTop (Filter.comap ((↑) : ℂ → OnePoint ℂ) (𝓝 (OnePoint.infty : OnePoint ℂ))) :=
        tendsto_comap_iff.2 htr₂
      rw [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact] at h2
      exact tendsto_norm_cocompact_atTop.comp h2
    have hlim_ψ : Tendsto (fun t : ℝ≥0 => ‖ψ_L (η₂ t)‖) atTop atTop := by
      refine tendsto_atTop_atTop.2 fun M => ?_
      have h1 : Tendsto (fun z => ‖ψ_L z‖) (cobounded ℂ ⊓ 𝓟 (leftComponent (fun s : ℝ => η₁ s.toNNReal))) atTop :=
        hψ.1.2.2.2
      have ht_inf : Tendsto η₂ atTop (cobounded ℂ ⊓ 𝓟 (leftComponent (fun s : ℝ => η₁ s.toNNReal))) :=
        tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 hinf2,
          tendsto_principal.2 (by
            filter_upwards [Filter.eventually_gt_atTop (0 : ℝ≥0)] with t ht
            exact hin t ht)⟩
      exact (tendsto_atTop_atTop.1 (h1.comp ht_inf)) M
    have hlim_γ : Tendsto (fun t : ℝ≥0 => ‖γ t‖) atTop atTop := by
      refine hlim_ψ.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ≥0)] with t ht
      simp [γ, not_le.2 (show (0 : ℝ) < t from ht)]
    have hcob : Tendsto (fun t : ℝ≥0 => γ t) atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact]; exact tendsto_norm_atTop_iff_cobounded.1 hlim_γ
    rw [← Filter.coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty] at hcob
    exact tendsto_comap_iff.1 hcob
  have hcγ : Continuous (fun t : ℝ≥0 => γ t) := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases (zero_le : (0 : ℝ≥0) ≤ t).eq_or_lt with rfl | ht
    · have hlim0 : Tendsto (fun s : ℝ≥0 => γ s) (𝓝 0) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨δ, hδ, hδ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.1 hψ.1.2.2.1 ε hε
        obtain ⟨σ, hσ, hσ_ball⟩ := Metric.eventually_nhds_iff.1 (Metric.tendsto_nhds.1 (hc₂.tendsto 0) δ hδ)
        refine Metric.eventually_nhds_iff.2 ⟨σ, hσ, fun s hs => ?_⟩
        rcases (zero_le : (0 : ℝ≥0) ≤ s).eq_or_lt with rfl | hspos
        · simp [γ, hε]
        · have hs' : ¬ (s : ℝ) ≤ 0 := not_le.2 hspos
          simp only [γ, hs', ↓reduceIte, Real.toNNReal_coe]
          exact hδ_ball (hin s hspos) (by rw [← h0₂]; exact hσ_ball hs)
      show Tendsto (fun s : ℝ≥0 => γ s) (𝓝 0) (𝓝 (γ 0))
      simpa [γ] using hlim0
    · have hc_at : ContinuousAt (fun s : ℝ≥0 => ψ_L (η₂ s)) t :=
        ((hψ.1.2.1.continuousOn.continuousAt
          ((isOpen_leftComponent hη₁).mem_nhds (hin t ht))).comp hc₂.continuousAt)
      refine hc_at.congr ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hs' : ¬ (s : ℝ) ≤ 0 := not_le.2 hs
      simp [γ, hs']
  have hregγ : N5_2.Regular (fun t : ℝ≥0 => γ t) ⊤ := ⟨hcγ.continuousOn, fun _ => htrγ⟩
  have hreg2 : N5_2.Regular η₂ ⊤ := ⟨hc₂.continuousOn, fun _ => htr₂⟩
  have hcl : (completedTrace (fun t : ℝ≥0 => γ t) ⊤).trace ⊆ closure half := by
    rintro z ⟨u, hu, rfl⟩
    have hct := N5_2.continuousOn_ctFun hregγ
    -- Directly via `N5_2.trace_completed` / `ofFun_eq`
    let p : RawCurve := ⟨fun v => N5_2.ctFun (fun t : ℝ≥0 => γ t) ⊤ v,
      hct.comp_continuous continuous_subtype_val Subtype.prop⟩
    have hp : completedTrace (fun t : ℝ≥0 => γ t) ⊤ = Curve.ofRaw p := by
      rw [N5_2.completedTrace_eq]; exact N1_2.ofFun_eq_ofRaw fun _ => rfl
    have htr_eq : (Curve.ofRaw p).trace = range p := N4_1.trace_ofRaw p
    have hmem : (completedTrace (fun t : ℝ≥0 => γ t) ⊤).run u ∈ range p := by
      rw [← htr_eq, ← hp]; exact ⟨u, hu, rfl⟩
    obtain ⟨v, hv⟩ := hmem
    rw [← hv]
    show N5_2.ctFun (fun t : ℝ≥0 => γ t) ⊤ v ∈ closure half
    by_cases hv1 : (v : ℝ) < 1
    · simp only [N5_2.ctFun, hv1, ↓reduceIte, min_eq_right le_top, ENNReal.toNNReal_coe]
      refine pt_mem_closure_half_iff.2 ?_
      set t := ((v : ℝ) / (1 - (v : ℝ))).toNNReal
      rcases (zero_le : (0 : ℝ≥0) ≤ t).eq_or_lt with ht0 | htpos
      · simp [γ, ← ht0]
      · simp only [γ, not_le.2 (show (0 : ℝ) < t from htpos), ↓reduceIte, Real.toNNReal_coe]
        exact (hψ.1.1.mapsTo (hin t htpos)).le
    · simp [N5_2.ctFun, hv1, N17_2Chart.pole_mem]
  have hqc : ContinuousOn (q.chart ∘ dilation a) (closure half) :=
    hq.2.2.2.2.1.1.1.2.comp (N17_2Rev.continuous_dilation ha).continuousOn (N15_6P.dil_closure ha)
  have hgch := good_chordCurve hη₁
  have hfl := N14_1.first_last hgch.1 hgch.2.1 hgch.2.2.1 hq (hqs ▸ hgch.2.2.2.2)
  have hq0 : q.chart (pt 0) = pt 0 := by
    have := hq.2.2.2.2.1.1.2.1; rwa [hfl.1, hgch.2.1] at this
  have hq1 : q.chart pole = pole := by
    have := hq.2.2.2.2.1.1.2.2; rwa [hfl.2, hgch.2.2.1] at this
  let p₁ : RawCurve := ⟨fun v => N5_2.ctFun (fun t : ℝ≥0 => γ t) ⊤ v,
    (N5_2.continuousOn_ctFun hregγ).comp_continuous continuous_subtype_val Subtype.prop⟩
  let p₂ : RawCurve := ⟨fun v => N5_2.ctFun η₂ ⊤ v,
    (N5_2.continuousOn_ctFun hreg2).comp_continuous continuous_subtype_val Subtype.prop⟩
  have hp₁ : completedTrace (fun t : ℝ≥0 => γ t) ⊤ = Curve.ofRaw p₁ := by
    rw [N5_2.completedTrace_eq]; exact N1_2.ofFun_eq_ofRaw fun _ => rfl
  have hp₂ : completedTrace η₂ ⊤ = Curve.ofRaw p₂ := by
    rw [N5_2.completedTrace_eq]; exact N1_2.ofFun_eq_ofRaw fun _ => rfl
  rw [hp₁, hp₂]
  have hp₁_cl : ∀ v : unitInterval, p₁ v ∈ closure half := fun v => by
    have htr_eq : (Curve.ofRaw p₁).trace = range p₁ := N4_1.trace_ofRaw p₁
    exact hcl (by rw [hp₁, htr_eq]; exact ⟨v, rfl⟩)
  have hmap_eq : (Curve.ofRaw p₁).map (q.chart ∘ dilation a) =
      Curve.ofRaw ⟨fun v => (q.chart ∘ dilation a) (p₁ v),
        hqc.comp_continuous p₁.continuous hp₁_cl⟩ :=
    N17_2Chart.map_ofRaw isClosed_closure.isCompact hp₁_cl hqc
  rw [hmap_eq]
  congr 1
  ext v
  show q.chart (dilation a (N5_2.ctFun (fun t : ℝ≥0 => γ t) ⊤ v)) = N5_2.ctFun η₂ ⊤ v
  by_cases hv1 : (v : ℝ) < 1
  · simp only [N5_2.ctFun, hv1, ↓reduceIte, min_eq_right le_top, ENNReal.toNNReal_coe]
    set t := ((v : ℝ) / (1 - (v : ℝ))).toNNReal
    rcases (zero_le : (0 : ℝ≥0) ≤ t).eq_or_lt with ht0 | htpos
    · rw [← ht0]
      simp only [γ, NNReal.coe_zero, le_refl, ↓reduceIte, h0₂]
      have hd0 : dilation a (pt 0) = pt 0 := by simp [dilation, atInfinity, pt]
      rw [hd0, hq0]
    · simp only [γ, not_le.2 (show (0 : ℝ) < t from htpos), ↓reduceIte, Real.toNNReal_coe]
      have hd : dilation a (pt (ψ_L (η₂ t))) = pt ((a : ℂ) * ψ_L (η₂ t)) := by
        simp [dilation, atInfinity, pt]
      have hqe : q.chart (pt ((a : ℂ) * ψ_L (η₂ t))) =
          pt (invFunOn ψ_L (leftComponent (fun s : ℝ => η₁ s.toNNReal)) (ψ_L (η₂ t))) :=
        heq (hψ.1.1.mapsTo (hin t htpos))
      rw [hd, hqe, hψ.1.1.invOn_invFunOn.1 (hin t htpos)]
  · simp only [N5_2.ctFun, hv1, ↓reduceIte]
    have hdp : dilation a pole = pole := by simp [dilation, atInfinity, pole]
    rw [hdp, hq1]

/-- Projecting a conditional law under `condExpKernel (condSub P G) (comap Subtype.val 𝓦)`
to a `Given P F H_cur K` statement whenever `F` is `𝓦`-measurable and `K` is `AEMeasurable`. -/
theorem given_of_condExpKernel_map_eq {Ω X Y : Type} {𝓦 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] (h𝓦 : 𝓦 ≤ mΩ)
    {G : Set Ω} (hGm : MeasurableSet G) (hPG : P G = 1) [StandardBorelSpace G]
    [IsProbabilityMeasure (condSub P G)]
    {F : Ω → X} (hF : Measurable[𝓦] F)
    {H_cur : Ω → Y} (hH : Measurable H_cur)
    {K : X → Measure Y} (hKm : AEMeasurable K (P.map F))
    (hKp : ∀ᵐ x ∂P.map F, IsProbabilityMeasure (K x))
    (hker : ∀ᵐ (ω₀ : G) ∂(condSub P G),
      (condExpKernel (condSub P G) (MeasurableSpace.comap (Subtype.val : G → Ω) 𝓦) ω₀).map
        (H_cur ∘ Subtype.val) = K (F ω₀)) :
    Given P F H_cur K := by
  have hFm : Measurable F := hF.mono h𝓦 le_rfl
  have hGc : P Gᶜ = 0 := (prob_compl_eq_zero_iff hGm).2 hPG
  have hPG_eq : condSub P G = P.comap Subtype.val := by
    ext s hs
    simp only [condSub, hPG, inv_one, one_smul]
  refine ⟨hFm.aemeasurable, hH.aemeasurable, hKm, hKp, fun A B hA hB => ?_⟩
  have h𝓦G_le : MeasurableSpace.comap (Subtype.val : G → Ω) 𝓦 ≤ Subtype.instMeasurableSpace :=
    MeasurableSpace.comap_mono h𝓦
  have hSA_m : MeasurableSet[MeasurableSpace.comap (Subtype.val : G → Ω) 𝓦] {ω : G | F ω ∈ A} :=
    ⟨F ⁻¹' A, hF hA, rfl⟩
  have hSB_m : MeasurableSet {ω : G | H_cur ω ∈ B} := (hH.comp measurable_subtype_coe) hB
  -- Relate `P {F ∈ A ∧ H_cur ∈ B}` to `condSub P G`
  have hLHS : P {ω | F ω ∈ A ∧ H_cur ω ∈ B} =
      (condSub P G) ({ω : G | F ω ∈ A} ∩ {ω : G | H_cur ω ∈ B}) := by
    rw [hPG_eq, Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht => hGm.subtype_image ht) _ ((h𝓦G_le _ hSA_m).inter hSB_m)]
    have heq : Subtype.val '' ({ω : G | F ω ∈ A} ∩ {ω : G | H_cur ω ∈ B}) =
        {ω | F ω ∈ A ∧ H_cur ω ∈ B} ∩ G := by
      ext ω; simp only [mem_image, mem_inter_iff, mem_setOf_eq]
      exact ⟨fun ⟨⟨a, haG⟩, ⟨h1, h2⟩, haeq⟩ => haeq ▸ ⟨⟨h1, h2⟩, haG⟩,
        fun ⟨⟨h1, h2⟩, haG⟩ => ⟨⟨ω, haG⟩, ⟨h1, h2⟩, rfl⟩⟩
    rw [heq, measure_inter_eq_of_compl_zero hGm hGc]
  -- Apply the defining set-lintegral property of `condExpKernel`
  have hcond : (condSub P G) ({ω : G | F ω ∈ A} ∩ {ω : G | H_cur ω ∈ B}) =
      ∫⁻ ω₀ in {ω : G | F ω ∈ A},
        (condExpKernel (condSub P G) (MeasurableSpace.comap (Subtype.val : G → Ω) 𝓦) ω₀)
          {ω : G | H_cur ω ∈ B} ∂(condSub P G) :=
    (setLIntegral_condExpKernel' h𝓦G_le hSA_m hSB_m).symm
  have hker_eval : ∫⁻ ω₀ in {ω : G | F ω ∈ A},
        (condExpKernel (condSub P G) (MeasurableSpace.comap (Subtype.val : G → Ω) 𝓦) ω₀)
          {ω : G | H_cur ω ∈ B} ∂(condSub P G) =
      ∫⁻ ω₀ in {ω : G | F ω ∈ A}, K (F ω₀) B ∂(condSub P G) := by
    refine setLIntegral_congr_fun_ae (h𝓦G_le _ hSA_m) ?_
    filter_upwards [hker] with ω₀ hω₀ _
    rw [← hω₀, Measure.map_apply (hH.comp measurable_subtype_coe) hB]
    rfl
  have hRHS : ∫⁻ ω₀ in {ω : G | F ω ∈ A}, K (F ω₀) B ∂(condSub P G) =
      ∫⁻ ω in F ⁻¹' A, K (F ω) B ∂P := by
    have hmap : (condSub P G).map Subtype.val = P := by
      ext s hs
      rw [Measure.map_apply measurable_subtype_coe hs, hPG_eq,
        Measure.comap_apply Subtype.val Subtype.val_injective (fun t ht => hGm.subtype_image ht) _
          (measurable_subtype_coe hs)]
      rw [Subtype.image_preimage_coe, inter_comm, measure_inter_eq_of_compl_zero hGm hGc]
    have hrest : ((condSub P G).restrict {ω : G | F ω ∈ A}).map Subtype.val = P.restrict (F ⁻¹' A) := by
      change ((condSub P G).restrict (Subtype.val ⁻¹' (F ⁻¹' A))).map Subtype.val = P.restrict (F ⁻¹' A)
      rw [← Measure.restrict_map measurable_subtype_coe (hFm hA), hmap]
    have hKB : AEMeasurable (fun ω => K (F ω) B) (P.restrict (F ⁻¹' A)) :=
      ((Measure.measurable_coe hB).comp_aemeasurable (hKm.comp_measurable hFm)).mono_measure
        Measure.restrict_le_self
    rw [← hrest] at hKB ⊢
    rw [lintegral_map' hKB measurable_subtype_coe.aemeasurable]
  rw [hLHS, hcond, hker_eval, hRHS]

/-! ### Section 4: Explicit Borel measurability of `shoreLaw` kernels for `w = Word.one .right x 1` -/

/-- Canonical real-time chord parametrization extracted measurably from `Curve.run`. -/
private def canonChord (R : Curve) (t : ℝ) : ℂ :=
  if t ≤ 0 then 0 else value (R.run (t / (1 + t)))

private theorem measurable_canonChord (t : ℝ) : Measurable fun R : Curve => canonChord R t := by
  by_cases ht : t ≤ 0
  · simp [canonChord, ht]
  · simp only [canonChord, ht, ↓reduceIte]
    exact N1_1.measurable_value.comp (N1_1.measurable_run _)

private theorem isSimpleChord_canonChord {R : Curve} (hR : N4_5I.Good R)
    (havL : Disjoint R.realTrace Side.left.ray) (havR : Disjoint R.realTrace Side.right.ray) :
    IsSimpleChord (canonChord R) ∧ chordCurve (canonChord R) = R := by
  have hR_open : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ z ∈ H, R.run u = pt z := by
    intro u hu
    have hcl : R.run u ∈ closure half := hR.2.2.2.1 ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩
    have hne_pole : R.run u ≠ pole := fun hp => by
      have := hR.1 ⟨hu.1.le, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ (hp.trans hR.2.2.1.symm)
      linarith [hu.2]
    rcases sph_eq_pole_or_pt (R.run u) with hp | ⟨z, hz'⟩
    · exact absurd hp hne_pole
    · have hzHbar : 0 ≤ z.im := pt_mem_closure_half_iff.1 (hz' ▸ hcl)
      rcases hzHbar.lt_or_eq with hzpos | hzim0
      · exact ⟨z, hzpos, hz'⟩
      · exfalso
        have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim0])
        rcases lt_trichotomy z.re 0 with hneg | hz0 | hpos
        · exact Set.disjoint_left.1 havL (show z.re ∈ R.realTrace from
            ⟨u, ⟨hu.1.le, hu.2.le⟩, by rw [hz', hzr]; rfl⟩) (by show 0 < -1 * z.re; linarith)
        · have h0 : R.run u = pt 0 := by rw [hz', hzr, hz0]; rfl
          have := hR.1 ⟨hu.1.le, hu.2.le⟩ ⟨le_rfl, zero_le_one⟩ (h0.trans hR.2.1.symm)
          linarith [hu.1]
        · exact Set.disjoint_left.1 havR (show z.re ∈ R.realTrace from
            ⟨u, ⟨hu.1.le, hu.2.le⟩, by rw [hz', hzr]; rfl⟩) (by show 0 < 1 * z.re; linarith)
  have hrun_cont : ContinuousOn R.run unitInterval := by
    rw [continuousOn_iff_continuous_restrict]
    exact R.rep.continuous.congr fun u => by simp [Curve.run, u.2]
  have hpt_eq : ∀ t : ℝ, 0 < t → pt (canonChord R t) = R.run (t / (1 + t)) := fun t ht => by
    have hu : t / (1 + t) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos ht (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    obtain ⟨z, _, hz⟩ := hR_open _ hu
    simp only [canonChord, not_le.2 ht, ↓reduceIte, hz]; rfl
  have hH : ∀ t : ℝ, 0 < t → canonChord R t ∈ H := fun t ht => by
    have hu : t / (1 + t) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos ht (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    obtain ⟨z, hzH, hz⟩ := hR_open _ hu
    simp only [canonChord, not_le.2 ht, ↓reduceIte, hz]
    exact hzH
  have hcont : ContinuousOn (canonChord R) (Ici 0) := by
    have hpt_cont : ContinuousOn (fun t : ℝ => pt (canonChord R t)) (Ici 0) := by
      have hratio : ContinuousOn (fun t : ℝ => t / (1 + t)) (Ici 0) :=
        continuousOn_id.div (continuousOn_const.add continuousOn_id) fun t ht => by
          have : (0 : ℝ) ≤ t := ht; linarith
      have hmaps : MapsTo (fun t : ℝ => t / (1 + t)) (Ici 0) unitInterval := fun t ht => by
        have ht0 : (0 : ℝ) ≤ t := ht
        exact ⟨div_nonneg ht0 (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
      refine (hrun_cont.comp hratio hmaps).congr fun t ht => ?_
      rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | htpos
      · simp [canonChord, hR.2.1]
      · exact hpt_eq t htpos
    intro t ht
    exact (OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff (f := canonChord R)).2 (hpt_cont t ht)
  have hinj : InjOn (canonChord R) (Ici 0) := by
    intro s hs t ht heq
    have h1 : R.run (s / (1 + s)) = R.run (t / (1 + t)) := by
      have hs0 : (0 : ℝ) ≤ s := hs
      have ht0 : (0 : ℝ) ≤ t := ht
      have hps : pt (canonChord R s) = R.run (s / (1 + s)) := by
        rcases hs0.eq_or_lt with rfl | hpos
        · simp [canonChord, hR.2.1]
        · exact hpt_eq s hpos
      have hpt : pt (canonChord R t) = R.run (t / (1 + t)) := by
        rcases ht0.eq_or_lt with rfl | hpos
        · simp [canonChord, hR.2.1]
        · exact hpt_eq t hpos
      rw [← hps, ← hpt, heq]
    have hsI : s / (1 + s) ∈ unitInterval :=
      ⟨div_nonneg hs (by linarith [show (0 : ℝ) ≤ s from hs]),
        (div_le_one (by linarith [show (0 : ℝ) ≤ s from hs])).2 (by linarith)⟩
    have htI : t / (1 + t) ∈ unitInterval :=
      ⟨div_nonneg ht (by linarith [show (0 : ℝ) ≤ t from ht]),
        (div_le_one (by linarith [show (0 : ℝ) ≤ t from ht])).2 (by linarith)⟩
    have h2 := hR.1 hsI htI h1
    have hd1 : (1 + s : ℝ) ≠ 0 := by linarith [show (0 : ℝ) ≤ s from hs]
    have hd2 : (1 + t : ℝ) ≠ 0 := by linarith [show (0 : ℝ) ≤ t from ht]
    rw [div_eq_div_iff hd1 hd2] at h2
    linarith
  have hinf : Tendsto (fun t : ℝ => ‖canonChord R t‖) atTop atTop := by
    have htr : Tendsto (fun t : ℝ => pt (canonChord R t)) atTop (𝓝 pole) := by
      have hrat : Tendsto (fun t : ℝ => t / (1 + t)) atTop (𝓝[unitInterval] 1) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h1 : Tendsto (fun t : ℝ => 1 - 1 / (1 + t)) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
              (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id))
          rw [sub_zero] at h1
          refine h1.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
          have h1t : (1 + t : ℝ) ≠ 0 := by linarith
          field_simp [h1t]; ring
        · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
          exact ⟨div_nonneg ht (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
      have hlim := (hrun_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp hrat
      rw [hR.2.2.1] at hlim
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      exact (hpt_eq t ht).symm
    have h2 : Tendsto (canonChord R) atTop (Filter.comap ((↑) : ℂ → OnePoint ℂ) (𝓝 (OnePoint.infty : OnePoint ℂ))) :=
      tendsto_comap_iff.2 htr
    rw [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact] at h2
    exact tendsto_norm_cocompact_atTop.comp h2
  have hsc : IsSimpleChord (canonChord R) := ⟨by simp [canonChord], hcont, hinj, hH, hinf⟩
  -- Show `chordCurve (canonChord R) = R`
  have hch_eq : chordCurve (canonChord R) = R := by
    have hreg := regular_of_isSimpleChord hsc
    let p : RawCurve := ⟨fun u => N5_2.ctFun (fun t : ℝ≥0 => canonChord R t) ⊤ u,
      (N5_2.continuousOn_ctFun hreg).comp_continuous continuous_subtype_val Subtype.prop⟩
    have hp : chordCurve (canonChord R) = Curve.ofRaw p := by
      rw [chordCurve, N5_2.completedTrace_eq]; exact N1_2.ofFun_eq_ofRaw fun _ => rfl
    have hR_eq : R = Curve.ofRaw R.rep := (N17_2Chart.ofRaw_rep R).symm
    rw [hp, hR_eq]
    congr 1; ext u
    show N5_2.ctFun (fun t : ℝ≥0 => canonChord R t) ⊤ u = R.rep u
    have hrun : R.rep u = R.run u := by simp [Curve.run, u.2]
    rw [hrun]
    by_cases hu1 : (u : ℝ) < 1
    · simp only [N5_2.ctFun, hu1, ↓reduceIte, min_eq_right le_top, ENNReal.toNNReal_coe]
      have hnn : 0 ≤ (u : ℝ) / (1 - (u : ℝ)) := div_nonneg u.2.1 (sub_pos.2 hu1).le
      rw [Real.coe_toNNReal _ hnn]
      rcases u.2.1.eq_or_lt with hu0 | hupos
      · simp [← hu0, canonChord, hR.2.1]
      · have hrpos : 0 < (u : ℝ) / (1 - (u : ℝ)) := div_pos hupos (sub_pos.2 hu1)
        rw [hpt_eq _ hrpos]
        congr 1
        have hd : (1 - (u : ℝ)) ≠ 0 := (sub_pos.2 hu1).ne'
        field_simp [hd]; ring
    · have hu_eq : (u : ℝ) = 1 := le_antisymm u.2.2 (not_lt.1 hu1)
      simp [N5_2.ctFun, hu_eq, hR.2.2.1]
  exact ⟨hsc, hch_eq⟩

/-- Generic measurable pushforward kernel from a fixed probability measure `μ` under a jointly
measurable family of `RawCurve` maps `(R, c) ↦ Φ R c`. -/
private theorem measurable_map_fixed {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure Y) [SFinite μ] {f : X → Y → Z}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun x => μ.map (f x) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have e : (fun x => μ.map (f x) B) =
      fun x => ∫⁻ y, B.indicator 1 (Function.uncurry f (x, y)) ∂μ := by
    funext x
    have hfx : Measurable (f x) := hf.comp measurable_prodMk_left
    rw [Measure.map_apply hfx hB, ← lintegral_indicator_one (hfx hB)]
    rfl
  rw [e]
  exact Measurable.lintegral_prod_right' ((measurable_one.indicator hB).comp hf)

/-- Pointwise measurability of the inverse of a measurable conformal bijection `ψ : Ω → C ω → ℍ`. -/
private theorem measurable_inv_of_measurable_fwd {Ω : Type*} [MeasurableSpace Ω]
    {C : Ω → Set ℂ} {ψ ψ_inv : Ω → ℂ → ℂ}
    (hCo : ∀ ω, IsOpen (C ω))
    (hCm : ∀ z, MeasurableSet {ω | z ∈ C ω})
    (hψm : ∀ z, Measurable ({ω | z ∈ C ω}.indicator fun ω => ψ ω z))
    (hψc : ∀ ω, ContinuousOn (ψ ω) (C ω))
    (hinv_c : ∀ ω, ContinuousOn (ψ_inv ω) H)
    (hinv_maps : ∀ ω, MapsTo (ψ_inv ω) H (C ω))
    (hinv_left : ∀ ω, LeftInvOn (ψ_inv ω) (ψ ω) (C ω))
    (hinv_right : ∀ ω, RightInvOn (ψ_inv ω) (ψ ω) H)
    {w : ℂ} (hw : w ∈ H) :
    Measurable fun ω => ψ_inv ω w := by
  let zq : ℚ × ℚ → ℂ := fun q => ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * I
  have hcb_m : ∀ (z₀ : ℂ) (r : ℝ), 0 < r → MeasurableSet {ω | ψ_inv ω w ∈ closedBall z₀ r} := by
    intro z₀ r hr
    have heq : {ω | ψ_inv ω w ∈ closedBall z₀ r} =
        ⋂ n : ℕ, ⋃ q : ℚ × ℚ,
          {_ω | zq q ∈ ball z₀ (r + 1 / ((n : ℝ) + 1))} ∩ {ω | zq q ∈ C ω} ∩
            {ω | dist (({ω' | zq q ∈ C ω'}.indicator fun ω' => ψ ω' (zq q)) ω) w < 1 / ((n : ℝ) + 1)} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff]
      constructor
      · intro hmem n
        have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hzC : ψ_inv ω w ∈ C ω := hinv_maps ω hw
        have hψz : ψ ω (ψ_inv ω w) = w := hinv_right ω hw
        obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.isOpen_iff.1 (hCo ω) (ψ_inv ω w) hzC
        obtain ⟨δ₂, hδ₂, hδ₂_ball⟩ := Metric.continuousAt_iff.1
          ((hψc ω).continuousAt ((hCo ω).mem_nhds hzC)) (1 / ((n : ℝ) + 1)) hn
        set δ := min (min δ₁ δ₂) (1 / ((n : ℝ) + 1))
        have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hn
        obtain ⟨p, hp⟩ := exists_rat_btwn (show (ψ_inv ω w).re - δ / 2 < (ψ_inv ω w).re + δ / 2 by linarith)
        obtain ⟨q', hq'⟩ := exists_rat_btwn (show (ψ_inv ω w).im - δ / 2 < (ψ_inv ω w).im + δ / 2 by linarith)
        have hdist_z : dist (zq (p, q')) (ψ_inv ω w) < δ := by
          rw [dist_eq_norm]
          have h1 : ‖zq (p, q') - ψ_inv ω w‖ ≤ |(zq (p, q') - ψ_inv ω w).re| + |(zq (p, q') - ψ_inv ω w).im| :=
            Complex.norm_le_abs_re_add_abs_im _
          have hre : |(zq (p, q') - ψ_inv ω w).re| < δ / 2 := by
            simp only [zq, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
              mul_one, sub_zero, add_zero]; rw [abs_lt]; constructor <;> linarith
          have him : |(zq (p, q') - ψ_inv ω w).im| < δ / 2 := by
            simp only [zq, sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero,
              add_zero, zero_add]; rw [abs_lt]; constructor <;> linarith
          linarith
        have hqC : zq (p, q') ∈ C ω := hδ₁_sub (hdist_z.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        refine ⟨(p, q'), ⟨?_, hqC⟩, ?_⟩
        · rw [mem_ball]
          have htri := dist_triangle (zq (p, q')) (ψ_inv ω w) z₀
          have hle1 : dist (ψ_inv ω w) z₀ ≤ r := mem_closedBall.1 hmem
          have hlt2 : dist (zq (p, q')) (ψ_inv ω w) < 1 / ((n : ℝ) + 1) :=
            hdist_z.trans_le (min_le_right _ _)
          linarith
        · rw [indicator_of_mem (show ω ∈ {ω' | zq (p, q') ∈ C ω'} from hqC), ← hψz]
          exact hδ₂_ball (hdist_z.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      · intro hall
        choose qn hqn using hall
        have hψ_lim : Tendsto (fun n => ψ ω (zq (qn n))) atTop (𝓝 w) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
          refine ⟨N, fun n hn => ?_⟩
          have hqC := (hqn n).1.2
          have hd := (hqn n).2
          rw [indicator_of_mem (show ω ∈ {ω' | zq (qn n) ∈ C ω'} from hqC)] at hd
          have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
            gcongr
          exact hd.trans_le hle |>.trans hN
        have hinv_at : ContinuousAt (ψ_inv ω) w := (hinv_c ω).continuousAt (isOpen_H.mem_nhds hw)
        have hzq_lim : Tendsto (fun n => zq (qn n)) atTop (𝓝 (ψ_inv ω w)) := by
          have h1 := hinv_at.tendsto.comp hψ_lim
          refine h1.congr fun n => ?_
          exact hinv_left ω (hqn n).1.2
        have hdist_lim : Tendsto (fun n => dist (zq (qn n)) z₀) atTop (𝓝 (dist (ψ_inv ω w) z₀)) :=
          (continuous_id.dist continuous_const).continuousAt.tendsto.comp hzq_lim
        have hr_lim : Tendsto (fun n : ℕ => r + 1 / ((n : ℝ) + 1)) atTop (𝓝 (r + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at hr_lim
        exact mem_closedBall.2 (le_of_tendsto_of_tendsto hdist_lim hr_lim
          (Eventually.of_forall fun n => (mem_ball.1 (hqn n).1.1).le))
    rw [heq]
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q =>
      ((MeasurableSet.const _).inter (hCm (zq q))).inter ?_
    exact measurableSet_lt ((hψm (zq q)).dist measurable_const) measurable_const
  -- Generate the Borel σ-algebra of `ℂ` from open sets, each a countable union of rational closed balls
  refine measurable_of_isOpen fun U hUo => ?_
  have hU_eq : U = ⋃ (q : ℚ × ℚ) (m : ℕ) (_ : closedBall (zq q) (1 / ((m : ℝ) + 1)) ⊆ U),
      closedBall (zq q) (1 / ((m : ℝ) + 1)) := by
    ext z
    simp only [mem_iUnion, exists_prop]
    constructor
    · intro hzU
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 hUo z hzU
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < δ / 3 by positivity)
      set r' := 1 / ((m : ℝ) + 1)
      have hr' : 0 < r' := by positivity
      obtain ⟨p, hp⟩ := exists_rat_btwn (show z.re - r' / 2 < z.re + r' / 2 by linarith)
      obtain ⟨q', hq'⟩ := exists_rat_btwn (show z.im - r' / 2 < z.im + r' / 2 by linarith)
      have hdz : dist z (zq (p, q')) < r' := by
        rw [dist_eq_norm]
        have h1 : ‖z - zq (p, q')‖ ≤ |(z - zq (p, q')).re| + |(z - zq (p, q')).im| :=
          Complex.norm_le_abs_re_add_abs_im _
        have hre : |(z - zq (p, q')).re| < r' / 2 := by
          simp only [zq, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_zero, add_zero]; rw [abs_lt]; constructor <;> linarith
        have him : |(z - zq (p, q')).im| < r' / 2 := by
          simp only [zq, sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero,
            add_zero, zero_add]; rw [abs_lt]; constructor <;> linarith
        linarith
      refine ⟨(p, q'), m, fun w hw => hδ_sub ?_, mem_closedBall.2 hdz.le⟩
      rw [mem_ball]
      have htri := dist_triangle w (zq (p, q')) z
      rw [dist_comm (zq (p, q')) z] at htri
      have hw1 : dist w (zq (p, q')) ≤ r' := mem_closedBall.1 hw
      linarith
    · rintro ⟨q, m, hsub, hmem⟩
      exact hsub hmem
  rw [hU_eq, preimage_iUnion]
  refine MeasurableSet.iUnion fun q => ?_
  rw [preimage_iUnion]
  refine MeasurableSet.iUnion fun m => ?_
  rw [preimage_iUnion]
  exact MeasurableSet.iUnion fun _ => hcb_m (zq q) (1 / ((m : ℝ) + 1)) (by positivity)

/-- Joint measurability of `(ω, w) ↦ if w ∈ H then ψ_inv ω w else 0` when `ψ_inv ω` is continuous
on `H` and measurable in `ω` at each fixed `w ∈ H`. -/
private theorem measurable_uncurry_on_H {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℂ → ℂ}
    (hc : ∀ ω, ContinuousOn (F ω) H) (hm : ∀ w ∈ H, Measurable fun ω => F ω w) :
    Measurable fun p : Ω × ℂ => if p.2 ∈ H then F p.1 p.2 else 0 := by
  let g : H → Ω → ℂ := fun w ω => F ω w
  have hgc : ∀ ω, Continuous fun w : H => g w ω := fun ω => (continuousOn_iff_continuous_restrict.1 (hc ω))
  have hgm : ∀ w : H, Measurable (g w) := fun w => hm w w.2
  have hjoint : Measurable (fun p : Ω × H => g p.2 p.1) :=
    (measurable_uncurry_of_continuous_of_measurable hgc hgm).comp measurable_swap
  let emb : Ω × ℂ → Ω × H := fun p =>
    (p.1, ⟨if p.2 ∈ H then p.2 else I, by
      split_ifs with h
      · exact h
      · show (0 : ℝ) < I.im; simp⟩)
  have hemb : Measurable emb :=
    measurable_fst.prodMk
      (Measurable.subtype_mk
        (Measurable.ite (measurable_snd isOpen_H.measurableSet) measurable_snd measurable_const))
  have heq : (fun p : Ω × ℂ => if p.2 ∈ H then F p.1 p.2 else 0) =
      fun p => if p.2 ∈ H then g (emb p).2 (emb p).1 else 0 := by
    funext p
    by_cases h : p.2 ∈ H <;> simp [emb, g, h]
  rw [heq]
  exact Measurable.ite (measurable_snd isOpen_H.measurableSet) (hjoint.comp hemb) measurable_const

/-- Guarded measurable curve transport: given measurable sets `SR, SC : Set Curve`, a jointly
measurable `F : Curve → ℂ → ℂ` such that for `R ∈ SR, c ∈ SC` the mapped curve
`u ↦ if u ≤ 0 then pt 0 else if 1 ≤ u then pole else pt (F R (value (c.run u)))` is continuous
on `unitInterval`, the guarded map `(R, c) ↦ Curve.ofRaw ...` is jointly measurable! -/
private theorem measurable_curve_transport_on {SR SC : Set Curve}
    (hSR : MeasurableSet SR) (hSC : MeasurableSet SC)
    {F : Curve → ℂ → ℂ} (hFm : Measurable (Function.uncurry F))
    (hcont : ∀ R ∈ SR, ∀ c ∈ SC,
      ContinuousOn (fun u : ℝ => if u ≤ 0 then pt 0 else if 1 ≤ u then pole
        else pt (F R (value (c.run u)))) unitInterval) :
    let Φ : Curve → Curve → Curve := fun R c =>
      if h : R ∈ SR ∧ c ∈ SC then
        Curve.ofRaw ⟨fun u => if (u : ℝ) ≤ 0 then pt 0 else if 1 ≤ (u : ℝ) then pole
          else pt (F R (value (c.run u))),
          (hcont R h.1 c h.2).comp_continuous continuous_subtype_val Subtype.prop⟩
      else Curve.const pole
    Measurable (Function.uncurry Φ) := by
  intro Φ
  let rawP : Curve × Curve → RawCurve := fun p =>
    if h : p.1 ∈ SR ∧ p.2 ∈ SC then
      ⟨fun u => if (u : ℝ) ≤ 0 then pt 0 else if 1 ≤ (u : ℝ) then pole
        else pt (F p.1 (value (p.2.run u))),
        (hcont p.1 h.1 p.2 h.2).comp_continuous continuous_subtype_val Subtype.prop⟩
    else ContinuousMap.const _ pole
  have hrawP_m : Measurable rawP := by
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    have heq : (fun p : Curve × Curve => rawP p u) =
        fun p => if p.1 ∈ SR ∧ p.2 ∈ SC then
          (if (u : ℝ) ≤ 0 then pt 0 else if 1 ≤ (u : ℝ) then pole
            else pt (F p.1 (value (p.2.run u)))) else pole := by
      funext p; by_cases h : p.1 ∈ SR ∧ p.2 ∈ SC <;> simp [rawP, h]
    rw [heq]
    refine Measurable.ite ((measurable_fst hSR).inter (measurable_snd hSC)) ?_ measurable_const
    by_cases h0 : (u : ℝ) ≤ 0
    · simp [h0]
    · by_cases h1 : 1 ≤ (u : ℝ)
      · simp [h0, h1]
      · simp only [h0, h1, ↓reduceIte]
        exact PathMeasurable.measurable_pt.comp
          (hFm.comp (measurable_fst.prodMk
            (N1_1.measurable_value.comp ((N1_1.measurable_run u).comp measurable_snd))))
  have heqΦ : Function.uncurry Φ = fun p => Curve.ofRaw (rawP p) := by
    funext p
    by_cases h : p.1 ∈ SR ∧ p.2 ∈ SC
    · simp [Function.uncurry, Φ, rawP, h]
    · simp only [Function.uncurry, Φ, rawP, h, ↓reduceDIte, Curve.const]
      exact N1_2.ofFun_eq_ofRaw fun _ => rfl
  rw [heqΦ]
  exact CurveBorel.continuous_ofRaw.measurable.comp hrawP_m

private theorem exists_measurable_good_subset {μ : Measure Curve}
    (hgood : ∀ᵐ R ∂μ, N4_5I.Good R ∧ Disjoint R.realTrace Side.left.ray ∧ Disjoint R.realTrace Side.right.ray) :
    ∃ SR : Set Curve, MeasurableSet SR ∧ (∀ᵐ R ∂μ, R ∈ SR) ∧
      ∀ R ∈ SR, N4_5I.Good R ∧ Disjoint R.realTrace Side.left.ray ∧ Disjoint R.realTrace Side.right.ray := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  refine ⟨Nᶜ, hNm.compl, by rw [ae_iff]; simpa using hN0, fun R hR => ?_⟩
  by_contra hnot
  exact hR (hNsub hnot)

/-- The canonical left-uniformizer inverse transport matches `c.map (q.chart ∘ dilation a)` for every
good ray-avoiding `R` and `c`. -/
private theorem curve_map_eq_canon_transport {R c : Curve}
    (hR : N4_5I.Good R) (havL : Disjoint R.realTrace Side.left.ray)
    (hc : N4_5I.Good c) (hcL : Disjoint c.realTrace Side.left.ray) (hcR : Disjoint c.realTrace Side.right.ray)
    {q : Pocket} (hq : q.ofChord R) (hqs : q.side = .left) {a : ℝ} (ha : 0 < a)
    {F : ℂ → ℂ} (heq : EqOn (fun w => q.chart (pt (a * w))) (fun w => pt (F w)) H) :
    ContinuousOn (fun u : ℝ => if u ≤ 0 then pt 0 else if 1 ≤ u then pole
      else pt (F (value (c.run u)))) unitInterval ∧
    ∀ hcont : ContinuousOn (fun u : ℝ => if u ≤ 0 then pt 0 else if 1 ≤ u then pole
      else pt (F (value (c.run u)))) unitInterval,
      c.map (q.chart ∘ dilation a) =
        Curve.ofRaw ⟨fun u => if (u : ℝ) ≤ 0 then pt 0 else if 1 ≤ (u : ℝ) then pole
          else pt (F (value (c.run u))), hcont.comp_continuous continuous_subtype_val Subtype.prop⟩ := by
  have hfl := N14_1.first_last hR.1 hR.2.1 hR.2.2.1 hq (hqs ▸ havL)
  have hq0 : q.chart (pt 0) = pt 0 := by have := hq.2.2.2.2.1.1.2.1; rwa [hfl.1, hR.2.1] at this
  have hq1 : q.chart pole = pole := by have := hq.2.2.2.2.1.1.2.2; rwa [hfl.2, hR.2.2.1] at this
  have hqc : ContinuousOn (q.chart ∘ dilation a) (closure half) :=
    hq.2.2.2.2.1.1.1.2.comp (N17_2Rev.continuous_dilation ha).continuousOn (N15_6P.dil_closure ha)
  have hc_open : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ w ∈ H, c.run u = pt w := by
    intro u hu
    have hcl := hc.2.2.2.1 ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩
    have hne : c.run u ≠ pole := fun hp => by
      have := hc.1 ⟨hu.1.le, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ (hp.trans hc.2.2.1.symm)
      linarith [hu.2]
    rcases sph_eq_pole_or_pt (c.run u) with hp | ⟨w, hw'⟩
    · exact absurd hp hne
    · rcases (pt_mem_closure_half_iff.1 (hw' ▸ hcl)).lt_or_eq with hwpos | hw0
      · exact ⟨w, hwpos, hw'⟩
      · exfalso
        have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simp [hw0])
        rcases lt_trichotomy w.re 0 with hneg | h0 | hpos
        · exact Set.disjoint_left.1 hcL ⟨u, ⟨hu.1.le, hu.2.le⟩, by rw [hw', hwr]; rfl⟩
            (by show 0 < -1 * w.re; linarith)
        · have h0' : c.run u = pt 0 := by rw [hw', hwr, h0]; rfl
          have := hc.1 ⟨hu.1.le, hu.2.le⟩ ⟨le_rfl, zero_le_one⟩ (h0'.trans hc.2.1.symm)
          linarith [hu.1]
        · exact Set.disjoint_left.1 hcR ⟨u, ⟨hu.1.le, hu.2.le⟩, by rw [hw', hwr]; rfl⟩
            (by show 0 < 1 * w.re; linarith)
  have hpoint : ∀ u ∈ unitInterval, (q.chart ∘ dilation a) (c.run u) =
      if u ≤ 0 then pt 0 else if 1 ≤ u then pole else pt (F (value (c.run u))) := by
    intro u hu
    rcases hu.1.eq_or_lt with hu0 | hupos
    · rw [← hu0]; simp only [le_refl, ↓reduceIte, Function.comp_apply, hc.2.1]
      have hd0 : dilation a (pt 0) = pt 0 := by simp [dilation, atInfinity, pt]
      rw [hd0, hq0]
    · rcases hu.2.eq_or_lt with hu1 | hult
      · rw [hu1]; simp only [not_le.2 zero_lt_one, le_refl, ↓reduceIte, Function.comp_apply, hc.2.2.1]
        have hdp : dilation a pole = pole := by simp [dilation, atInfinity, pole]
        rw [hdp, hq1]
      · simp only [not_le.2 hupos, not_le.2 hult, ↓reduceIte, Function.comp_apply]
        obtain ⟨w, hwH, hw⟩ := hc_open u ⟨hupos, hult⟩
        rw [hw]
        have hd : dilation a (pt w) = pt ((a : ℂ) * w) := by simp [dilation, atInfinity, pt]
        have hqe : q.chart (pt ((a : ℂ) * w)) = pt (F w) := heq hwH
        rw [hd, hqe]; rfl
  have hrun_cont : ContinuousOn c.run unitInterval := by
    rw [continuousOn_iff_continuous_restrict]
    exact c.rep.continuous.congr fun u => by simp [Curve.run, u.2]
  have hcont : ContinuousOn (fun u : ℝ => if u ≤ 0 then pt 0 else if 1 ≤ u then pole
      else pt (F (value (c.run u)))) unitInterval := by
    refine (hqc.comp hrun_cont fun u hu => hc.2.2.2.1 ⟨u, hu, rfl⟩).congr fun u hu => (hpoint u hu).symm
  refine ⟨hcont, fun hcont' => ?_⟩
  have hc_eq : c = Curve.ofRaw c.rep := (N17_2Chart.ofRaw_rep c).symm
  have hrep_cl : ∀ u : unitInterval, c.rep u ∈ closure half := fun u => by
    have : c.rep u = c.run u := by simp [Curve.run, u.2]
    rw [this]; exact hc.2.2.2.1 ⟨u, u.2, rfl⟩
  conv_lhs => rw [hc_eq]
  rw [N17_2Chart.map_ofRaw isClosed_closure.isCompact hrep_cl hqc]
  congr 1; ext u
  have : c.rep u = c.run u := by simp [Curve.run, u.2]
  show (q.chart ∘ dilation a) (c.rep u) = _
  rw [this, hpoint u u.2]
  rfl

/-- Direct-case identification of `shoreLaw 2 (.one .right x 1) (alongRay .left) R true false`
with `inChart (q.chart ∘ dilation a) (chordal 2 Word.bare)`. -/
theorem shoreLaw_left_eq_inChart_bare {x : ℝ} (hx : 0 < x) {R : Curve}
    (hR : N4_5I.Good R) (hav : Disjoint R.realTrace Side.left.ray)
    {q : Pocket} (hq : q.ofChord R) (hqs : q.side = .left) {a : ℝ} (ha : 0 < a) :
    shoreLaw 2 (.one .right x 1) (alongRay .left) R true false =
      inChart (q.chart ∘ dilation a) (chordal 2 Word.bare) := by
  set w := Word.one .right x 1
  obtain ⟨q₁, hq₁, hq₁s, hq₁0, hq₁1, a₁, ha₁, heq₁⟩ := N14_1.betweenChart_left hR hav
  have hdom_eq : onSphere q₁.dom = onSphere q.dom :=
    congrArg onSphere (N14_1.pocket_dom_unique hR hav hq₁ hq hq₁s hqs)
  have hfl := N14_1.first_last hR.1 hR.2.1 hR.2.2.1 hq (hqs ▸ hav)
  have hsc₁ := hq₁.2.2.2.2.1
  rw [hq₁0, hq₁1, hR.2.1, hR.2.2.1, hdom_eq] at hsc₁
  have hsc₂ := hq.2.2.2.2.1
  rw [hfl.1, hfl.2, hR.2.1, hR.2.2.1] at hsc₂
  have hpole : pole ∉ onSphere q.dom := by rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  obtain ⟨b, hb, hq₁q⟩ := N17_2Chart.stripChart_unique hpole hsc₁ hsc₂
  set g := betweenChart (alongRay .left) R
  have hg_eq : EqOn g (q.chart ∘ dilation (b * a₁)) (closure half) := fun z hz => by
    rw [heq₁ hz]
    show q₁.chart (dilation a₁ z) = q.chart (dilation (b * a₁) z)
    rw [hq₁q (N15_6P.dil_closure ha₁ hz)]
    show q.chart (dilation b (dilation a₁ z)) = q.chart (dilation (b * a₁) z)
    rw [dilation_comp_apply]
  have hW' : (⟨w.rechart g .left, []⟩ : Word) = Word.bare := rfl
  have hbare_ord : Word.bare.ordered := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hratio : 0 < (b * a₁) / a := div_pos (mul_pos hb ha₁) ha
  have hwdil_bare : N61_1.wdil ((b * a₁) / a) Word.bare = Word.bare := rfl
  have hqc : ContinuousOn (q.chart ∘ dilation a) (closure half) :=
    hq.2.2.2.2.1.1.1.2.comp (N17_2Rev.continuous_dilation ha).continuousOn (N15_6P.dil_closure ha)
  have hdc := N17_2Rev.continuous_dilation hratio
  show inChart g (chordal 2 (⟨w.rechart g .left, []⟩ : Word)) = _
  rw [hW', inChart, inChart]
  conv_rhs => rw [← hwdil_bare, N61_1.chordal_wdil' two_pos hbare_ord hratio]
  rw [AEMeasurable.map_map_of_aemeasurable ?_
      (N17_2Chart.continuous_mapCurve hdc).measurable.aemeasurable]
  · refine Measure.map_congr ?_
    filter_upwards [N3_2.ae_trace two_pos hbare_ord] with c hc
    show c.map g = (c.map (dilation ((b * a₁) / a))).map (q.chart ∘ dilation a)
    rw [N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hc
      hdc.continuousOn (N15_6P.dil_closure hratio) hqc]
    refine N17_2Chart.map_congr hc fun z hz => ?_
    rw [hg_eq hz]
    show q.chart (dilation (b * a₁) z) = q.chart (dilation a (dilation ((b * a₁) / a) z))
    rw [dilation_comp_apply, mul_div_cancel₀ _ ha.ne']
  · rw [← N61_1.chordal_wdil' two_pos hbare_ord hratio, hwdil_bare]
    exact N14_1.aemeasurable_map_chordal two_pos hbare_ord hqc

/-- Fallback vertical simple chord `t ↦ i t`. -/
private def vertChord (t : ℝ) : ℂ := if t ≤ 0 then 0 else (t : ℂ) * I

private theorem isSimpleChord_vertChord : IsSimpleChord vertChord := by
  refine ⟨by simp [vertChord], ?_, ?_,
    fun t ht => by show 0 < (vertChord t).im; simp [vertChord, not_le.2 ht, ht], ?_⟩
  · exact (continuous_ofReal.mul (continuous_const (y := I))).continuousOn.congr fun t ht => by
      rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | hpos
      · simp [vertChord]
      · simp [vertChord, not_le.2 hpos]
  · intro s hs t ht heq
    have h1 : (s : ℂ) * I = (t : ℂ) * I := by
      rcases (show (0 : ℝ) ≤ s from hs).eq_or_lt with rfl | hs' <;>
      rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | ht' <;>
      simpa [vertChord, not_le.2, *] using heq
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h1)
  · refine tendsto_atTop_atTop.2 fun M => ⟨max M 1, fun t ht => ?_⟩
    have hpos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans ht)
    simp only [vertChord, not_le.2 hpos, ↓reduceIte, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact (le_max_left M 1).trans ht

/-- `AEMeasurable` and a.e. probability of the direct left `shoreLaw` kernel. -/
theorem aemeasurable_shoreLaw_left {x : ℝ} (hx : 0 < x) {μ : Measure Curve}
    (hgood : ∀ᵐ R ∂μ, N4_5I.Good R ∧ Disjoint R.realTrace Side.left.ray ∧ Disjoint R.realTrace Side.right.ray) :
    AEMeasurable (fun R => shoreLaw 2 (.one .right x 1) (alongRay .left) R true false) μ ∧
    ∀ᵐ R ∂μ, IsProbabilityMeasure (shoreLaw 2 (.one .right x 1) (alongRay .left) R true false) := by
  obtain ⟨SR, hSRm, hSRae, hSRp⟩ := exists_measurable_good_subset hgood
  have hbare_ord : Word.bare.ordered := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hbare_leg : Word.bare.legal := ⟨hbare_ord, fun s r _ => by
    cases s <;> (show -2 < ∑ i : Fin 0, _; simp)⟩
  have hord2 : ordinary (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hCgood : ∀ᵐ c ∂chordal 2 Word.bare,
      N4_5I.Good c ∧ Disjoint c.realTrace Side.left.ray ∧ Disjoint c.realTrace Side.right.ray := by
    filter_upwards [N4_5I.C3a 2 Word.bare hord2 (N5_2.ready_of_legal hbare_leg) hbare_leg,
      N14_1.ae_avoid_full hord2 hbare_leg .left (fun _ _ => by show 0 ≤ ∑ i : Fin 0, _; simp),
      N14_1.ae_avoid_full hord2 hbare_leg .right (fun _ _ => by show 0 ≤ ∑ i : Fin 0, _; simp)]
      with c h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨SC, hSCm, hSCae, hSCp⟩ := exists_measurable_good_subset hCgood
  let η_g : Curve → ℝ → ℂ := fun R t => if R ∈ SR then canonChord R t else vertChord t
  have hη_g_sc : ∀ R, IsSimpleChord (η_g R) := fun R => by
    by_cases h : R ∈ SR
    · simp only [η_g, h, ↓reduceIte]
      exact (isSimpleChord_canonChord (hSRp R h).1 (hSRp R h).2.1 (hSRp R h).2.2).1
    · simp only [η_g, h, ↓reduceIte]; exact isSimpleChord_vertChord
  have hη_g_m : ∀ t : ℝ, 0 ≤ t → Measurable fun R : Curve => η_g R t := fun t _ =>
    Measurable.ite hSRm (measurable_canonChord t) measurable_const
  obtain ⟨ψ_can, c_can, hψ_u, hψ_c, hCm, hψm, hc_p, -⟩ :=
    exists_measurable_leftUniformizer (𝓦 := inferInstance) hη_g_sc hη_g_m
  let F : Curve → ℂ → ℂ := fun R w => if w ∈ H then (c_can R).2.1 w else 0
  have hF_inv_m : ∀ w ∈ H, Measurable fun R : Curve => (c_can R).2.1 w := fun w hw => by
    refine measurable_inv_of_measurable_fwd (fun R => isOpen_leftComponent (hη_g_sc R))
      hCm hψm (fun R => (hψ_c R).1.continuousOn)
      (fun R => (hc_p.1 R (mem_univ R)).1.1.continuousOn)
      (fun R z hz => by
        have hdom : ((c_can R).dom : Set ℂ) = leftComponent (η_g R) := (hc_p.1 R (mem_univ R)).2.1
        rw [← hdom]; exact (hc_p.1 R (mem_univ R)).1.inv_mem_dom hz)
      (fun R z hz => by
        have hdom : z ∈ (c_can R).dom := by
          have hd : ((c_can R).dom : Set ℂ) = leftComponent (η_g R) := (hc_p.1 R (mem_univ R)).2.1
          rw [← SetLike.mem_coe, hd]; exact hz
        rw [← (hc_p.1 R (mem_univ R)).2.2.1 hz]; exact (hc_p.1 R (mem_univ R)).1.inv_fwd hdom)
      (fun R z hz => by
        have hmem : (c_can R).2.1 z ∈ leftComponent (η_g R) := by
          have hdom : ((c_can R).dom : Set ℂ) = leftComponent (η_g R) := (hc_p.1 R (mem_univ R)).2.1
          rw [← hdom]; exact (hc_p.1 R (mem_univ R)).1.inv_mem_dom hz
        rw [← (hc_p.1 R (mem_univ R)).2.2.1 hmem]; exact (hc_p.1 R (mem_univ R)).1.2.2 _ hz)
      hw
  have hFm : Measurable (Function.uncurry F) :=
    measurable_uncurry_on_H (fun R => (hc_p.1 R (mem_univ R)).1.1.continuousOn) hF_inv_m
  have hFeq : ∀ R ∈ SR, ∀ w ∈ H, F R w = invFunOn (ψ_can R) (leftComponent (canonChord R)) w := by
    intro R hR w hw
    have hη_eq : η_g R = canonChord R := funext fun t => by simp [η_g, hR]
    simp only [F, hw, ↓reduceIte]
    have hmem : (c_can R).2.1 w ∈ leftComponent (η_g R) := by
      have hdom : ((c_can R).dom : Set ℂ) = leftComponent (η_g R) := (hc_p.1 R (mem_univ R)).2.1
      rw [← hdom]; exact (hc_p.1 R (mem_univ R)).1.inv_mem_dom hw
    have h1 : ψ_can R ((c_can R).2.1 w) = w := by
      rw [← (hc_p.1 R (mem_univ R)).2.2.1 hmem]; exact (hc_p.1 R (mem_univ R)).1.2.2 _ hw
    have h2 : invFunOn (ψ_can R) (leftComponent (η_g R)) w = (c_can R).2.1 w := by
      conv_lhs => rw [← h1]
      exact (hψ_c R).2.invOn_invFunOn.1 hmem
    rw [← h2, hη_eq]
  have hcont : ∀ R ∈ SR, ∀ c ∈ SC,
      ContinuousOn (fun u : ℝ => if u ≤ 0 then pt 0 else if 1 ≤ u then pole
        else pt (F R (value (c.run u)))) unitInterval := by
    intro R hR c hC
    have hη_eq : η_g R = canonChord R := funext fun t => by simp [η_g, hR]
    obtain ⟨q, φ, hq, hqs, -, hφ, a, ha, hqa⟩ :=
      exists_leftUniformizer_of_isSimpleChord (isSimpleChord_canonChord (hSRp R hR).1 (hSRp R hR).2.1 (hSRp R hR).2.2).1
    rw [(isSimpleChord_canonChord (hSRp R hR).1 (hSRp R hR).2.1 (hSRp R hR).2.2).2] at hq
    have hφ_eq : EqOn φ (ψ_can R) (leftComponent (canonChord R)) :=
      isLeftUniformizer_unique (isSimpleChord_canonChord (hSRp R hR).1 (hSRp R hR).2.1 (hSRp R hR).2.2).1
        hφ (hη_eq ▸ hψ_u R)
    have hinv_eq : EqOn (invFunOn φ (leftComponent (canonChord R)))
        (invFunOn (ψ_can R) (leftComponent (canonChord R))) H := fun w hw => by
      have hmem : invFunOn φ (leftComponent (canonChord R)) w ∈ leftComponent (canonChord R) :=
        (hφ.1.1.symm hφ.1.1.invOn_invFunOn.symm).mapsTo hw
      have h1 : ψ_can R (invFunOn φ (leftComponent (canonChord R)) w) = w := by
        rw [← hφ_eq hmem]; exact hφ.1.1.invOn_invFunOn.2 hw
      conv_rhs => rw [← h1]
      exact ((hη_eq ▸ hψ_c R).2.invOn_invFunOn.1 hmem).symm
    exact (curve_map_eq_canon_transport (hSRp R hR).1 (hSRp R hR).2.1 (hSCp c hC).1 (hSCp c hC).2.1 (hSCp c hC).2.2
      hq hqs ha (fun w hw => (hqa hw).trans (congrArg pt ((hinv_eq hw).trans (hFeq R hR w hw).symm)))).1
  let Φ : Curve → Curve → Curve := fun R c =>
    if h : R ∈ SR ∧ c ∈ SC then
      Curve.ofRaw ⟨fun u => if (u : ℝ) ≤ 0 then pt 0 else if 1 ≤ (u : ℝ) then pole
        else pt (F R (value (c.run u))),
        (hcont R h.1 c h.2).comp_continuous continuous_subtype_val Subtype.prop⟩
    else Curve.const pole
  have hΦm : Measurable (Function.uncurry Φ) := measurable_curve_transport_on hSRm hSCm hFm hcont
  haveI : IsProbabilityMeasure (chordal 2 Word.bare) := StageLaw.isProbabilityMeasure_chordal two_pos hbare_ord
  have hKm : Measurable fun R : Curve => (chordal 2 Word.bare).map (Φ R) :=
    measurable_map_fixed (chordal 2 Word.bare) hΦm
  have hae_eq : ∀ᵐ R ∂μ, (chordal 2 Word.bare).map (Φ R) =
      shoreLaw 2 (.one .right x 1) (alongRay .left) R true false := by
    filter_upwards [hSRae] with R hR
    have hη_eq : η_g R = canonChord R := funext fun t => by simp [η_g, hR]
    obtain ⟨q, φ, hq, hqs, -, hφ, a, ha, hqa⟩ :=
      exists_leftUniformizer_of_isSimpleChord (isSimpleChord_canonChord (hSRp R hR).1 (hSRp R hR).2.1 (hSRp R hR).2.2).1
    rw [(isSimpleChord_canonChord (hSRp R hR).1 (hSRp R hR).2.1 (hSRp R hR).2.2).2] at hq
    have hφ_eq : EqOn φ (ψ_can R) (leftComponent (canonChord R)) :=
      isLeftUniformizer_unique (isSimpleChord_canonChord (hSRp R hR).1 (hSRp R hR).2.1 (hSRp R hR).2.2).1
        hφ (hη_eq ▸ hψ_u R)
    have hinv_eq : EqOn (invFunOn φ (leftComponent (canonChord R)))
        (invFunOn (ψ_can R) (leftComponent (canonChord R))) H := fun w hw => by
      have hmem : invFunOn φ (leftComponent (canonChord R)) w ∈ leftComponent (canonChord R) :=
        (hφ.1.1.symm hφ.1.1.invOn_invFunOn.symm).mapsTo hw
      have h1 : ψ_can R (invFunOn φ (leftComponent (canonChord R)) w) = w := by
        rw [← hφ_eq hmem]; exact hφ.1.1.invOn_invFunOn.2 hw
      conv_rhs => rw [← h1]
      exact ((hη_eq ▸ hψ_c R).2.invOn_invFunOn.1 hmem).symm
    rw [shoreLaw_left_eq_inChart_bare hx (hSRp R hR).1 (hSRp R hR).2.1 hq hqs ha, inChart]
    refine Measure.map_congr ?_
    filter_upwards [hSCae] with c hC
    simp only [Φ, hR, hC, and_self, ↓reduceDIte]
    exact ((curve_map_eq_canon_transport (hSRp R hR).1 (hSRp R hR).2.1 (hSCp c hC).1 (hSCp c hC).2.1 (hSCp c hC).2.2
      hq hqs ha (fun w hw => (hqa hw).trans (congrArg pt ((hinv_eq hw).trans (hFeq R hR w hw).symm)))).2 (hcont R hR c hC)).symm
  refine ⟨hKm.aemeasurable.congr hae_eq, ?_⟩
  filter_upwards [hae_eq] with R hR
  rw [← hR]
  exact (Measure.isProbabilityMeasure_map_iff (hΦm.comp measurable_prodMk_left).aemeasurable).2 inferInstance

/-- Helper: `mirror` preserves `Good` and swaps left/right ray avoidance. -/
private theorem good_mirror {L : Curve} (hL : N4_5I.Good L)
    (havL : Disjoint L.realTrace Side.left.ray) (havR : Disjoint L.realTrace Side.right.ray) :
    N4_5I.Good (cmap N1_1.iso_mirror L) ∧
      Disjoint (cmap N1_1.iso_mirror L).realTrace Side.left.ray ∧
      Disjoint (cmap N1_1.iso_mirror L).realTrace Side.right.ray := by
  -- Use `N1_3.run_cmap` / `N15_3` mirror properties directly!
  have hrun : ∀ t, (cmap N1_1.iso_mirror L).run t = mirror (L.run t) := N1_3.run_cmap N1_1.iso_mirror L
  have htr : (cmap N1_1.iso_mirror L).trace = mirror '' L.trace := by
    ext z; simp only [Curve.trace, mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨L.run t, ⟨t, ht, rfl⟩, (hrun t).symm⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, hrun t⟩
  have hminj : Function.Injective mirror := mirror_injective'
  have hsimple : (cmap N1_1.iso_mirror L).Simple := fun s hs t ht heq =>
    hL.1 hs ht (hminj (by rwa [← hrun s, ← hrun t]))
  have h0 : (cmap N1_1.iso_mirror L).run 0 = pt 0 := by
    rw [hrun 0, hL.2.1]; simp [mirror, atInfinity, pt]
  have h1 : (cmap N1_1.iso_mirror L).run 1 = pole := by
    rw [hrun 1, hL.2.2.1]; simp [mirror, atInfinity, pole]
  have hcl : (cmap N1_1.iso_mirror L).trace ⊆ closure half := by
    rw [htr]; rintro _ ⟨p, hp, rfl⟩
    have hclL := hL.2.2.2.1 hp
    induction p using OnePoint.rec with
    | infty => exact N17_2Chart.pole_mem
    | coe z =>
      show pt (-conj z) ∈ closure half
      exact pt_mem_closure_half_iff.2 (by simpa using pt_mem_closure_half_iff.1 hclL)
  have hrec : N4_5D.Rec (cmap N1_1.iso_mirror L) := fun u v a b hu huv hv hru hrv hab => by
    have hru' : L.run u = realPt (-a) := by
      have h1 := congrArg mirror ((hrun u).symm.trans hru)
      rw [N1_1.mirror_mirror] at h1
      simpa [mirror, atInfinity, realPt, pt] using h1
    have hrv' : L.run v = realPt (-b) := by
      have h1 := congrArg mirror ((hrun v).symm.trans hrv)
      rw [N1_1.mirror_mirror] at h1
      simpa [mirror, atInfinity, realPt, pt] using h1
    simpa only [abs_neg] using hL.2.2.2.2 u v (-a) (-b) hu huv hv hru' hrv' (by linarith)
  have hreal_eq : ∀ y : ℝ, y ∈ (cmap N1_1.iso_mirror L).realTrace ↔ -y ∈ L.realTrace := fun y => by
    show realPt y ∈ (cmap N1_1.iso_mirror L).trace ↔ realPt (-y) ∈ L.trace
    rw [htr]
    have hm : mirror (realPt (-y)) = realPt y := by
      show pt (-conj ((-y : ℝ) : ℂ)) = pt (y : ℂ); simp
    constructor
    · rintro ⟨p, hp, hpm⟩
      have : p = realPt (-y) := hminj (hpm.trans hm.symm)
      rwa [← this]
    · intro h; exact ⟨realPt (-y), h, hm⟩
  have havL' : Disjoint (cmap N1_1.iso_mirror L).realTrace Side.left.ray := by
    rw [Set.disjoint_left]; intro y hy hyr
    exact Set.disjoint_left.1 havR ((hreal_eq y).1 hy) (show 0 < 1 * (-y) by have : 0 < -1 * y := hyr; linarith)
  have havR' : Disjoint (cmap N1_1.iso_mirror L).realTrace Side.right.ray := by
    rw [Set.disjoint_left]; intro y hy hyr
    exact Set.disjoint_left.1 havL ((hreal_eq y).1 hy) (show 0 < -1 * (-y) by have : 0 < 1 * y := hyr; linarith)
  exact ⟨⟨hsimple, h0, h1, hcl, hrec⟩, havL', havR'⟩

/-- Reflected-case identification of `shoreLaw 2 (.one .right x 1) L (alongRay .right) false true`
with `(inChart (q_refl.chart ∘ dilation a) (chordal 2 (Word.one .left (b_L (-x)) 1))).map (cmap iso_mirror)`. -/
theorem shoreLaw_right_eq_inChart_mirror {x : ℝ} (hx : 0 < x) {L : Curve}
    (hL : N4_5I.Good L) (havL : Disjoint L.realTrace Side.left.ray) (havR : Disjoint L.realTrace Side.right.ray)
    {η₁R : ℝ → ℂ} (hη₁R : IsSimpleChord η₁R) (hch : chordCurve η₁R = cmap N1_1.iso_mirror L)
    {ψ_L : ℂ → ℂ} (hψ : IsLeftUniformizer η₁R ψ_L)
    {q : Pocket} (hq : q.ofChord (cmap N1_1.iso_mirror L)) (hqs : q.side = .left)
    (hdom : points q.dom = leftComponent η₁R)
    {a : ℝ} (ha : 0 < a)
    (heq : EqOn (fun w => q.chart (pt (a * w))) (fun w => pt (invFunOn ψ_L (leftComponent η₁R) w)) H)
    {b_val : ℝ} (hb_neg : b_val < 0)
    (hb_lim : Tendsto ψ_L (𝓝[leftComponent η₁R] ((-x : ℝ) : ℂ)) (𝓝 (b_val : ℂ))) :
    shoreLaw 2 (.one .right x 1) L (alongRay .right) false true =
      (inChart (q.chart ∘ dilation a) (chordal 2 (Word.one .left b_val 1))).map (cmap N1_1.iso_mirror) := by
  set w := Word.one .right x 1
  have hw : w.ordered := (N14_3.legal_one_right hx.le (by norm_num)).1
  have hLm := good_mirror hL havL havR
  obtain ⟨q₁, hq₁, hq₁s, hq₁0, hq₁1, a₁, ha₁, heq₁⟩ := N14_1.betweenChart_right hL havR
  obtain ⟨U, hgU, -, hgr⟩ := N14_1.betweenChart_spec_right hL havR
  set g := betweenChart L (alongRay .right)
  -- Show `mirror ∘ q.chart ∘ mirror` is a `StripChart` of `onSphere q₁.dom` from `pt 0` to `pole`!
  have hfl := N14_1.first_last hLm.1.1 hLm.1.2.1 hLm.1.2.2.1 hq (hqs ▸ hLm.2.1)
  have hsc_q := hq.2.2.2.2.1
  rw [hfl.1, hfl.2, hLm.1.2.1, hLm.1.2.2.1] at hsc_q
  -- Identify `mirror '' onSphere q.dom = onSphere q₁.dom`
  have hmir_dom : mirror '' onSphere q.dom = onSphere q₁.dom := by
    have hq₁_dom := N14_1.dom_eq hq₁
    obtain ⟨z₁, hz₁, hcc₁⟩ := hq₁_dom
    -- `mirror '' onSphere q.dom` is a `Region` (open subset of `half`) equal to `onSphere (connectedComponentIn (H \ L.finiteTrace) ...)`
    have hmir_pts : LP.reflectC '' leftComponent η₁R = points q₁.dom := by
      have hfin_refl : (cmap N1_1.iso_mirror L).finiteTrace = LP.reflectC '' L.finiteTrace := by
        ext z; simp only [Curve.finiteTrace, mem_preimage, mem_image]
        have htr : (cmap N1_1.iso_mirror L).trace = mirror '' L.trace := by
          ext p; simp only [Curve.trace, mem_image]
          exact ⟨fun ⟨t, ht, h⟩ => ⟨L.run t, ⟨t, ht, rfl⟩, (N1_3.run_cmap N1_1.iso_mirror L t).symm.trans h⟩,
            fun ⟨_, ⟨t, ht, rfl⟩, h⟩ => ⟨t, ht, (N1_3.run_cmap N1_1.iso_mirror L t).trans h⟩⟩
        rw [htr]
        constructor
        · rintro ⟨p, hp, hpm⟩
          induction p using OnePoint.rec with
          | infty => simp [mirror, atInfinity] at hpm; exact absurd hpm (OnePoint.coe_ne_infty _).symm
          | coe u =>
            have huz : LP.reflectC u = z := OnePoint.coe_injective hpm
            exact ⟨u, hp, huz⟩
        · rintro ⟨u, hu, rfl⟩
          exact ⟨pt u, hu, rfl⟩
      have hfin_η : η₁R '' Ici (0 : ℝ) = LP.reflectC '' L.finiteTrace := by
        rw [← hfin_refl, ← hch, chordCurve, N5_2.finiteTrace_completed (regular_of_isSimpleChord hη₁R)]
        ext z; simp only [mem_image, mem_setOf_eq, le_top, true_and, mem_Ici]
        exact ⟨fun ⟨t, ht, h⟩ => ⟨⟨t, ht⟩, h⟩, fun ⟨t, ht⟩ => ⟨t, NNReal.coe_nonneg t, ht⟩⟩
      -- Both `LP.reflectC '' leftComponent η₁R` and `points q₁.dom` are connected components of `H \ L.finiteTrace`
      -- containing points arbitrarily close to `1` in `H`!
      have hrc_bij : ∀ z : ℂ, LP.reflectC (LP.reflectC z) = z := Sec7.FlowReflect.reflectC_involutive
      have hrc_H : ∀ z : ℂ, LP.reflectC z ∈ H ↔ z ∈ H := fun z => by
        show 0 < (LP.reflectC z).im ↔ 0 < z.im; simp [LP.reflectC]
      have hrc_diff : LP.reflectC '' (H \ η₁R '' Ici 0) = H \ L.finiteTrace := by
        rw [hfin_η]
        ext z; simp only [mem_image, Set.mem_sdiff]
        constructor
        · rintro ⟨u, ⟨huH, hun⟩, rfl⟩
          exact ⟨(hrc_H u).2 huH, fun hmem => hun ⟨LP.reflectC u, hmem, hrc_bij u⟩⟩
        · rintro ⟨hzH, hzn⟩
          refine ⟨LP.reflectC z, ⟨(hrc_H z).2 hzH, fun ⟨v, hv, hve⟩ => hzn ?_⟩, hrc_bij z⟩
          have : v = z := by simpa [hrc_bij] using congrArg LP.reflectC hve
          rwa [← this]
      -- Find a point `w ∈ H \ L.finiteTrace` near `1` belonging to BOTH `points q₁.dom` and `LP.reflectC '' leftComponent η₁R`
      have h1base : realPt (1 : ℝ) ∈ q₁.base := by
        rw [N14_1.base_eq hL havR hq₁ hq₁s]; exact ⟨1, by show 0 < 1 * (1 : ℝ); norm_num, rfl⟩
      obtain ⟨δ, hδ, hnear⟩ := mem_leftComponent_of_near_neg hη₁R (x := -1) (by norm_num)
      obtain ⟨w, hwB, hwH, hwq₁⟩ := N14_1.pocket_near_base hq₁ h1base δ hδ
      have hrcw_H : LP.reflectC w ∈ H := (hrc_H w).2 hwH
      have hrcw_d : dist (LP.reflectC w) ((-1 : ℝ) : ℂ) < δ := by
        have h1 : LP.reflectC (1 : ℂ) = ((-1 : ℝ) : ℂ) := by simp [LP.reflectC]
        rw [mem_ball, dist_eq_norm] at hwB
        rw [← h1, dist_eq_norm]
        have hsub : LP.reflectC w - LP.reflectC 1 = LP.reflectC (w - 1) := by
          simp [LP.reflectC, map_sub]; ring
        rw [hsub, LP.reflectC, norm_neg, Complex.norm_conj]
        exact hwB
      have hrcw_L : LP.reflectC w ∈ leftComponent η₁R := hnear _ hrcw_H hrcw_d
      have hw_img : w ∈ LP.reflectC '' leftComponent η₁R := ⟨LP.reflectC w, hrcw_L, hrc_bij w⟩
      have hcc_img : LP.reflectC '' leftComponent η₁R = connectedComponentIn (H \ L.finiteTrace) w := by
        rw [leftComponent_eq hη₁R] at hrcw_L ⊢
        have h1 : connectedComponentIn (slitH η₁R) (zStar η₁R) =
            connectedComponentIn (slitH η₁R) (LP.reflectC w) :=
          connectedComponentIn_eq hrcw_L
        rw [h1]
        let heq_homeo : Homeomorph ℂ ℂ :=
          { toFun := LP.reflectC, invFun := LP.reflectC, left_inv := hrc_bij, right_inv := hrc_bij,
            continuous_toFun := LP.continuous_reflectC, continuous_invFun := LP.continuous_reflectC }
        have hmem_slit : LP.reflectC w ∈ slitH η₁R := connectedComponentIn_subset _ _ hrcw_L
        have hcomp := heq_homeo.image_connectedComponentIn hmem_slit
        have hcomp' : LP.reflectC '' connectedComponentIn (slitH η₁R) (LP.reflectC w) =
            connectedComponentIn (LP.reflectC '' slitH η₁R) w := by
          simpa [heq_homeo, hrc_bij] using hcomp
        rw [hcomp', slitH, chordSet]
        change connectedComponentIn (LP.reflectC '' (H \ η₁R '' Ici 0)) w =
          connectedComponentIn (H \ L.finiteTrace) w
        rw [hrc_diff]
      have hcc_q₁ : points q₁.dom = connectedComponentIn (H \ L.finiteTrace) w := by
        rw [hcc₁] at hwq₁ ⊢
        exact connectedComponentIn_eq hwq₁
      rw [hcc_img, hcc_q₁]
    ext p
    simp only [mem_image, onSphere]
    constructor
    · rintro ⟨_, ⟨z, hzd, rfl⟩, rfl⟩
      have hzL : z ∈ leftComponent η₁R := hdom ▸ hzd
      exact ⟨LP.reflectC z, hmir_pts ▸ ⟨z, hzL, rfl⟩, rfl⟩
    · rintro ⟨w, hwd, rfl⟩
      obtain ⟨z, hzL, rfl⟩ := hmir_pts.symm ▸ hwd
      exact ⟨pt z, ⟨z, hdom.symm ▸ hzL, rfl⟩, rfl⟩
  -- Build the reflected `StripChart` `m_chart := mirror ∘ q.chart ∘ mirror` of `onSphere q₁.dom`
  set m_chart : SphereMap := mirror ∘ q.chart ∘ mirror
  have hmir_cont : Continuous mirror := N3_2.continuous_mirror
  have hmir_half : mirror '' half = half := by
    ext p; simp only [mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      induction u using OnePoint.rec with
      | infty => exact absurd hu (by intro h; obtain ⟨z, -, hz⟩ := h; exact OnePoint.coe_ne_infty z hz)
      | coe z => exact N17_2Chart.mem_half.2 (by simpa [LP.reflectC] using N17_2Chart.mem_half.1 hu)
    · intro hp
      obtain ⟨z, hzH, rfl⟩ := hp
      exact ⟨pt (LP.reflectC z), N17_2Chart.mem_half.2 (show 0 < (LP.reflectC z).im by
        simpa [LP.reflectC] using (show 0 < z.im from hzH)),
        by show pt (LP.reflectC (LP.reflectC z)) = pt z; rw [Sec7.FlowReflect.reflectC_involutive]⟩
  have hmir_cl : mirror '' closure half = closure half := by
    let hh : Homeomorph Sph Sph :=
      { toFun := mirror, invFun := mirror, left_inv := N1_1.mirror_mirror,
        right_inv := N1_1.mirror_mirror, continuous_toFun := hmir_cont, continuous_invFun := hmir_cont }
    have h1 : mirror '' closure half = hh '' closure half := rfl
    rw [h1, hh.image_closure half]
    exact congrArg closure hmir_half
  have hm_sc : StripChart m_chart (onSphere q₁.dom) (pt 0) pole := by
    have hq_bij : BijOn q.chart half (onSphere q.dom) := hsc_q.1.1.1.2.2.1
    have hmir_bij_half : BijOn mirror half half :=
      ⟨fun u hu => hmir_half ▸ mem_image_of_mem _ hu, mirror_injective'.injOn, hmir_half.symm.subset⟩
    have hmir_bij_dom : BijOn mirror (onSphere q.dom) (onSphere q₁.dom) :=
      ⟨fun u hu => hmir_dom ▸ mem_image_of_mem _ hu, mirror_injective'.injOn, hmir_dom.symm.subset⟩
    have hm_bij : BijOn m_chart half (onSphere q₁.dom) := hmir_bij_dom.comp (hq_bij.comp hmir_bij_half)
    have hm_cont : ContinuousOn m_chart (closure half) :=
      hmir_cont.continuousOn.comp (hsc_q.1.1.2.comp hmir_cont.continuousOn (fun _ hz => hmir_cl ▸ mem_image_of_mem _ hz))
        (mapsTo_univ _ _)
    have hm_inj : InjOn m_chart (closure half) :=
      mirror_injective'.injOn.comp
        (hsc_q.2.comp mirror_injective'.injOn fun _ hz => hmir_cl ▸ mem_image_of_mem _ hz)
        (mapsTo_univ _ _)
    have hm_holo : DifferentiableOn ℂ (localCoord m_chart) H := by
      have hq_holo : DifferentiableOn ℂ (localCoord q.chart) H := (N4_5J.pocket_facts hq).1
      have hloc : EqOn (localCoord m_chart) (fun z => -conj (localCoord q.chart (-conj z))) H := fun z hz => by
        have hczH : -conj z ∈ H := by show 0 < (-conj z).im; simp [show 0 < z.im from hz]
        have hmem : q.chart (pt (-conj z)) ∈ onSphere q.dom := hq_bij.mapsTo (N17_2Chart.mem_half.2 hczH)
        obtain ⟨u, -, hue⟩ := hmem
        have hu : localCoord q.chart (-conj z) = u := by
          change value (q.chart (pt (-conj z))) = u; rw [← hue]; rfl
        change value (mirror (q.chart (pt (-conj z)))) = -conj (localCoord q.chart (-conj z))
        rw [← hue, hu]; rfl
      refine DifferentiableOn.congr (fun z hz => ?_) hloc
      -- `z ↦ -conj (f (-conj z))` is holomorphic whenever `f` is holomorphic!
      have hczH : -conj z ∈ H := by show 0 < (-conj z).im; simp [show 0 < z.im from hz]
      have hf : HasDerivAt (localCoord q.chart) (deriv (localCoord q.chart) (-conj z)) (-conj z) :=
        (hq_holo.differentiableAt (isOpen_H.mem_nhds hczH)).hasDerivAt
      have hderiv : HasDerivAt (fun w => -conj (localCoord q.chart (-conj w)))
          (conj (deriv (localCoord q.chart) (-conj z))) z := by
        rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
        have hrc_cont : Tendsto (fun w : ℂ => -conj w) (𝓝[≠] z) (𝓝[≠] (-conj z)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((continuous_neg.comp Complex.continuous_conj).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun w hw => fun heq => hw ?_)
          have := congrArg (fun u : ℂ => -conj u) heq
          simpa [map_neg] using this
        have hlim := (Complex.continuous_conj.continuousAt.tendsto.comp (hf.comp hrc_cont))
        refine hlim.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
        simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub, map_neg, RingHomCompTriple.comp_apply,
          RingHom.id_apply, Complex.conj_conj]
        have hne : w - z ≠ 0 := sub_ne_zero.2 hw
        have hne' : -w + z ≠ 0 := fun h => hne (by linear_combination -h)
        field_simp [hne, hne']; ring
      exact hderiv.differentiableAt.differentiableWithinAt
    have hm_0 : m_chart (pt 0) = pt 0 := by
      show mirror (q.chart (mirror (pt 0))) = pt 0
      have hm0 : mirror (pt 0) = pt 0 := by simp [mirror, atInfinity, pt]
      rw [hm0, hsc_q.1.2.1, hm0]
    have hm_1 : m_chart pole = pole := by
      show mirror (q.chart (mirror pole)) = pole
      have hmp : mirror pole = pole := by simp [mirror, atInfinity, pole]
      rw [hmp, hsc_q.1.2.2, hmp]
    exact ⟨⟨⟨⟨hq₁.2.2.2.2.1.1.1.1.1, hq₁.2.2.2.2.1.1.1.1.2.1,
      hm_bij, ⟨hm_cont.mono subset_closure, fun z hz _ =>
        hm_holo.differentiableAt (isOpen_H.mem_nhds (N17_2Chart.mem_half.1 hz))⟩⟩, hm_cont⟩, hm_0, hm_1⟩, hm_inj⟩
  have hsc₁ := hq₁.2.2.2.2.1
  rw [hq₁0, hq₁1, hL.2.1, hL.2.2.1] at hsc₁
  have hpole : pole ∉ onSphere q₁.dom := by rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  obtain ⟨c₁, hc₁, hq₁m⟩ := N17_2Chart.stripChart_unique hpole hsc₁ hm_sc
  set c₀ : ℝ := c₁ * a₁
  have hc₀ : 0 < c₀ := mul_pos hc₁ ha₁
  have hg_eq : EqOn g (m_chart ∘ dilation c₀) (closure half) := fun z hz => by
    rw [heq₁ hz]
    show q₁.chart (dilation a₁ z) = m_chart (dilation c₀ z)
    rw [hq₁m (N15_6P.dil_closure ha₁ hz)]
    show m_chart (dilation c₁ (dilation a₁ z)) = m_chart (dilation (c₁ * a₁) z)
    rw [dilation_comp_apply]
  -- Evaluate at `pmR g x` to match `c₀ * pmR g x = a * (-b_val)`!
  obtain ⟨hpm_pos, hpm_phi⟩ := N14_1.preMarkR_spec hgU hgr hx
  have hpm_eq : N14_1.pmR g x = preMark g .right (realPt x) := by simp [N14_1.pmR, hx.ne']
  have hg_pm : g (realPt (N14_1.pmR g x)) = realPt x := by
    rw [hpm_eq]
    have hhex : ∃ y, y ∈ Side.right.ray ∧ g (realPt y) = realPt x := by
      have : realPt x ∈ bank g .right := by rw [hgr]; exact ⟨x, show 0 < 1 * x by linarith, rfl⟩
      obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := this; exact ⟨y, hy, he⟩
    exact (Classical.epsilon_spec hhex).2
  -- Also `q.chart (realPt (a * b_val)) = realPt (-x)` by continuity of `q.chart` and `hb_lim`!
  have hq_ab : q.chart (realPt (a * b_val)) = realPt (-x) := by
    have hlim_a : Tendsto (fun z => pt ((a : ℂ) * ψ_L z)) (𝓝[leftComponent η₁R] ((-x : ℝ) : ℂ))
        (𝓝 (realPt (a * b_val))) := by
      have h1 : Tendsto (fun z => (a : ℂ) * ψ_L z) (𝓝[leftComponent η₁R] ((-x : ℝ) : ℂ)) (𝓝 ((a * b_val : ℝ) : ℂ)) := by
        simpa only [Complex.ofReal_mul] using tendsto_const_nhds.mul hb_lim
      exact OnePoint.continuous_coe.continuousAt.tendsto.comp h1
    have hlim_q : Tendsto (fun z => q.chart (pt ((a : ℂ) * ψ_L z))) (𝓝[leftComponent η₁R] ((-x : ℝ) : ℂ))
        (𝓝 (q.chart (realPt (a * b_val)))) := by
      refine (hsc_q.1.1.2 (realPt (a * b_val)) (pt_mem_closure_half_iff.2 (by simp))).tendsto.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_a ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact pt_mem_closure_half_iff.2 (by
        have hpos : 0 < (ψ_L z).im := hψ.1.1.mapsTo hz
        show 0 ≤ ((a : ℂ) * ψ_L z).im; simp [mul_nonneg ha.le hpos.le])
    have hlim_id : Tendsto (fun z => q.chart (pt ((a : ℂ) * ψ_L z))) (𝓝[leftComponent η₁R] ((-x : ℝ) : ℂ))
        (𝓝 (realPt (-x))) := by
      have h1 : Tendsto (pt : ℂ → Sph) (𝓝[leftComponent η₁R] ((-x : ℝ) : ℂ)) (𝓝 (realPt (-x))) := by
        show Tendsto (pt : ℂ → Sph) (𝓝[leftComponent η₁R] ((-x : ℝ) : ℂ)) (𝓝 (pt ((-x : ℝ) : ℂ)))
        exact OnePoint.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine h1.congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
      have hqe : q.chart (pt ((a : ℂ) * ψ_L z)) = pt (invFunOn ψ_L (leftComponent η₁R) (ψ_L z)) :=
        heq (hψ.1.1.mapsTo hz)
      dsimp only
      rw [hqe, hψ.1.1.invOn_invFunOn.1 hz]
    haveI : (𝓝[leftComponent η₁R] ((-x : ℝ) : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (ofReal_mem_closure_leftComponent hη₁R (neg_lt_zero.2 hx))
    exact tendsto_nhds_unique hlim_q hlim_id
  have hpm_scale : c₀ * N14_1.pmR g x = a * (-b_val) := by
    have h1 := hg_eq (pt_mem_closure_half_iff.2 (by simp : (0 : ℝ) ≤ (N14_1.pmR g x : ℂ).im))
    change g (realPt (N14_1.pmR g x)) = (m_chart ∘ dilation c₀) (realPt (N14_1.pmR g x)) at h1
    rw [hg_pm] at h1
    have hm1 : mirror (realPt x) = realPt (-x) := by show pt (-conj (x : ℂ)) = pt ((-x : ℝ) : ℂ); simp
    have h2 : q.chart (realPt (-(c₀ * N14_1.pmR g x))) = realPt (-x) := by
      have := congrArg mirror h1
      rw [hm1] at this
      simp only [Function.comp_apply, m_chart, N1_1.mirror_mirror] at this
      have hd : mirror (dilation c₀ (realPt (N14_1.pmR g x))) = realPt (-(c₀ * N14_1.pmR g x)) := by
        show pt (-conj ((c₀ : ℂ) * (N14_1.pmR g x : ℂ))) = pt ((-(c₀ * N14_1.pmR g x) : ℝ) : ℂ)
        simp [map_mul]
      rw [hd] at this
      exact this.symm
    have h3 : realPt (-(c₀ * N14_1.pmR g x)) = realPt (a * b_val) :=
      hsc_q.2 (pt_mem_closure_half_iff.2 (by simp)) (pt_mem_closure_half_iff.2 (by simp)) (h2.trans hq_ab.symm)
    have h4 : -(c₀ * N14_1.pmR g x) = a * b_val := Complex.ofReal_injective (OnePoint.coe_injective h3)
    linarith
  -- Conclude via `N61_1.chordal_wdil'` and `N15_3.chordal_swap`!
  set r : ℝ := a / c₀
  have hr : 0 < r := div_pos ha hc₀
  have hpm_val : N14_1.pmR g x = r * (-b_val) := by
    simp only [r]; field_simp [hc₀.ne']; linarith
  have hwL_ord : (Word.one .left b_val 1).ordered := by
    refine ⟨fun i j _ => ?_, fun i => ?_, fun i => i.elim0, fun i => i.elim0⟩
    · have : i = j := Fin.ext (by have := i.2; have := j.2; dsimp [Word.one, Side.select] at *; omega)
      rw [this]
    · have hi : i = ⟨0, by simp [Word.one, Side.select]⟩ :=
        Fin.ext (by have := i.2; dsimp [Word.one, Side.select] at *; omega)
      subst hi; exact hb_neg.le
  have hwR_ord : (Word.one .right (-b_val) 1).ordered :=
    (N14_3.legal_one_right (neg_nonneg.2 hb_neg.le) (by norm_num)).1
  have hswap_eq : (Word.one .left b_val 1).swap = Word.one .right (-b_val) 1 := by
    simp [Word.swap, Word.one, Side.select]
  have hrechart_eq : (⟨[], w.rechart g .right⟩ : Word) = N61_1.wdil r (Word.one .right (-b_val) 1) := by
    simp [w, Word.rechart, Word.one, Word.atSide, Side.select, N61_1.wdil, N14_1.pmR, hx.ne']
    rw [← hpm_eq, hpm_val]; ring
  have hqc : ContinuousOn (q.chart ∘ dilation a) (closure half) :=
    hsc_q.1.1.2.comp (N17_2Rev.continuous_dilation ha).continuousOn (N15_6P.dil_closure ha)
  have hgm_c : ContinuousOn g (closure half) := hgU.1.1.2
  have hdc := N17_2Rev.continuous_dilation hr
  have hcm_meas : Measurable (cmap N1_1.iso_mirror) := N1_1.measurable_cmap N1_1.iso_mirror
  show inChart g (chordal 2 (⟨[], w.rechart g .right⟩ : Word)) = _
  rw [hrechart_eq, N61_1.chordal_wdil' two_pos hwR_ord hr, ← hswap_eq, N15_3.chordal_swap two_pos hwL_ord,
    inChart, inChart,
    AEMeasurable.map_map_of_aemeasurable hcm_meas.aemeasurable
      (N14_1.aemeasurable_map_chordal two_pos hwL_ord hqc),
    Measure.map_map (N17_2Chart.continuous_mapCurve hdc).measurable hcm_meas,
    AEMeasurable.map_map_of_aemeasurable
      (by
        rw [← Measure.map_map (N17_2Chart.continuous_mapCurve hdc).measurable hcm_meas,
          ← N15_3.chordal_swap two_pos hwL_ord, hswap_eq, ← N61_1.chordal_wdil' two_pos hwR_ord hr]
        exact N14_1.aemeasurable_map_chordal two_pos (N61_1.ordered_wdil hr hwR_ord) hgm_c)
      ((N17_2Chart.continuous_mapCurve hdc).measurable.comp hcm_meas).aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [N3_2.ae_trace two_pos hwL_ord] with c hc
  show ((cmap N1_1.iso_mirror c).map (dilation r)).map g = cmap N1_1.iso_mirror (c.map (q.chart ∘ dilation a))
  have hc_mir : (cmap N1_1.iso_mirror c).trace ⊆ closure half := by
    rintro p ⟨u, hu, rfl⟩
    rw [N1_3.run_cmap N1_1.iso_mirror c u]
    have hcu := hc ⟨u, hu, rfl⟩
    exact hmir_cl ▸ mem_image_of_mem _ hcu
  rw [N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hc_mir
    hdc.continuousOn (N15_6P.dil_closure hr) hgm_c]
  -- Compare both sides directly on `c.rep` using `N17_2Chart.map_ofRaw` and `N1_1.cmap_ofRaw`!
  have hc_eq : c = Curve.ofRaw c.rep := (N17_2Chart.ofRaw_rep c).symm
  have hrep_cl : ∀ u : unitInterval, c.rep u ∈ closure half := fun u => by
    have : c.rep u = c.run u := by simp [Curve.run, u.2]
    rw [this]; exact hc ⟨u, u.2, rfl⟩
  have hcomp_c : ContinuousOn (g ∘ dilation r) (closure half) :=
    hgm_c.comp hdc.continuousOn (N15_6P.dil_closure hr)
  conv_lhs => rw [hc_eq, N1_1.cmap_ofRaw N1_1.iso_mirror c.rep,
    N17_2Chart.map_ofRaw isClosed_closure.isCompact
      (fun u => hmir_cl ▸ mem_image_of_mem _ (hrep_cl u)) hcomp_c]
  conv_rhs => rw [hc_eq, N17_2Chart.map_ofRaw isClosed_closure.isCompact hrep_cl hqc,
    N1_1.cmap_ofRaw N1_1.iso_mirror]
  congr 1; ext u
  show g (dilation r (mirror (c.rep u))) = mirror (q.chart (dilation a (c.rep u)))
  have hmu_cl : dilation r (mirror (c.rep u)) ∈ closure half :=
    N15_6P.dil_closure hr (hmir_cl ▸ mem_image_of_mem _ (hrep_cl u))
  rw [hg_eq hmu_cl]
  show mirror (q.chart (mirror (dilation c₀ (dilation r (mirror (c.rep u)))))) =
    mirror (q.chart (dilation a (c.rep u)))
  rw [dilation_comp_apply]
  have hcr : c₀ * r = a := by simp only [r]; field_simp [hc₀.ne']
  rw [hcr]
  have hcomm : mirror (dilation a (mirror (c.rep u))) = dilation a (c.rep u) := by
    generalize c.rep u = p
    induction p using OnePoint.rec with
    | infty => simp [mirror, dilation, atInfinity]
    | coe z =>
      show pt (-conj ((a : ℂ) * (-conj z))) = pt ((a : ℂ) * z)
      simp [map_mul]
  rw [hcomm]

/-- `AEMeasurable` and a.e. probability of the reflected right `shoreLaw` kernel. -/
theorem aemeasurable_shoreLaw_right {x : ℝ} (hx : 0 < x) {μ : Measure Curve}
    (hgood : ∀ᵐ L ∂μ, N4_5I.Good L ∧ Disjoint L.realTrace Side.left.ray ∧ Disjoint L.realTrace Side.right.ray) :
    AEMeasurable (fun L => shoreLaw 2 (.one .right x 1) L (alongRay .right) false true) μ ∧
    ∀ᵐ L ∂μ, IsProbabilityMeasure (shoreLaw 2 (.one .right x 1) L (alongRay .right) false true) := by
  obtain ⟨SL, hSLm, hSLae, hSLp⟩ := exists_measurable_good_subset hgood
  set w₁ := Word.one .left (-1 : ℝ) 1
  have hw₁_ord : w₁.ordered := by
    refine ⟨fun i j _ => by
        have hij : i = j := Fin.ext (by have := i.2; have := j.2; dsimp [w₁, Word.one, Side.select] at *; omega)
        rw [hij],
      fun i => by
        have hi : i = ⟨0, by simp [w₁, Word.one, Side.select]⟩ :=
          Fin.ext (by have := i.2; dsimp [w₁, Word.one, Side.select] at *; omega)
        subst hi; show (-1 : ℝ) ≤ 0; norm_num,
      fun i => i.elim0, fun i => i.elim0⟩
  have hw₁_leg : w₁.legal := ⟨hw₁_ord, fun s r _ => by
    cases s
    · show -2 < ∑ i : Fin 1, (if |([((-1 : ℝ), (1 : ℝ))].get i).1| ≤ r then ([((-1 : ℝ), (1 : ℝ))].get i).2 else 0)
      rw [Fin.sum_univ_one]; dsimp; split_ifs <;> norm_num
    · show -2 < ∑ i : Fin 0, _; simp⟩
  have hord2 : ordinary (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hCgood : ∀ᵐ c ∂chordal 2 w₁,
      N4_5I.Good c ∧ Disjoint c.realTrace Side.left.ray ∧ Disjoint c.realTrace Side.right.ray := by
    filter_upwards [N4_5I.C3a 2 w₁ hord2 (N5_2.ready_of_legal hw₁_leg) hw₁_leg,
      N14_1.ae_avoid_full hord2 hw₁_leg .left (fun r _ => by
        show 0 ≤ ∑ i : Fin 1, (if |([((-1 : ℝ), (1 : ℝ))].get i).1| ≤ r then ([((-1 : ℝ), (1 : ℝ))].get i).2 else 0)
        rw [Fin.sum_univ_one]; dsimp; split_ifs <;> norm_num),
      N14_1.ae_avoid_full hord2 hw₁_leg .right (fun _ _ => by show 0 ≤ ∑ i : Fin 0, _; simp)]
      with c h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨SC, hSCm, hSCae, hSCp⟩ := exists_measurable_good_subset hCgood
  have hcm_meas : Measurable (cmap N1_1.iso_mirror) := N1_1.measurable_cmap N1_1.iso_mirror
  let η_g : Curve → ℝ → ℂ := fun L t => if L ∈ SL then canonChord (cmap N1_1.iso_mirror L) t else vertChord t
  have hη_g_sc : ∀ L, IsSimpleChord (η_g L) := fun L => by
    by_cases h : L ∈ SL
    · simp only [η_g, h, ↓reduceIte]
      have hm := good_mirror (hSLp L h).1 (hSLp L h).2.1 (hSLp L h).2.2
      exact (isSimpleChord_canonChord hm.1 hm.2.1 hm.2.2).1
    · simp only [η_g, h, ↓reduceIte]; exact isSimpleChord_vertChord
  have hη_g_m : ∀ t : ℝ, 0 ≤ t → Measurable fun L : Curve => η_g L t := fun t _ =>
    Measurable.ite hSLm ((measurable_canonChord t).comp hcm_meas) measurable_const
  obtain ⟨ψ_can, c_can, hψ_u, hψ_c, hCm, hψm, hc_p, -⟩ :=
    exists_measurable_leftUniformizer (𝓦 := inferInstance) hη_g_sc hη_g_m
  -- Measurable boundary image `b_can L := (limUnder (𝓝[leftComponent (η_g L)] ((-x : ℝ) : ℂ)) (ψ_can L)).re < 0`
  let b_can : Curve → ℝ := fun L => (limUnder (𝓝[leftComponent (η_g L)] ((-x : ℝ) : ℂ)) (ψ_can L)).re
  have hb_can_m : Measurable b_can := by
    let zk : ℕ → ℂ := fun k => ((-x : ℝ) : ℂ) + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * I
    refine measurable_of_tendsto_metrizable
      (f := fun k L => (({L' | zk k ∈ leftComponent (η_g L')}.indicator fun L' => ψ_can L' (zk k)) L).re)
      (fun k => Complex.continuous_re.measurable.comp (hψm (zk k))) ?_
    rw [tendsto_pi_nhds]
    intro L
    obtain ⟨_, bL, -, -, -, -, -, -, hbL_spec, -, -⟩ :=
      exists_leftUniformizer_inv_ext (hη_g_sc L) (hψ_u L)
    obtain ⟨hlim, -, -⟩ := hbL_spec (-x) (neg_lt_zero.2 hx)
    haveI : (𝓝[leftComponent (η_g L)] ((-x : ℝ) : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (ofReal_mem_closure_leftComponent (hη_g_sc L) (neg_lt_zero.2 hx))
    have hval : b_can L = bL (-x) := by
      simp only [b_can, hlim.limUnder_eq, Complex.ofReal_re]
    rw [hval]
    obtain ⟨δ, hδ, hnear⟩ := mem_leftComponent_of_near_neg (hη_g_sc L) (neg_lt_zero.2 hx)
    have hzk_lim : Tendsto zk atTop (𝓝[leftComponent (η_g L)] ((-x : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : Tendsto (fun k : ℕ => ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * I) atTop (𝓝 0) := by
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
            tendsto_one_div_add_atTop_nhds_zero_nat).mul_const I
        simpa [zk] using tendsto_const_nhds.add h1
      · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
        refine eventually_atTop.2 ⟨N, fun k hk => hnear (zk k)
          (by show 0 < (zk k).im
              simp only [zk, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
                Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
              positivity) ?_⟩
        rw [dist_eq_norm]; simp only [zk, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1))]
        exact (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (N : ℝ) + 1) (by gcongr)).trans_lt hN
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp (hlim.comp hzk_lim)
    simp only [Complex.ofReal_re] at h1
    refine h1.congr' ?_
    filter_upwards [(tendsto_nhdsWithin_iff.1 hzk_lim).2] with k hk
    rw [indicator_of_mem (show L ∈ {L' | zk k ∈ leftComponent (η_g L')} from hk)]
    rfl
  have hb_can_neg : ∀ L, b_can L < 0 := fun L => by
    obtain ⟨_, bL, -, -, -, -, -, -, hbL_spec, -, -⟩ :=
      exists_leftUniformizer_inv_ext (hη_g_sc L) (hψ_u L)
    obtain ⟨hlim, hneg, -⟩ := hbL_spec (-x) (neg_lt_zero.2 hx)
    haveI : (𝓝[leftComponent (η_g L)] ((-x : ℝ) : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (ofReal_mem_closure_leftComponent (hη_g_sc L) (neg_lt_zero.2 hx))
    simpa only [b_can, hlim.limUnder_eq, Complex.ofReal_re] using hneg
  -- Jointly measurable transport `F_R L w := if w ∈ H then LP.reflectC ((c_can L).2.1 ((-b_can L) * w)) else 0`
  have hF_inv_m : ∀ w ∈ H, Measurable fun L : Curve => (c_can L).2.1 w := fun w hw => by
    refine measurable_inv_of_measurable_fwd (fun L => isOpen_leftComponent (hη_g_sc L))
      hCm hψm (fun L => (hψ_c L).1.continuousOn)
      (fun L => (hc_p.1 L (mem_univ L)).1.1.continuousOn)
      (fun L z hz => by
        have hdom : ((c_can L).dom : Set ℂ) = leftComponent (η_g L) := (hc_p.1 L (mem_univ L)).2.1
        rw [← hdom]; exact (hc_p.1 L (mem_univ L)).1.inv_mem_dom hz)
      (fun L z hz => by
        have hdom : z ∈ (c_can L).dom := by
          have hd : ((c_can L).dom : Set ℂ) = leftComponent (η_g L) := (hc_p.1 L (mem_univ L)).2.1
          rw [← SetLike.mem_coe, hd]; exact hz
        rw [← (hc_p.1 L (mem_univ L)).2.2.1 hz]; exact (hc_p.1 L (mem_univ L)).1.inv_fwd hdom)
      (fun L z hz => by
        have hmem : (c_can L).2.1 z ∈ leftComponent (η_g L) := by
          have hdom : ((c_can L).dom : Set ℂ) = leftComponent (η_g L) := (hc_p.1 L (mem_univ L)).2.1
          rw [← hdom]; exact (hc_p.1 L (mem_univ L)).1.inv_mem_dom hz
        rw [← (hc_p.1 L (mem_univ L)).2.2.1 hmem]; exact (hc_p.1 L (mem_univ L)).1.2.2 _ hz)
      hw
  have hF0_m : Measurable fun p : Curve × ℂ => if p.2 ∈ H then (c_can p.1).2.1 p.2 else 0 :=
    measurable_uncurry_on_H (fun L => (hc_p.1 L (mem_univ L)).1.1.continuousOn) hF_inv_m
  let F_R : Curve → ℂ → ℂ := fun L w =>
    if w ∈ H then LP.reflectC ((c_can L).2.1 (((-b_can L : ℝ) : ℂ) * w)) else 0
  have hFR_m : Measurable (Function.uncurry F_R) := by
    have heq : Function.uncurry F_R = fun p : Curve × ℂ =>
        if p.2 ∈ H then LP.reflectC (if (((-b_can p.1 : ℝ) : ℂ) * p.2) ∈ H then
          (c_can p.1).2.1 (((-b_can p.1 : ℝ) : ℂ) * p.2) else 0) else 0 := by
      funext p
      by_cases hw : p.2 ∈ H
      · have hpos : 0 < -b_can p.1 := neg_pos.2 (hb_can_neg p.1)
        have hbw : (((-b_can p.1 : ℝ) : ℂ) * p.2) ∈ H := by
          show 0 < (((-b_can p.1 : ℝ) : ℂ) * p.2).im
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          exact mul_pos hpos hw
        simp only [Function.uncurry, F_R, hw, ↓reduceIte, hbw]
      · simp [Function.uncurry, F_R, hw]
    rw [heq]
    refine Measurable.ite (measurable_snd isOpen_H.measurableSet) ?_ measurable_const
    exact LP.continuous_reflectC.measurable.comp
      (hF0_m.comp (measurable_fst.prodMk
        ((Complex.continuous_ofReal.measurable.comp (hb_can_m.neg.comp measurable_fst)).mul measurable_snd)))
  have hcont : ∀ L ∈ SL, ∀ c ∈ SC,
      ContinuousOn (fun u : ℝ => if u ≤ 0 then pt 0 else if 1 ≤ u then pole
        else pt (F_R L (value (c.run u)))) unitInterval := by
    intro L hL c hC
    have hm := good_mirror (hSLp L hL).1 (hSLp L hL).2.1 (hSLp L hL).2.2
    have hη_eq : η_g L = canonChord (cmap N1_1.iso_mirror L) := funext fun t => by simp [η_g, hL]
    obtain ⟨q, φ, hq, hqs, -, hφ, a, ha, hqa⟩ :=
      exists_leftUniformizer_of_isSimpleChord (isSimpleChord_canonChord hm.1 hm.2.1 hm.2.2).1
    rw [(isSimpleChord_canonChord hm.1 hm.2.1 hm.2.2).2] at hq
    have hφ_eq : EqOn φ (ψ_can L) (leftComponent (canonChord (cmap N1_1.iso_mirror L))) :=
      isLeftUniformizer_unique (isSimpleChord_canonChord hm.1 hm.2.1 hm.2.2).1 hφ (hη_eq ▸ hψ_u L)
    have hinv_eq : EqOn (invFunOn φ (leftComponent (canonChord (cmap N1_1.iso_mirror L))))
        (invFunOn (ψ_can L) (leftComponent (canonChord (cmap N1_1.iso_mirror L)))) H := fun w hw => by
      have hmem := (hφ.1.1.symm hφ.1.1.invOn_invFunOn.symm).mapsTo hw
      have h1 : ψ_can L (invFunOn φ (leftComponent (canonChord (cmap N1_1.iso_mirror L))) w) = w := by
        rw [← hφ_eq hmem]; exact hφ.1.1.invOn_invFunOn.2 hw
      conv_rhs => rw [← h1]
      exact ((hη_eq ▸ hψ_c L).2.invOn_invFunOn.1 hmem).symm
    have hFeqL : ∀ w ∈ H, (c_can L).2.1 w = invFunOn (ψ_can L) (leftComponent (canonChord (cmap N1_1.iso_mirror L))) w := by
      intro w hw
      have hmem : (c_can L).2.1 w ∈ leftComponent (η_g L) := by
        have hdom : ((c_can L).dom : Set ℂ) = leftComponent (η_g L) := (hc_p.1 L (mem_univ L)).2.1
        rw [← hdom]; exact (hc_p.1 L (mem_univ L)).1.inv_mem_dom hw
      have h1 : ψ_can L ((c_can L).2.1 w) = w := by
        rw [← (hc_p.1 L (mem_univ L)).2.2.1 hmem]; exact (hc_p.1 L (mem_univ L)).1.2.2 _ hw
      conv_rhs => rw [← hη_eq, ← h1]
      exact ((hψ_c L).2.invOn_invFunOn.1 hmem).symm
    have hscale : 0 < -b_can L := neg_pos.2 (hb_can_neg L)
    have hsub := curve_map_eq_canon_transport hm.1 hm.2.1 (hSCp c hC).1 (hSCp c hC).2.1 (hSCp c hC).2.2
      hq hqs (mul_pos ha hscale) (F := fun w => (c_can L).2.1 (((-b_can L : ℝ) : ℂ) * w)) (fun w hw => by
        have hbw : ((-b_can L : ℝ) : ℂ) * w ∈ H := by
          show 0 < (((-b_can L : ℝ) : ℂ) * w).im
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          exact mul_pos hscale hw
        have hm1 : (((a * (-b_can L) : ℝ) : ℂ) * w) = (a : ℂ) * (((-b_can L : ℝ) : ℂ) * w) := by push_cast; ring
        have hqe : q.chart (pt ((a : ℂ) * (((-b_can L : ℝ) : ℂ) * w))) =
            pt (invFunOn φ (leftComponent (canonChord (cmap N1_1.iso_mirror L))) (((-b_can L : ℝ) : ℂ) * w)) :=
          hqa hbw
        dsimp only
        rw [hm1, hqe, congrArg pt ((hinv_eq hbw).trans (hFeqL _ hbw).symm)])
    -- Wait: `hsub.1` is continuity before applying `mirror`; composing with `N3_2.continuous_mirror` gives continuity of `F_R`!
    have hm_cont := N3_2.continuous_mirror.comp_continuousOn hsub.1
    refine hm_cont.congr fun u hu => ?_
    by_cases h0 : u ≤ 0
    · simp [h0, mirror, atInfinity, pt]
    · by_cases h1 : 1 ≤ u
      · simp [h0, h1, mirror, atInfinity, pole]
      · simp only [h0, h1, ↓reduceIte, Function.comp_apply]
        have huo : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge h0, lt_of_not_ge h1⟩
        have hcH : value (c.run u) ∈ H := by
          have hcl := (hSCp c hC).1.2.2.2.1 ⟨u, hu, rfl⟩
          have hne : c.run u ≠ pole := fun hp => by
            have := (hSCp c hC).1.1 hu ⟨zero_le_one, le_rfl⟩ (hp.trans (hSCp c hC).1.2.2.1.symm)
            linarith [huo.2]
          rcases sph_eq_pole_or_pt (c.run u) with hp | ⟨w, hw'⟩
          · exact absurd hp hne
          · rw [hw']; show w ∈ H
            rcases (pt_mem_closure_half_iff.1 (hw' ▸ hcl)).lt_or_eq with hwpos | hw0
            · exact hwpos
            · exfalso
              have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simp [hw0])
              rcases lt_trichotomy w.re 0 with hneg | hz0 | hpos
              · exact Set.disjoint_left.1 (hSCp c hC).2.1 ⟨u, hu, by rw [hw', hwr]; rfl⟩ (by show 0 < -1 * w.re; linarith)
              · have := (hSCp c hC).1.1 hu ⟨le_rfl, zero_le_one⟩ ((by rw [hw', hwr, hz0]; rfl : c.run u = pt 0).trans (hSCp c hC).1.2.1.symm)
                linarith [huo.1]
              · exact Set.disjoint_left.1 (hSCp c hC).2.2 ⟨u, hu, by rw [hw', hwr]; rfl⟩ (by show 0 < 1 * w.re; linarith)
        simp only [F_R, hcH, ↓reduceIte]; rfl
  let Φ_R : Curve → Curve → Curve := fun L c =>
    if h : L ∈ SL ∧ c ∈ SC then
      Curve.ofRaw ⟨fun u => if (u : ℝ) ≤ 0 then pt 0 else if 1 ≤ (u : ℝ) then pole
        else pt (F_R L (value (c.run u))),
        (hcont L h.1 c h.2).comp_continuous continuous_subtype_val Subtype.prop⟩
    else Curve.const pole
  have hΦm : Measurable (Function.uncurry Φ_R) := measurable_curve_transport_on hSLm hSCm hFR_m hcont
  haveI : IsProbabilityMeasure (chordal 2 w₁) := StageLaw.isProbabilityMeasure_chordal two_pos hw₁_ord
  have hKm : Measurable fun L : Curve => (chordal 2 w₁).map (Φ_R L) :=
    measurable_map_fixed (chordal 2 w₁) hΦm
  have hae_eq : ∀ᵐ L ∂μ, (chordal 2 w₁).map (Φ_R L) =
      shoreLaw 2 (.one .right x 1) L (alongRay .right) false true := by
    filter_upwards [hSLae] with L hL
    have hm := good_mirror (hSLp L hL).1 (hSLp L hL).2.1 (hSLp L hL).2.2
    have hη_eq : η_g L = canonChord (cmap N1_1.iso_mirror L) := funext fun t => by simp [η_g, hL]
    obtain ⟨q, φ, hq, hqs, hdom, hφ, a, ha, hqa⟩ :=
      exists_leftUniformizer_of_isSimpleChord (isSimpleChord_canonChord hm.1 hm.2.1 hm.2.2).1
    have hch := (isSimpleChord_canonChord hm.1 hm.2.1 hm.2.2).2
    rw [hch] at hq
    have hφ_eq : EqOn φ (ψ_can L) (leftComponent (canonChord (cmap N1_1.iso_mirror L))) :=
      isLeftUniformizer_unique (isSimpleChord_canonChord hm.1 hm.2.1 hm.2.2).1 hφ (hη_eq ▸ hψ_u L)
    have hinv_eq : EqOn (invFunOn φ (leftComponent (canonChord (cmap N1_1.iso_mirror L))))
        (invFunOn (ψ_can L) (leftComponent (canonChord (cmap N1_1.iso_mirror L)))) H := fun w hw => by
      have hmem := (hφ.1.1.symm hφ.1.1.invOn_invFunOn.symm).mapsTo hw
      have h1 : ψ_can L (invFunOn φ (leftComponent (canonChord (cmap N1_1.iso_mirror L))) w) = w := by
        rw [← hφ_eq hmem]; exact hφ.1.1.invOn_invFunOn.2 hw
      conv_rhs => rw [← h1]
      exact ((hη_eq ▸ hψ_c L).2.invOn_invFunOn.1 hmem).symm
    obtain ⟨_, bL, -, -, -, -, -, -, hbL_spec, -, -⟩ :=
      exists_leftUniformizer_inv_ext (hη_g_sc L) (hψ_u L)
    obtain ⟨hlim_b, hneg_b, -⟩ := hbL_spec (-x) (neg_lt_zero.2 hx)
    haveI : (𝓝[leftComponent (η_g L)] ((-x : ℝ) : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (ofReal_mem_closure_leftComponent (hη_g_sc L) (neg_lt_zero.2 hx))
    have hb_eq : b_can L = bL (-x) := by simp only [b_can, hlim_b.limUnder_eq, Complex.ofReal_re]
    have hlim_b' : Tendsto (ψ_can L) (𝓝[leftComponent (canonChord (cmap N1_1.iso_mirror L))] ((-x : ℝ) : ℂ))
        (𝓝 (b_can L : ℂ)) := by rw [hb_eq, ← hη_eq]; exact hlim_b
    rw [shoreLaw_right_eq_inChart_mirror hx (hSLp L hL).1 (hSLp L hL).2.1 (hSLp L hL).2.2
      (isSimpleChord_canonChord hm.1 hm.2.1 hm.2.2).1 hch (hη_eq ▸ hψ_u L) hq hqs hdom ha
      (fun w hw => (hqa hw).trans (congrArg pt (hinv_eq hw))) (hb_can_neg L) hlim_b']
    have hscale : 0 < -b_can L := neg_pos.2 (hb_can_neg L)
    have hwdil_eq : Word.one .left (b_can L) 1 = N61_1.wdil (-b_can L) w₁ := by
      simp [w₁, Word.one, Side.select, N61_1.wdil]
    have hqc : ContinuousOn (q.chart ∘ dilation a) (closure half) :=
      hq.2.2.2.2.1.1.1.2.comp (N17_2Rev.continuous_dilation ha).continuousOn (N15_6P.dil_closure ha)
    have hdc := N17_2Rev.continuous_dilation hscale
    rw [hwdil_eq, N61_1.chordal_wdil' two_pos hw₁_ord hscale, inChart,
      AEMeasurable.map_map_of_aemeasurable hcm_meas.aemeasurable
        (by
          rw [← N61_1.chordal_wdil' two_pos hw₁_ord hscale]
          exact N14_1.aemeasurable_map_chordal two_pos (N61_1.ordered_wdil hscale hw₁_ord) hqc),
      AEMeasurable.map_map_of_aemeasurable
        (hcm_meas.comp_aemeasurable (by
          rw [← N61_1.chordal_wdil' two_pos hw₁_ord hscale]
          exact N14_1.aemeasurable_map_chordal two_pos (N61_1.ordered_wdil hscale hw₁_ord) hqc))
        (N17_2Chart.continuous_mapCurve hdc).measurable.aemeasurable]
    refine Measure.map_congr ?_
    filter_upwards [hSCae] with c hC
    simp only [Φ_R, hL, hC, and_self, ↓reduceDIte, Function.comp_apply]
    have hFeqL : ∀ w ∈ H, (c_can L).2.1 w = invFunOn (ψ_can L) (leftComponent (canonChord (cmap N1_1.iso_mirror L))) w := by
      intro w hw
      have hmem : (c_can L).2.1 w ∈ leftComponent (η_g L) := by
        have hdom : ((c_can L).dom : Set ℂ) = leftComponent (η_g L) := (hc_p.1 L (mem_univ L)).2.1
        rw [← hdom]; exact (hc_p.1 L (mem_univ L)).1.inv_mem_dom hw
      have h1 : ψ_can L ((c_can L).2.1 w) = w := by
        rw [← (hc_p.1 L (mem_univ L)).2.2.1 hmem]; exact (hc_p.1 L (mem_univ L)).1.2.2 _ hw
      conv_rhs => rw [← hη_eq, ← h1]
      exact ((hψ_c L).2.invOn_invFunOn.1 hmem).symm
    have hsub := curve_map_eq_canon_transport hm.1 hm.2.1 (hSCp c hC).1 (hSCp c hC).2.1 (hSCp c hC).2.2
      hq hqs (mul_pos ha hscale) (F := fun w => (c_can L).2.1 (((-b_can L : ℝ) : ℂ) * w)) (fun w hw => by
        have hbw : ((-b_can L : ℝ) : ℂ) * w ∈ H := by
          show 0 < (((-b_can L : ℝ) : ℂ) * w).im
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          exact mul_pos hscale hw
        have hm1 : (((a * (-b_can L) : ℝ) : ℂ) * w) = (a : ℂ) * (((-b_can L : ℝ) : ℂ) * w) := by push_cast; ring
        have hqe : q.chart (pt ((a : ℂ) * (((-b_can L : ℝ) : ℂ) * w))) =
            pt (invFunOn φ (leftComponent (canonChord (cmap N1_1.iso_mirror L))) (((-b_can L : ℝ) : ℂ) * w)) :=
          hqa hbw
        dsimp only
        rw [hm1, hqe, congrArg pt ((hinv_eq hbw).trans (hFeqL _ hbw).symm)])
    have hmap_comp : (c.map (dilation (-b_can L))).map (q.chart ∘ dilation a) =
        c.map (q.chart ∘ dilation (a * (-b_can L))) := by
      rw [N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact (hSCp c hC).1.2.2.2.1
        hdc.continuousOn (N15_6P.dil_closure hscale) hqc]
      refine N17_2Chart.map_congr (hSCp c hC).1.2.2.2.1 fun z _ => ?_
      show q.chart (dilation a (dilation (-b_can L) z)) = q.chart (dilation (a * (-b_can L)) z)
      rw [dilation_comp_apply]
    rw [hmap_comp, hsub.2 hsub.1, N1_1.cmap_ofRaw N1_1.iso_mirror]
    congr 1; ext u
    change (if (u : ℝ) ≤ 0 then pt 0 else if 1 ≤ (u : ℝ) then pole
      else pt (F_R L (value (c.run u)))) = mirror (if (u : ℝ) ≤ 0 then pt 0 else if 1 ≤ (u : ℝ) then pole
      else pt ((c_can L).2.1 (((-b_can L : ℝ) : ℂ) * value (c.run u))))
    by_cases h0 : (u : ℝ) ≤ 0
    · simp [h0, mirror, atInfinity, pt]
    · by_cases h1 : 1 ≤ (u : ℝ)
      · simp [h0, h1, mirror, atInfinity, pole]
      · simp only [h0, h1, ↓reduceIte]
        have huo : (u : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_not_ge h0, lt_of_not_ge h1⟩
        have hcH : value (c.run u) ∈ H := by
          have hcl := (hSCp c hC).1.2.2.2.1 ⟨u, u.2, rfl⟩
          have hne : c.run u ≠ pole := fun hp => by
            have := (hSCp c hC).1.1 u.2 ⟨zero_le_one, le_rfl⟩ (hp.trans (hSCp c hC).1.2.2.1.symm)
            linarith [huo.2]
          rcases sph_eq_pole_or_pt (c.run u) with hp | ⟨w, hw'⟩
          · exact absurd hp hne
          · rw [hw']; show w ∈ H
            rcases (pt_mem_closure_half_iff.1 (hw' ▸ hcl)).lt_or_eq with hwpos | hw0
            · exact hwpos
            · exfalso
              have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simp [hw0])
              rcases lt_trichotomy w.re 0 with hneg | hz0 | hpos
              · exact Set.disjoint_left.1 (hSCp c hC).2.1 ⟨u, u.2, by rw [hw', hwr]; rfl⟩ (by show 0 < -1 * w.re; linarith)
              · have := (hSCp c hC).1.1 u.2 ⟨le_rfl, zero_le_one⟩ ((by rw [hw', hwr, hz0]; rfl : c.run u = pt 0).trans (hSCp c hC).1.2.1.symm)
                linarith [huo.1]
              · exact Set.disjoint_left.1 (hSCp c hC).2.2 ⟨u, u.2, by rw [hw', hwr]; rfl⟩ (by show 0 < 1 * w.re; linarith)
        simp only [F_R, hcH, ↓reduceIte]; rfl
  refine ⟨hKm.aemeasurable.congr hae_eq, ?_⟩
  filter_upwards [hae_eq] with L hL
  rw [← hL]
  exact (Measure.isProbabilityMeasure_map_iff (hΦm.comp measurable_prodMk_left).aemeasurable).2 inferInstance

/-! ### Section 5: Measurability of `completedTrace` w.r.t. `wallSigma` and both conditional laws -/

/-- If `η : Ω → ℝ≥0 → ℂ` is everywhere a simple chord (`IsSimpleChord (fun t => η ω t.toNNReal)`),
then `ω ↦ completedTrace (η ω) ⊤` is `wallSigma P η`-measurable! -/
private theorem measurable_completedTrace_wallSigma {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {η : Ω → ℝ≥0 → ℂ}
    (hm : ∀ t : ℝ≥0, Measurable fun ω => η ω t)
    (hsc : ∀ ω, IsSimpleChord (fun t : ℝ => η ω t.toNNReal)) :
    Measurable[wallSigma P η] fun ω => completedTrace (η ω) ⊤ := by
  have hηt : ∀ t : ℝ≥0, Measurable[wallSigma P η] fun ω => η ω t := fun t => by
    intro s hs
    refine ⟨hm t hs, (fun ω => η ω t) ⁻¹' s,
      (le_iSup (fun r : ℝ≥0 => MeasurableSpace.comap (fun ω => η ω r) inferInstance) t) _ ⟨s, hs, rfl⟩,
      Eventually.of_forall fun _ => rfl⟩
  have hreg : ∀ ω, N5_2.Regular (η ω) ⊤ := fun ω => by
    convert regular_of_isSimpleChord (hsc ω) using 1
    funext t; simp
  let raw_η : Ω → RawCurve := fun ω =>
    ⟨fun u => N5_2.ctFun (η ω) ⊤ u,
      (N5_2.continuousOn_ctFun (hreg ω)).comp_continuous continuous_subtype_val Subtype.prop⟩
  have hraw_m : Measurable[wallSigma P η] raw_η := by
    refine @measurable_raw_of_eval Ω (wallSigma P η) raw_η fun u => ?_
    show Measurable[wallSigma P η] fun ω => N5_2.ctFun (η ω) ⊤ u
    by_cases hu1 : (u : ℝ) < 1
    · simp only [N5_2.ctFun, hu1, ↓reduceIte, min_eq_right le_top, ENNReal.toNNReal_coe]
      exact PathMeasurable.measurable_pt.comp (hηt _)
    · simp only [N5_2.ctFun, hu1, ↓reduceIte]
      exact measurable_const
  have heq : (fun ω => completedTrace (η ω) ⊤) = fun ω => Curve.ofRaw (raw_η ω) := funext fun ω => by
    rw [N5_2.completedTrace_eq]; exact N1_2.ofFun_eq_ofRaw fun _ => rfl
  rw [heq]
  exact CurveBorel.continuous_ofRaw.measurable.comp hraw_m

/-- Congruence of `Given` under almost-everywhere equality of the two random variables. -/
private theorem given_congr_ae {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {F F' : Ω → X} {H_cur H' : Ω → Y} {K : X → Measure Y}
    (hG : Given P F H_cur K) (hF : F =ᵐ[P] F') (hH : H_cur =ᵐ[P] H') :
    Given P F' H' K := by
  have hmap : P.map F = P.map F' := Measure.map_congr hF
  refine ⟨hG.1.congr hF, hG.2.1.congr hH, hmap ▸ hG.2.2.1, hmap ▸ hG.2.2.2.1, fun A B hA hB => ?_⟩
  have hev1 : ({ω | F ω ∈ A ∧ H_cur ω ∈ B} : Set Ω) =ᵐ[P] {ω | F' ω ∈ A ∧ H' ω ∈ B} := by
    filter_upwards [hF, hH] with ω h1 h2
    exact propext (by simp [h1, h2])
  have hev2 : (F ⁻¹' A : Set Ω) =ᵐ[P] (F' ⁻¹' A : Set Ω) := by
    filter_upwards [hF] with ω h1
    exact propext (by simp [h1])
  rw [← measure_congr hev1, hG.2.2.2.2 A B hA hB, Measure.restrict_congr_set hev2]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hF] with ω h1
  rw [h1]

/-- Reflection of a regular curve commutes with `completedTrace · ⊤`. -/
private theorem completedTrace_reflectC {η : ℝ≥0 → ℂ} (hreg : N5_2.Regular η ⊤) :
    completedTrace (fun t => LP.reflectC (η t)) ⊤ = cmap N1_1.iso_mirror (completedTrace η ⊤) := by
  have hreg' : N5_2.Regular (fun t => LP.reflectC (η t)) ⊤ := by
    refine ⟨LP.continuous_reflectC.comp_continuousOn hreg.1, fun _ => ?_⟩
    have h2 : Tendsto η atTop (Filter.comap ((↑) : ℂ → OnePoint ℂ) (𝓝 (OnePoint.infty : OnePoint ℂ))) :=
      tendsto_comap_iff.2 (hreg.2 rfl)
    rw [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact] at h2
    have hinf : Tendsto (fun t => ‖LP.reflectC (η t)‖) atTop atTop :=
      (tendsto_norm_cocompact_atTop.comp h2).congr fun t => by simp [LP.reflectC]
    have hcob : Tendsto (fun t => LP.reflectC (η t)) atTop (Filter.cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact]; exact tendsto_norm_atTop_iff_cobounded.1 hinf
    rw [← Filter.coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty] at hcob
    exact tendsto_comap_iff.1 hcob
  let p : RawCurve := ⟨fun u => N5_2.ctFun η ⊤ u,
    (N5_2.continuousOn_ctFun hreg).comp_continuous continuous_subtype_val Subtype.prop⟩
  let p' : RawCurve := ⟨fun u => N5_2.ctFun (fun t => LP.reflectC (η t)) ⊤ u,
    (N5_2.continuousOn_ctFun hreg').comp_continuous continuous_subtype_val Subtype.prop⟩
  have hp : completedTrace η ⊤ = Curve.ofRaw p := by
    rw [N5_2.completedTrace_eq]; exact N1_2.ofFun_eq_ofRaw fun _ => rfl
  have hp' : completedTrace (fun t => LP.reflectC (η t)) ⊤ = Curve.ofRaw p' := by
    rw [N5_2.completedTrace_eq]; exact N1_2.ofFun_eq_ofRaw fun _ => rfl
  rw [hp, hp', N1_1.cmap_ofRaw N1_1.iso_mirror p]
  congr 1; ext u
  show N5_2.ctFun (fun t => LP.reflectC (η t)) ⊤ u = mirror (N5_2.ctFun η ⊤ u)
  by_cases hu1 : (u : ℝ) < 1
  · simp [N5_2.ctFun, hu1, mirror, atInfinity, pt, LP.reflectC]
  · simp [N5_2.ctFun, hu1, mirror, atInfinity, pole]

/-- `cmap iso_mirror` is involutive on `Curve`. -/
private theorem cmap_mirror_involutive (c : Curve) :
    cmap N1_1.iso_mirror (cmap N1_1.iso_mirror c) = c := by
  have hc : c = Curve.ofRaw c.rep := (N17_2Chart.ofRaw_rep c).symm
  rw [hc, N1_1.cmap_ofRaw N1_1.iso_mirror, N1_1.cmap_ofRaw N1_1.iso_mirror]
  congr 1; ext u
  exact N1_1.mirror_mirror (c.rep u)

/-- Helper: if `N` is `P`-null, then for `P`-a.e. `ω₀`, `condExpKernel P 𝓦 ω₀ N = 0`. -/
private theorem ae_condExpKernel_null {Ω : Type} {𝓦 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (h𝓦 : 𝓦 ≤ mΩ)
    {N : Set Ω} (hNm : MeasurableSet N) (hN0 : P N = 0) :
    ∀ᵐ ω₀ ∂P, condExpKernel P 𝓦 ω₀ N = 0 := by
  have h1 : ∫⁻ ω₀, condExpKernel P 𝓦 ω₀ N ∂P = 0 := by
    have h2 := setLIntegral_condExpKernel' (P := P) h𝓦 (@MeasurableSet.univ Ω 𝓦) hNm
    simpa [hN0] using h2
  exact (lintegral_eq_zero_iff ((Kernel.measurable_coe (condExpKernel P 𝓦) hNm).mono h𝓦 le_rfl)).1 h1

/-- Any `𝓦`-measurable `ℂ`-valued random variable is a.s. constant equal to `f ω₀` under
`condExpKernel P 𝓦 ω₀`, for `P`-a.e. `ω₀`. -/
private theorem ae_condExpKernel_eq_of_measurable {Ω : Type} {𝓦 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (h𝓦 : 𝓦 ≤ mΩ) {f : Ω → ℂ} (hf : Measurable[𝓦] f) :
    ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂(condExpKernel P 𝓦 ω₀), f ω = f ω₀ := by
  let zq : ℚ × ℚ → ℂ := fun q => ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * I
  have hball : ∀ (q : ℚ × ℚ) (m : ℕ), ∀ᵐ ω₀ ∂P,
      f ω₀ ∈ ball (zq q) (1 / ((m : ℝ) + 1)) →
        condExpKernel P 𝓦 ω₀ (f ⁻¹' (ball (zq q) (1 / ((m : ℝ) + 1)))ᶜ) = 0 := by
    intro q m
    set S : Set Ω := f ⁻¹' ball (zq q) (1 / ((m : ℝ) + 1))
    have hS : MeasurableSet[𝓦] S := hf isOpen_ball.measurableSet
    have hSc : MeasurableSet Sᶜ := (h𝓦 _ hS).compl
    have hint : ∫⁻ ω₀ in S, condExpKernel P 𝓦 ω₀ Sᶜ ∂P = 0 := by
      have h1 := setLIntegral_condExpKernel' (P := P) h𝓦 hS hSc
      simpa [Set.inter_compl_self] using h1
    have hae : ∀ᵐ ω₀ ∂(P.restrict S), condExpKernel P 𝓦 ω₀ Sᶜ = 0 :=
      (lintegral_eq_zero_iff ((Kernel.measurable_coe (condExpKernel P 𝓦) hSc).mono h𝓦 le_rfl)).1 hint
    rw [ae_restrict_iff' (h𝓦 _ hS)] at hae
    exact hae
  filter_upwards [ae_all_iff.2 fun q => ae_all_iff.2 fun m => hball q m] with ω₀ hω₀
  have hsub : ∀ (q : ℚ × ℚ) (m : ℕ), f ω₀ ∈ ball (zq q) (1 / ((m : ℝ) + 1)) →
      ∀ᵐ ω ∂(condExpKernel P 𝓦 ω₀), f ω ∈ ball (zq q) (1 / ((m : ℝ) + 1)) := fun q m hmem => by
    have h0 := hω₀ q m hmem
    exact measure_eq_zero_iff_ae_notMem.1 h0 |>.mono fun ω hω => by
      simpa using hω
  have hall : ∀ᵐ ω ∂(condExpKernel P 𝓦 ω₀), ∀ (q : ℚ × ℚ) (m : ℕ),
      f ω₀ ∈ ball (zq q) (1 / ((m : ℝ) + 1)) → f ω ∈ ball (zq q) (1 / ((m : ℝ) + 1)) := by
    rw [ae_all_iff]; intro q; rw [ae_all_iff]; intro m
    by_cases hmem : f ω₀ ∈ ball (zq q) (1 / ((m : ℝ) + 1))
    · exact (hsub q m hmem).mono fun ω h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hmem
  filter_upwards [hall] with ω hω
  by_contra hne
  have hd : 0 < dist (f ω) (f ω₀) := dist_pos.2 hne
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < dist (f ω) (f ω₀) / 2 by positivity)
  set r := 1 / ((m : ℝ) + 1)
  have hr : 0 < r := by positivity
  obtain ⟨p, hp⟩ := exists_rat_btwn (show (f ω₀).re - r / 2 < (f ω₀).re + r / 2 by linarith)
  obtain ⟨q', hq'⟩ := exists_rat_btwn (show (f ω₀).im - r / 2 < (f ω₀).im + r / 2 by linarith)
  have hmem0 : f ω₀ ∈ ball (zq (p, q')) r := by
    rw [mem_ball, dist_eq_norm]
    have h1 := Complex.norm_le_abs_re_add_abs_im (f ω₀ - zq (p, q'))
    have hre : |(f ω₀ - zq (p, q')).re| < r / 2 := by
      simp only [zq, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, add_zero]; rw [abs_lt]; constructor <;> linarith
    have him : |(f ω₀ - zq (p, q')).im| < r / 2 := by
      simp only [zq, sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero,
        add_zero, zero_add]; rw [abs_lt]; constructor <;> linarith
    linarith
  have hmem1 : f ω ∈ ball (zq (p, q')) r := hω (p, q') m hmem0
  have htri := dist_triangle (f ω) (zq (p, q')) (f ω₀)
  rw [dist_comm (zq (p, q')) (f ω₀)] at htri
  have h1 : dist (f ω) (zq (p, q')) < r := mem_ball.1 hmem1
  have h2 : dist (f ω₀) (zq (p, q')) < r := mem_ball.1 hmem0
  linarith

/-- **Strict left conditional law** for `w = Word.one .right x 1` (`x > 0`). -/
theorem pair_given_left_strict {x : ℝ} (hx : 0 < x) :
    let w := Word.one .right x 1
    Given (N14_1.pairLaw 2 w) Prod.snd Prod.fst
      (fun y => shoreLaw 2 w (alongRay .left) y true false) := by
  intro w
  set wL := w.more 0 2
  set P := wL.field 2
  have hw : w.legal := N14_3.legal_one_right hx.le (by norm_num)
  have hwR : (w.more 2 0).legal := N14_1.legal_more' hw zero_le_two le_rfl
  have hord2 : ordinary (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  haveI : IsProbabilityMeasure P := N14_1.isProb_field w
  obtain ⟨D, hDb, hDj, hDh, hDθ₁, hDθ₂, hDη₁, hDη₂⟩ := exists_flowPair_one_right hx
  have hin := ae_mem_leftComponent_of_disjointFlowPair2 D
  -- Apply `exists_isCouplingCharFun_of_disjointFlowPair2` with `nL = 0`, `ρL = ![0]`, `mkXL = ![0]`
  obtain ⟨η₁', η₂', ψ_L, c, hc, hγ_hm, hae', hm₁', hm₂', hγ_m, hgood_full, hgood', hxL_m, hxL_ord, hX_int, hcf⟩ :=
    exists_isCouplingCharFun_of_disjointFlowPair2 D hin (nL := 0) (ρL := ![0])
      (mkXL := fun _ _ => ![0])
      (fun _ _ _ _ _ _ => ⟨measurable_const, fun _ => ⟨rfl, fun i j _ => by fin_cases i; fin_cases j; exact le_rfl⟩⟩)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ i hρi => absurd (by fin_cases i; rfl) hρi)
      (fun η₁' η₂' ψ_L c r hr U_dr E_c hη₁ hψ hcc hcdom hcfwd hUc hU0 hUe hEc_c hEc_eq => by
        refine ⟨∅, finite_empty, fun t ht _ => ?_⟩
        set s : ℝ≥0 := (capClock (fun u : ℝ => if u ≤ 0 then 0 else ψ_L (η₂' u.toNNReal)) (r : ℝ)).toNNReal
        obtain ⟨y, hy0, -, -, hEl⟩ := extendFrom_fwdMapInv_eq_of_lt_chartAL hUc hU0 s.coe_nonneg ht
        obtain ⟨E_c', b_L, hEc'_c, hEc'_inv, -, -, -, -, -, hsurj, -⟩ :=
          exists_leftUniformizer_inv_ext hη₁ hψ
        have hEc_eq' : EqOn E_c E_c' Hbar := by
          have h1 : EqOn E_c E_c' H := fun z hz => by
            rw [hEc_eq hz, hEc'_inv hz]
            have hmem : c.2.1 z ∈ leftComponent (fun u : ℝ => η₁' u.toNNReal) := by
              rw [← hcdom]; exact hcc.inv_mem_dom hz
            have hf : ψ_L (c.2.1 z) = z := by rw [← hcfwd hmem]; exact hcc.2.2 _ hz
            conv_rhs => rw [← hf]
            exact (hψ.1.1.invOn_invFunOn.1 hmem).symm
          exact eqOn_Hbar_of_H h1 hEc_c hEc'_c
        obtain ⟨xy, hxy_neg, -, hEc'_y⟩ := hsurj (-y) (neg_lt_zero.2 hy0)
        have hval : E_c (extendFrom H (fwdMapInv U_dr s) (t : ℂ)) = (xy : ℂ) := by
          have hneg : ((-y : ℝ) : ℂ) = -(y : ℂ) := Complex.ofReal_neg y
          rw [hEl, ← hneg, hEc_eq' (by simp [Hbar]), hEc'_y]
        rw [hval, Complex.ofReal_re]
        have ht_neg : t < 0 := by
          have haL : WangWu.chartAL U_dr s ≤ 0 := by
            rw [WangWu.chartAL]
            have hle := MartChar.RealFlow.le_rightImg hUc.neg 0 s.coe_nonneg
            change -U_dr s ≤ MartChar.RealFlow.rightImg (fun u => -U_dr u) 0 s at hle
            linarith
          linarith
        refine ⟨?_, ?_⟩
        · rw [hDj]; change xy ∉ N7_1H.marksF wL
          intro hmem
          have hmf : N7_1H.marksF wL = ({0, x} : Finset ℝ) := by
            ext z; rw [← Finset.mem_coe, N7_1H.coe_marksF, N7_1H.mem_marks]
            simp [wL, w, Word.more, Word.one, Side.select]
            tauto
          rw [hmf] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl <;> linarith
        · rw [hDb, hDθ₂, zero_mul, add_zero]
          show wL.heights 2 xy = _
          rw [heights_wL hx xy, if_pos hxy_neg]
          unfold forceBoundaryData
          rw [if_pos ht_neg]
          simp [lam, sleLambda])
  set γ : HField → ℝ → ℂ := fun ω t => if t ≤ 0 then 0 else ψ_L ω (η₂' ω t.toNNReal)
  have hcf' : Coupling.MartMeans.IsCouplingCharFun 2 ![0] ![0] P
      (usualAugmentation (prefixFilt (wallSigma P η₁') (wallSigma_le P η₁') γ
        fun r n k => PocketMeas.measurableSet_prefixEvent (fun ω => (hgood' ω).2.2.2.2.1) hγ_m r n k) P)
      (fun t ω => segDriver (γ ω) t)
      (geomLW (fun t ω => segDriver (γ ω) t) (fun _ => ![0]))
      (geomRW (fun t ω => segDriver (γ ω) t) (fun _ => ![0]))
      (fun ω => capLife (γ ω))
      (fun ω => Chart.chartTransport (hc ω) 1 (D.θ₂ * chiC 2) (chiC 2) (D.h ω)) := hcf
  obtain ⟨-, G, hGm, hPG, N, 𝓖, W', VL', VR', B', hlife, hNm, hN0, hWeq, hae_ev⟩ :=
    exists_ae_isIntegratedSLEEvolution_of_charFun_pos (κ := 2) two_pos
      (nL := 0) (nR := 0) (ρL := ![0]) (ρR := ![0])
      (fun m => by fin_cases m; norm_num) (fun m => by fin_cases m; norm_num)
      (wallSigma_le P η₁') (fun ω => (hgood' ω).2.2.2.2.1) hγ_m
      (fun ω => (hgood' ω).2.2.2.2.2.1)
      measurable_const measurable_const (fun _ => rfl) (fun _ => rfl)
      (fun _ i j _ => by fin_cases i; fin_cases j; exact le_rfl)
      (fun _ i j _ => by fin_cases i; fin_cases j; exact le_rfl) hX_int hcf'
  haveI : StandardBorelSpace G := hGm.standardBorel
  haveI : IsProbabilityMeasure (condSub P G) :=
    isProbabilityMeasure_condSub hGm (by rw [hPG]; exact one_ne_zero)
  set F : HField → Curve := fun ω => completedTrace (η₁' ω) ⊤
  set H_cur : HField → Curve := fun ω => completedTrace (η₂' ω) ⊤
  have hF_𝓦 : Measurable[wallSigma P η₁'] F :=
    measurable_completedTrace_wallSigma hm₁' (fun ω => (hgood' ω).1)
  have hH_m : Measurable H_cur :=
    (measurable_completedTrace_wallSigma (P := P) hm₂' (fun ω =>
      isSimpleChord_of_nnreal (hgood_full ω).2.1 (hgood_full ω).2.2.2.1 (hgood_full ω).2.2.2.2.2.1
        (hgood_full ω).2.2.2.2.2.2.2.1 (hgood_full ω).2.2.2.2.2.2.2.2.2)).mono
      (wallSigma_le P η₂') le_rfl
  have hF_ae : F =ᵐ[P] N14_1.pathR 2 w := by
    filter_upwards [hae', D.hae, hDη₁] with ω h1 h2 h3
    have e : η₁' ω = D.η₁ ω := funext fun t => (h1 t).1
    show completedTrace (η₁' ω) ⊤ = N14_1.pathR 2 w ω
    rw [e, ← h2.1, h3]
  have hH_ae : H_cur =ᵐ[P] N14_1.pathL 2 w := by
    filter_upwards [hae', D.hae, hDη₂] with ω h1 h2 h3
    have e : η₂' ω = D.η₂ ω := funext fun t => (h1 t).2
    show completedTrace (η₂' ω) ⊤ = N14_1.pathL 2 w ω
    rw [e, ← h2.2.1, h3]
  have hmapR : P.map F = chordal 2 (w.more 2 0) := by
    rw [Measure.map_congr hF_ae, ← (N14_1.pair_marginals two_pos hw.1).2, N14_1.pairLaw,
      Measure.map_map measurable_snd ((N14_1.measurable_pathL two_pos hw.1).prodMk
        (N14_1.measurable_pathR two_pos hw.1))]
    rfl
  have hgoodR_ae : ∀ᵐ R ∂P.map F,
      N4_5I.Good R ∧ Disjoint R.realTrace Side.left.ray ∧ Disjoint R.realTrace Side.right.ray := by
    rw [hmapR]
    filter_upwards [N14_1.ae_right_path hord2 hw,
      N14_1.ae_avoid_full hord2 hwR .left (fun r hr => by
        rw [N14_1.cum_more' _ 2 0 .left hr]; show (0 : ℝ) ≤ 2 + ∑ i : Fin 0, _; simp),
      N14_1.ae_avoid_full hord2 hwR .right (fun r hr => by
        rw [N14_1.cum_more' _ 2 0 .right hr]
        change 0 ≤ 0 + ∑ i : Fin 1, (if |([(x, (1 : ℝ))].get i).1| ≤ r then ([(x, (1 : ℝ))].get i).2 else 0)
        rw [Fin.sum_univ_one]; dsimp; split_ifs <;> norm_num)] with R h1 h2 h3
    exact ⟨h1.1, h2, h3⟩
  obtain ⟨hKm, hKp⟩ := aemeasurable_shoreLaw_left hx hgoodR_ae
  have hN_ker := ae_condExpKernel_null (P := condSub P G) (𝓦 := MeasurableSpace.comap Subtype.val (wallSigma P η₁'))
    (MeasurableSpace.comap_mono (wallSigma_le P η₁')) hNm hN0
  have hmap_val : (condSub P G).map Subtype.val = P := by
    have hGc : P Gᶜ = 0 := (prob_compl_eq_zero_iff hGm).2 hPG
    ext s hs
    rw [Measure.map_apply measurable_subtype_coe hs, condSub, Measure.smul_apply, hPG, inv_one, one_smul,
      Measure.comap_apply Subtype.val Subtype.val_injective (fun t ht => hGm.subtype_image ht) _
        (measurable_subtype_coe hs), Subtype.image_preimage_coe, inter_comm,
      measure_inter_eq_of_compl_zero hGm hGc]
  have hgoodR_ae' : ∀ᵐ R ∂P.map F, N4_5I.Good R ∧ Disjoint R.realTrace Side.left.ray :=
    hgoodR_ae.mono fun _ h => ⟨h.1, h.2.1⟩
  have hFgood_G' : ∀ᵐ ω₀ : G ∂(condSub P G),
      N4_5I.Good (F ω₀) ∧ Disjoint (F ω₀).realTrace Side.left.ray :=
    ae_of_ae_map measurable_subtype_coe.aemeasurable (hmap_val.symm ▸
      ae_of_ae_map (hF_𝓦.mono (wallSigma_le P η₁') le_rfl).aemeasurable hgoodR_ae')
  have hη₁_ker : ∀ᵐ ω₀ : G ∂(condSub P G),
      ∀ᵐ ω : G ∂(condExpKernel (condSub P G) (MeasurableSpace.comap Subtype.val (wallSigma P η₁')) ω₀),
        ∀ t : ℝ≥0, η₁' ω t = η₁' ω₀ t := by
    have hrat : ∀ r : ℚ, ∀ᵐ ω₀ : G ∂(condSub P G),
        ∀ᵐ ω : G ∂(condExpKernel (condSub P G) (MeasurableSpace.comap Subtype.val (wallSigma P η₁')) ω₀),
          η₁' ω (Real.toNNReal (r : ℝ)) = η₁' ω₀ (Real.toNNReal (r : ℝ)) := fun r => by
      have hm0 : Measurable[wallSigma P η₁'] fun ω => η₁' ω (Real.toNNReal (r : ℝ)) := fun s hs =>
        ⟨hm₁' (Real.toNNReal (r : ℝ)) hs, (fun ω => η₁' ω (Real.toNNReal (r : ℝ))) ⁻¹' s,
          (le_iSup (fun t : ℝ≥0 => MeasurableSpace.comap (fun ω => η₁' ω t) inferInstance)
            (Real.toNNReal (r : ℝ))) _ ⟨s, hs, rfl⟩,
          Eventually.of_forall fun _ => rfl⟩
      exact ae_condExpKernel_eq_of_measurable (MeasurableSpace.comap_mono (wallSigma_le P η₁'))
        (hm0.comp (comap_measurable Subtype.val))
    filter_upwards [ae_all_iff.2 hrat] with ω₀ hω₀
    filter_upwards [ae_all_iff.2 hω₀] with ω hω t
    have hd : Dense (Set.range fun q : ℚ => Real.toNNReal (q : ℝ)) := denseRange_rat_toNNReal
    exact Continuous.ext_on hd (hgood_full ω).1 (hgood_full ω₀).1 (by rintro _ ⟨r, rfl⟩; exact hω r) |> fun h =>
      congrFun h t
  have hγ_tr : ∀ ω, Tendsto (pt ∘ fun t : ℝ≥0 => γ ω t) atTop (𝓝 pole) := fun ω => by
    have hinf2 : Tendsto (fun t : ℝ≥0 => ‖η₂' ω t‖) atTop atTop := by
      have h2 : Tendsto (η₂' ω) atTop (Filter.comap ((↑) : ℂ → OnePoint ℂ) (𝓝 (OnePoint.infty : OnePoint ℂ))) :=
        tendsto_comap_iff.2 (hgood_full ω).2.2.2.1
      rw [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact] at h2
      exact tendsto_norm_cocompact_atTop.comp h2
    have hlim_ψ : Tendsto (fun t : ℝ≥0 => ‖ψ_L ω (η₂' ω t)‖) atTop atTop :=
      (hgood' ω).2.1.1.2.2.2.comp (tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 hinf2,
        tendsto_principal.2 (eventually_gt_atTop (0 : ℝ≥0) |>.mono fun t ht => (hgood' ω).2.2.2.2.2.2 t ht)⟩)
    have hlim_γ : Tendsto (fun t : ℝ≥0 => ‖γ ω t‖) atTop atTop :=
      hlim_ψ.congr' (eventually_gt_atTop (0 : ℝ≥0) |>.mono fun t ht => by simp [γ, not_le.2 (show (0 : ℝ) < t from ht)])
    have hcob : Tendsto (fun t : ℝ≥0 => γ ω t) atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact]; exact tendsto_norm_atTop_iff_cobounded.1 hlim_γ
    rw [← Filter.coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty] at hcob
    exact tendsto_comap_iff.1 hcob
  have hγ_ct_meas : Measurable fun ω : G => completedTrace (fun t : ℝ≥0 => γ ω t) ⊤ := by
    have hγc : ∀ ω : G, Continuous (fun t : ℝ≥0 => γ ω t) := fun ω =>
      (hgood' ω).2.2.2.2.1.continuousOn.comp_continuous continuous_subtype_val (fun t => NNReal.coe_nonneg t)
    let raw_γ : G → RawCurve := fun ω =>
      ⟨fun u => N5_2.ctFun (fun t : ℝ≥0 => γ ω t) ⊤ u,
        (N5_2.continuousOn_ctFun ⟨(hγc ω).continuousOn, fun _ => hγ_tr ω⟩).comp_continuous
          continuous_subtype_val Subtype.prop⟩
    have hraw_m : Measurable raw_γ := by
      refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
      show Measurable fun ω : G => N5_2.ctFun (fun t : ℝ≥0 => γ ω t) ⊤ u
      by_cases hu1 : (u : ℝ) < 1
      · simp only [N5_2.ctFun, hu1, ↓reduceIte, min_eq_right le_top, ENNReal.toNNReal_coe]
        exact PathMeasurable.measurable_pt.comp ((hγ_m _ (NNReal.coe_nonneg _)).comp measurable_subtype_coe)
      · simp only [N5_2.ctFun, hu1, ↓reduceIte]; exact measurable_const
    have heq : (fun ω : G => completedTrace (fun t : ℝ≥0 => γ ω t) ⊤) = fun ω => Curve.ofRaw (raw_γ ω) :=
      funext fun ω => by rw [N5_2.completedTrace_eq]; exact N1_2.ofFun_eq_ofRaw fun _ => rfl
    rw [heq]; exact CurveBorel.continuous_ofRaw.measurable.comp hraw_m
  have hker : ∀ᵐ ω₀ : G ∂(condSub P G),
      (condExpKernel (condSub P G) (MeasurableSpace.comap (Subtype.val : G → HField) (wallSigma P η₁')) ω₀).map
        (H_cur ∘ Subtype.val) = shoreLaw 2 w (alongRay .left) (F ω₀) true false := by
    filter_upwards [hae_ev, hN_ker, hFgood_G', hη₁_ker] with ω₀ hE₀ hN₀ hFg₀ hη₁₀
    set μ₀ := condExpKernel (condSub P G) (MeasurableSpace.comap (Subtype.val : G → HField) (wallSigma P η₁')) ω₀
    haveI : IsProbabilityMeasure μ₀ := inferInstance
    have hWeq₀ : ∀ᵐ ω : G ∂μ₀, ∀ t : ℝ≥0, W' t ω = segDriver (γ ω) t :=
      (measure_eq_zero_iff_ae_notMem.1 hN₀).mono fun ω hω => hWeq ω hω
    set w0 := Word.bare.more 0 0
    have hw0_ord : w0.ordered :=
      ⟨fun i j _ => by
          have hij : i = j := Fin.ext (by have := i.2; have := j.2; dsimp [w0, Word.bare, Word.more] at *; omega)
          rw [hij],
       fun i => by
          have hi : i = ⟨0, by simp [w0, Word.bare, Word.more]⟩ :=
            Fin.ext (by have := i.2; dsimp [w0, Word.bare, Word.more] at *; omega)
          subst hi; exact le_rfl,
       fun i j _ => by
          have hij : i = j := Fin.ext (by have := i.2; have := j.2; dsimp [w0, Word.bare, Word.more] at *; omega)
          rw [hij],
       fun i => by
          have hi : i = ⟨0, by simp [w0, Word.bare, Word.more]⟩ :=
            Fin.ext (by have := i.2; dsimp [w0, Word.bare, Word.more] at *; omega)
          subst hi; exact le_rfl⟩
    have hxL0 : w0.xL = ![0] := by funext i; fin_cases i; rfl
    have hxR0 : w0.xR = ![0] := by funext i; fin_cases i; rfl
    have hρL0 : w0.ρL = ![0] := by funext i; fin_cases i; rfl
    have hρR0 : w0.ρR = ![0] := by funext i; fin_cases i; rfl
    have hE₀' : InteractingSLE.IsIntegratedSLEEvolution 2 w0.xL w0.xR w0.ρL w0.ρR μ₀ 𝓖 W' VL' VR' B' (fun _ => ⊤) := by
      rw [hxL0, hxR0, hρL0, hρR0]; exact hE₀
    have hγ_law : chordal 2 w0 = μ₀.map (fun ω : G => completedTrace (fun t : ℝ≥0 => γ ω t) ⊤) :=
      chordal_eq_map_completedTrace_of_evol (fun ω => (hgood' ω).2.2.2.2.1)
        (fun ω => by simp [γ]) (fun ω u hu => by simp [γ, hu])
        (fun ω u hu => by
          simp only [γ, not_le.2 hu, ↓reduceIte]
          exact (hgood' ω).2.1.1.1.mapsTo ((hgood' ω).2.2.2.2.2.2 u.toNNReal (Real.toNNReal_pos.2 hu)))
        hγ_tr hγ_m hlife hw0_ord hE₀' hWeq₀
    have hbare_ord : Word.bare.ordered := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have hw0_eq : chordal 2 w0 = chordal 2 Word.bare :=
      N14_1.chordal_eq_of_cum two_pos hw0_ord hbare_ord fun s r hr => by
        cases s
        · rw [N14_1.cum_more' _ 0 0 .left hr]; simp [Side.select]
        · rw [N14_1.cum_more' _ 0 0 .right hr]; simp [Side.select]
    rw [hw0_eq] at hγ_law
    obtain ⟨q, φ, hq, hqs, -, hφ, a, ha, hqa⟩ :=
      exists_leftUniformizer_of_isSimpleChord (hgood' ω₀).1
    have hch₀ : chordCurve (fun t : ℝ => η₁' ω₀ t.toNNReal) = F ω₀ := by
      simp only [chordCurve, F, Real.toNNReal_coe]
    have hφ_eq : EqOn φ (ψ_L ω₀) (leftComponent (fun t : ℝ => η₁' ω₀ t.toNNReal)) :=
      isLeftUniformizer_unique (hgood' ω₀).1 hφ (hgood' ω₀).2.1
    have hqa' : EqOn (fun z => q.chart (pt (a * z)))
        (fun z => pt (invFunOn (ψ_L ω₀) (leftComponent (fun t : ℝ => η₁' ω₀ t.toNNReal)) z)) H := fun z hz => by
      rw [hqa hz]
      dsimp only
      have hmem := (hφ.1.1.symm hφ.1.1.invOn_invFunOn.symm).mapsTo hz
      have h1 : ψ_L ω₀ (invFunOn φ (leftComponent (fun t : ℝ => η₁' ω₀ t.toNNReal)) z) = z := by
        rw [← hφ_eq hmem]; exact hφ.1.1.invOn_invFunOn.2 hz
      congr 1
      conv_rhs => rw [← h1]
      exact ((hgood' ω₀).2.1.1.1.invOn_invFunOn.1 hmem).symm
    have hqc : ContinuousOn (q.chart ∘ dilation a) (closure half) :=
      hq.2.2.2.2.1.1.1.2.comp (N17_2Rev.continuous_dilation ha).continuousOn (N15_6P.dil_closure ha)
    rw [shoreLaw_left_eq_inChart_bare hx hFg₀.1 hFg₀.2 (hch₀ ▸ hq) hqs ha, inChart, hγ_law,
      AEMeasurable.map_map_of_aemeasurable
        (hγ_law ▸ N14_1.aemeasurable_map_chordal two_pos hbare_ord hqc) hγ_ct_meas.aemeasurable]
    refine Measure.map_congr ?_
    filter_upwards [hη₁₀] with ω hω
    have hη₁_eq : (fun t : ℝ => η₁' ω t.toNNReal) = fun t : ℝ => η₁' ω₀ t.toNNReal :=
      funext fun t => hω t.toNNReal
    have hψ_eq : EqOn (ψ_L ω) (ψ_L ω₀) (leftComponent (fun t : ℝ => η₁' ω₀ t.toNNReal)) :=
      isLeftUniformizer_unique (hgood' ω₀).1 (hη₁_eq ▸ (hgood' ω).2.1) (hgood' ω₀).2.1
    have hγ_eq : (fun t : ℝ≥0 => γ ω t) = fun t : ℝ≥0 => if (t : ℝ) ≤ 0 then 0 else ψ_L ω₀ (η₂' ω t) := by
      funext t
      rcases (zero_le : (0 : ℝ≥0) ≤ t).eq_or_lt with rfl | htpos
      · simp [γ]
      · simp only [γ, not_le.2 (show (0 : ℝ) < t from htpos), ↓reduceIte, Real.toNNReal_coe]
        exact hψ_eq (hη₁_eq ▸ (hgood' ω).2.2.2.2.2.2 t htpos)
    show H_cur ω = (completedTrace (fun t : ℝ≥0 => γ ω t) ⊤).map (q.chart ∘ dilation a)
    rw [hγ_eq]
    simpa only [Real.toNNReal_coe] using (completedTrace_pocket_map (hgood_full ω₀).1 (hgood_full ω).2.1
      (hgood_full ω₀).2.2.1 (hgood_full ω).2.2.2.1 (hgood_full ω₀).2.2.2.2.1
      (hgood_full ω₀).2.2.2.2.2.2.1 (hgood_full ω).2.2.2.2.2.2.2.1
      (hgood_full ω₀).2.2.2.2.2.2.2.2.1
      (fun t ht => hη₁_eq ▸ (hgood' ω).2.2.2.2.2.2 t ht)
      (hgood' ω₀).2.1 hq hqs ha hqa').symm
  have hGiven := given_of_condExpKernel_map_eq (wallSigma_le P η₁') hGm hPG hF_𝓦 hH_m hKm hKp hker
  have hGiven' := given_congr_ae hGiven hF_ae hH_ae
  exact N14_1.given_map ((N14_1.measurable_pathL two_pos hw.1).prodMk (N14_1.measurable_pathR two_pos hw.1))
    measurable_snd measurable_fst hGiven'

/-- **Strict right conditional law** for `w = Word.one .right x 1` (`x > 0`). -/
theorem pair_given_right_strict {x : ℝ} (hx : 0 < x) :
    let w := Word.one .right x 1
    Given (N14_1.pairLaw 2 w) Prod.fst Prod.snd
      (fun x => shoreLaw 2 w x (alongRay .right) false true) := by
  intro w
  set wL := w.more 0 2
  set P := wL.field 2
  have hw : w.legal := N14_3.legal_one_right hx.le (by norm_num)
  have hwL : wL.legal := N14_1.legal_more' hw le_rfl zero_le_two
  have hord2 : ordinary (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  haveI : IsProbabilityMeasure P := N14_1.isProb_field w
  obtain ⟨D, hDb, hDj, hDh, hDθ₁, hDθ₂, hDη₁, hDη₂⟩ := exists_flowPair_one_right hx
  set D' := D.reflect
  have hin := ae_mem_leftComponent_of_disjointFlowPair2 D'
  let mkXL : (ℝ → ℂ) → (ℂ → ℂ) → Fin 2 → ℝ := fun η₁R ψ_L =>
    ![0, (limUnder (𝓝[leftComponent η₁R] ((-x : ℝ) : ℂ)) ψ_L).re]
  have hmkXL_val : ∀ {η₁R : ℝ → ℂ} {ψ_L : ℂ → ℂ} (hη₁ : IsSimpleChord η₁R) (hψ : IsLeftUniformizer η₁R ψ_L)
      {b_L : ℝ → ℝ} (hb : Tendsto ψ_L (𝓝[leftComponent η₁R] ((-x : ℝ) : ℂ)) (𝓝 (b_L (-x) : ℂ))),
      mkXL η₁R ψ_L 1 = b_L (-x) := by
    intro η₁R ψ_L hη₁ _ b_L hb
    haveI : (𝓝[leftComponent η₁R] ((-x : ℝ) : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (ofReal_mem_closure_leftComponent hη₁ (neg_lt_zero.2 hx))
    show (limUnder (𝓝[leftComponent η₁R] ((-x : ℝ) : ℂ)) ψ_L).re = b_L (-x)
    rw [hb.limUnder_eq]; rfl
  have hmkXL_meas : ∀ (𝓦 : MeasurableSpace HField) (η₁' : HField → ℝ → ℂ) (ψ_L : HField → ℂ → ℂ),
      (∀ z, MeasurableSet[𝓦] {ω | z ∈ leftComponent (η₁' ω)}) →
      (∀ z, Measurable[𝓦] ({ω | z ∈ leftComponent (η₁' ω)}.indicator fun ω => ψ_L ω z)) →
      (∀ ω, IsSimpleChord (η₁' ω) ∧ IsLeftUniformizer (η₁' ω) (ψ_L ω)) →
      Measurable[𝓦] (fun ω => mkXL (η₁' ω) (ψ_L ω)) ∧
      ∀ ω, mkXL (η₁' ω) (ψ_L ω) 0 = 0 ∧ Antitone (mkXL (η₁' ω) (ψ_L ω)) := by
    intro 𝓦 η₁' ψ_L hCm hψm hall
    letI : MeasurableSpace HField := 𝓦
    have h1m : Measurable (fun ω => (limUnder (𝓝[leftComponent (η₁' ω)] ((-x : ℝ) : ℂ)) (ψ_L ω)).re) := by
      let zk : ℕ → ℂ := fun k => ((-x : ℝ) : ℂ) + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * I
      refine measurable_of_tendsto_metrizable
        (f := fun k ω => (({ω' | zk k ∈ leftComponent (η₁' ω')}.indicator fun ω' => ψ_L ω' (zk k)) ω).re)
        (fun k => Complex.continuous_re.measurable.comp (hψm (zk k))) ?_
      rw [tendsto_pi_nhds]
      intro ω
      obtain ⟨_, bL, -, -, -, -, -, -, hbL_spec, -, -⟩ :=
        exists_leftUniformizer_inv_ext (hall ω).1 (hall ω).2
      obtain ⟨hlim, -, -⟩ := hbL_spec (-x) (neg_lt_zero.2 hx)
      haveI : (𝓝[leftComponent (η₁' ω)] ((-x : ℝ) : ℂ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (ofReal_mem_closure_leftComponent (hall ω).1 (neg_lt_zero.2 hx))
      rw [hlim.limUnder_eq, Complex.ofReal_re]
      obtain ⟨δ, hδ, hnear⟩ := mem_leftComponent_of_near_neg (hall ω).1 (neg_lt_zero.2 hx)
      have hzk_lim : Tendsto zk atTop (𝓝[leftComponent (η₁' ω)] ((-x : ℝ) : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h1 : Tendsto (fun k : ℕ => ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * I) atTop (𝓝 0) := by
            simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
              tendsto_one_div_add_atTop_nhds_zero_nat).mul_const I
          simpa [zk] using tendsto_const_nhds.add h1
        · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
          refine eventually_atTop.2 ⟨N, fun k hk => hnear (zk k)
            (by show 0 < (zk k).im
                simp only [zk, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
                  Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
                positivity) ?_⟩
          rw [dist_eq_norm]; simp only [zk, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1))]
          exact (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (N : ℝ) + 1) (by gcongr)).trans_lt hN
      have h1 := Complex.continuous_re.continuousAt.tendsto.comp (hlim.comp hzk_lim)
      simp only [Complex.ofReal_re] at h1
      refine h1.congr' ?_
      filter_upwards [(tendsto_nhdsWithin_iff.1 hzk_lim).2] with k hk
      rw [indicator_of_mem (show ω ∈ {ω' | zk k ∈ leftComponent (η₁' ω')} from hk)]
      rfl
    refine ⟨measurable_pi_iff.2 fun i => by fin_cases i; exact measurable_const; exact h1m, fun ω => ?_⟩
    obtain ⟨_, bL, -, -, -, -, -, -, hbL_spec, -, -⟩ :=
      exists_leftUniformizer_inv_ext (hall ω).1 (hall ω).2
    obtain ⟨hlim, hneg, -⟩ := hbL_spec (-x) (neg_lt_zero.2 hx)
    have h1 : mkXL (η₁' ω) (ψ_L ω) 1 = bL (-x) := hmkXL_val (hall ω).1 (hall ω).2 hlim
    refine ⟨rfl, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · simp only [Fin.zero_eta, Fin.mk_one, mkXL, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : mkXL (η₁' ω) (ψ_L ω) 1 = (limUnder (𝓝[leftComponent (η₁' ω)] ((-x : ℝ) : ℂ)) (ψ_L ω)).re := rfl
      rw [← this, h1]; exact hneg.le
    · exact absurd hij (by decide)
    · exact le_rfl
  have hmkXL_gap : ∀ (η₁' η₂' : ℝ≥0 → ℂ) (ψ_L : ℂ → ℂ) (c : Chart) (r : ℝ≥0) (hr : 0 < r)
      (U_dr : ℝ → ℝ),
      IsSimpleChord (fun s : ℝ => η₁' s.toNNReal) →
      IsLeftUniformizer (fun s : ℝ => η₁' s.toNNReal) ψ_L →
      Continuous U_dr → U_dr 0 = 0 →
      (∀ u ∈ Icc (0 : ℝ) ((capClock (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂' t.toNNReal)) (r : ℝ)).toNNReal),
        U_dr u = segDriver (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂' t.toNNReal)) u.toNNReal) →
      ∀ i : Fin 2, (![0, 1] : Fin 2 → ℝ) i ≠ 0 →
        -MartChar.RealFlow.rightImg (fun u => -U_dr u) (-(mkXL (fun s : ℝ => η₁' s.toNNReal) ψ_L i))
            ((capClock (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂' t.toNNReal)) (r : ℝ)).toNNReal) -
          U_dr ((capClock (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂' t.toNNReal)) (r : ℝ)).toNNReal) ≤
        WangWu.chartAL U_dr ((capClock (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂' t.toNNReal)) (r : ℝ)).toNNReal) := by
    intro η₁' η₂' ψ_L _ r _ U_dr hη₁ hψ hUc _ _ i hρi
    fin_cases i
    · exact absurd rfl hρi
    · obtain ⟨_, bL, -, -, -, -, -, -, hbL_spec, -, -⟩ := exists_leftUniformizer_inv_ext hη₁ hψ
      obtain ⟨hlim, hneg, -⟩ := hbL_spec (-x) (neg_lt_zero.2 hx)
      set s : ℝ≥0 := (capClock (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂' t.toNNReal)) (r : ℝ)).toNNReal
      dsimp only
      change -MartChar.RealFlow.rightImg (fun u => -U_dr u)
          (-(mkXL (fun s : ℝ => η₁' s.toNNReal) ψ_L 1)) s - U_dr s ≤ WangWu.chartAL U_dr s
      rw [hmkXL_val hη₁ hψ hlim, WangWu.chartAL]
      have hmono := MartChar.RealFlow.rightImg_mono_index hUc.neg s.coe_nonneg
        (show (0 : ℝ) ≤ -bL (-x) by linarith)
      change MartChar.RealFlow.rightImg (fun u => -U_dr u) 0 s ≤
        MartChar.RealFlow.rightImg (fun u => -U_dr u) (-bL (-x)) s at hmono
      linarith
  have hmkXL_bdry : ∀ (η₁' η₂' : ℝ≥0 → ℂ) (ψ_L : ℂ → ℂ) (c : Chart) (r : ℝ≥0) (hr : 0 < r)
      (U_dr : ℝ → ℝ) (E_c : ℂ → ℂ),
      IsSimpleChord (fun s : ℝ => η₁' s.toNNReal) →
      IsLeftUniformizer (fun s : ℝ => η₁' s.toNNReal) ψ_L →
      c.IsConformal → (c.dom : Set ℂ) = leftComponent (fun s : ℝ => η₁' s.toNNReal) →
      EqOn c.1 ψ_L (leftComponent (fun s : ℝ => η₁' s.toNNReal)) →
      Continuous U_dr → U_dr 0 = 0 →
      (∀ u ∈ Icc (0 : ℝ) ((capClock (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂' t.toNNReal)) (r : ℝ)).toNNReal),
        U_dr u = segDriver (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂' t.toNNReal)) u.toNNReal) →
      ContinuousOn E_c Hbar → EqOn E_c c.2.1 H →
      ∃ bad : Set ℝ, bad.Finite ∧
        ∀ t : ℝ, t < WangWu.chartAL U_dr ((capClock (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂' t.toNNReal)) (r : ℝ)).toNNReal) →
          t ∉ bad →
          (E_c (extendFrom H (fwdMapInv U_dr ((capClock (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂' t.toNNReal)) (r : ℝ)).toNNReal)) (t : ℂ))).re ∉ D'.jumps ∧
          D'.b (E_c (extendFrom H (fwdMapInv U_dr ((capClock (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂' t.toNNReal)) (r : ℝ)).toNNReal)) (t : ℂ))).re +
            D'.θ₂ * chiC 2 =
            forceBoundaryData 2 ![0, 1] ![0]
              (fun i => -MartChar.RealFlow.rightImg (fun u => -U_dr u)
                  (-(mkXL (fun s : ℝ => η₁' s.toNNReal) ψ_L i))
                  ((capClock (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂' t.toNNReal)) (r : ℝ)).toNNReal) -
                U_dr ((capClock (fun t : ℝ => if t ≤ 0 then 0 else ψ_L (η₂' t.toNNReal)) (r : ℝ)).toNNReal))
              ![0] t := by
    intro η₁' η₂' ψ_L c r _ U_dr E_c hη₁ hψ hcc hcdom hcfwd hUc hU0 _ hEc_c hEc_eq
    set s : ℝ≥0 := (capClock (fun u : ℝ => if u ≤ 0 then 0 else ψ_L (η₂' u.toNNReal)) (r : ℝ)).toNNReal
    obtain ⟨E_c', b_L, hEc'_c, hEc'_inv, -, -, -, hbL_mono, hbL_spec, hsurj, -⟩ :=
      exists_leftUniformizer_inv_ext hη₁ hψ
    obtain ⟨hb_lim, hb_neg, -⟩ := hbL_spec (-x) (neg_lt_zero.2 hx)
    have hmx1 : mkXL (fun u : ℝ => η₁' u.toNNReal) ψ_L 1 = b_L (-x) := hmkXL_val hη₁ hψ hb_lim
    set v₁ : ℝ := -MartChar.RealFlow.rightImg (fun u => -U_dr u) (-b_L (-x)) s - U_dr s
    refine ⟨{v₁}, Set.finite_singleton v₁, fun t ht htv₁ => ?_⟩
    have hne_v₁ : t ≠ v₁ := fun h => htv₁ (Set.mem_singleton_iff.2 h)
    obtain ⟨y, hy0, -, hyR, hEl⟩ := extendFrom_fwdMapInv_eq_of_lt_chartAL hUc hU0 s.coe_nonneg ht
    have hEc_eq' : EqOn E_c E_c' Hbar := by
      have h1 : EqOn E_c E_c' H := fun z hz => by
        rw [hEc_eq hz, hEc'_inv hz]
        have hmem : c.2.1 z ∈ leftComponent (fun u : ℝ => η₁' u.toNNReal) := by
          rw [← hcdom]; exact hcc.inv_mem_dom hz
        have hf : ψ_L (c.2.1 z) = z := by rw [← hcfwd hmem]; exact hcc.2.2 _ hz
        conv_rhs => rw [← hf]
        exact (hψ.1.1.invOn_invFunOn.1 hmem).symm
      exact eqOn_Hbar_of_H h1 hEc_c hEc'_c
    obtain ⟨xy, hxy_neg, hbL_xy, hEc'_y⟩ := hsurj (-y) (neg_lt_zero.2 hy0)
    have hval : E_c (extendFrom H (fwdMapInv U_dr s) (t : ℂ)) = (xy : ℂ) := by
      have hneg : ((-y : ℝ) : ℂ) = -(y : ℂ) := Complex.ofReal_neg y
      rw [hEl, ← hneg, hEc_eq' (by simp [Hbar]), hEc'_y]
    rw [hval, Complex.ofReal_re]
    have ht_neg : t < 0 := by
      have haL : WangWu.chartAL U_dr s ≤ 0 := by
        rw [WangWu.chartAL]
        have hle := MartChar.RealFlow.le_rightImg hUc.neg 0 s.coe_nonneg
        change -U_dr s ≤ MartChar.RealFlow.rightImg (fun u => -U_dr u) 0 s at hle
        linarith
      linarith
    have h2pi_chi : (2 * Real.pi) * chiC 2 = 2 * lam 2 := by
      have h := neg_two_pi_mul_chiC_two; linarith
    have hD'b : ∀ z : ℝ, D'.b z = -wL.heights 2 (-z) := fun z => by
      show Sec7.FlowReflect.reflData D.b z = _; rw [Sec7.FlowReflect.reflData, hDb]; rfl
    have hD'θ₂ : D'.θ₂ = 2 * Real.pi := by show -D.θ₁ = _; rw [hDθ₁]; ring
    have hD'jumps : D'.jumps = ({0, -x} : Finset ℝ) := by
      show Sec7.FlowReflect.reflJumps D.jumps = _
      rw [Sec7.FlowReflect.reflJumps, hDj]
      have hmf : N7_1H.marksF wL = ({0, x} : Finset ℝ) := by
        ext z; rw [← Finset.mem_coe, N7_1H.coe_marksF, N7_1H.mem_marks]
        simp [wL, w, Word.more, Word.one, Side.select]
        tauto
      change (N7_1H.marksF wL).map (Equiv.neg ℝ).toEmbedding = _
      rw [hmf]; ext z
      simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
        Equiv.coe_toEmbedding, Equiv.neg_apply]
      constructor
      · rintro ⟨a, rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl rfl, neg_zero⟩
        · exact ⟨x, Or.inr rfl, rfl⟩
    -- Compare `t` with `v₁` using monotonicity of `rightImg` and `b_L`!
    rcases lt_or_gt_of_ne hne_v₁ with hlt | hgt
    · have hR_lt : MartChar.RealFlow.rightImg (fun u => -U_dr u) (-b_L (-x)) s <
          MartChar.RealFlow.rightImg (fun u => -U_dr u) y s := by rw [hyR]; simp only [v₁] at hlt; linarith
      have hy_gt : -b_L (-x) < y := by
        by_contra hle
        exact absurd (MartChar.RealFlow.rightImg_mono_index hUc.neg s.coe_nonneg (not_lt.1 hle))
          (not_le.2 hR_lt)
      have hxy_lt : xy < -x := by
        by_contra hge
        rcases (not_lt.1 hge).lt_or_eq with hgt' | heq'
        · have := hbL_mono (neg_lt_zero.2 hx) hxy_neg hgt'; linarith
        · rw [← heq'] at hbL_xy; linarith
      refine ⟨?_, ?_⟩
      · rw [hD'jumps]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; constructor <;> linarith
      · rw [hD'b, hD'θ₂, h2pi_chi, heights_wL hx (-xy), if_neg (by linarith), if_neg (by linarith)]
        unfold forceBoundaryData
        rw [if_pos ht_neg, Finset.sum_filter, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ite_self, zero_add, hmx1]
        have hlt' : t < -MartChar.RealFlow.rightImg (fun u => -U_dr u) (-b_L (-x)) s - U_dr s := hlt
        rw [if_pos hlt']
        simp [lam, sleLambda]; ring
    · have hR_lt : MartChar.RealFlow.rightImg (fun u => -U_dr u) y s <
          MartChar.RealFlow.rightImg (fun u => -U_dr u) (-b_L (-x)) s := by rw [hyR]; simp only [v₁] at hgt; linarith
      have hy_lt : y < -b_L (-x) := by
        by_contra hle
        exact absurd (MartChar.RealFlow.rightImg_mono_index hUc.neg s.coe_nonneg (not_lt.1 hle))
          (not_le.2 hR_lt)
      have hxy_gt : -x < xy := by
        by_contra hle
        rcases (not_lt.1 hle).lt_or_eq with hlt' | heq'
        · have := hbL_mono hxy_neg (neg_lt_zero.2 hx) hlt'; linarith
        · rw [heq'] at hbL_xy; linarith
      refine ⟨?_, ?_⟩
      · rw [hD'jumps]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; constructor <;> linarith
      · rw [hD'b, hD'θ₂, h2pi_chi, heights_wL hx (-xy), if_neg (by linarith), if_pos (by linarith)]
        unfold forceBoundaryData
        rw [if_pos ht_neg, Finset.sum_filter, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ite_self, zero_add, hmx1]
        have hgt' : ¬(t < -MartChar.RealFlow.rightImg (fun u => -U_dr u) (-b_L (-x)) s - U_dr s) := not_lt.2 hgt.le
        rw [if_neg hgt']
        simp [lam, sleLambda]; ring
  obtain ⟨η₁', η₂', ψ_L, c, hc, hγ_hm, hae', hm₁', hm₂', hγ_m, hgood_full, hgood', hxL_m, hxL_ord, hX_int, hcf⟩ :=
    exists_isCouplingCharFun_of_disjointFlowPair2 D' hin (nL := 1) (ρL := ![0, 1])
      (mkXL := mkXL) hmkXL_meas hmkXL_gap hmkXL_bdry
  set γ : HField → ℝ → ℂ := fun ω t => if t ≤ 0 then 0 else ψ_L ω (η₂' ω t.toNNReal)
  set xL : HField → Fin 2 → ℝ := fun ω => mkXL (fun t : ℝ => η₁' ω t.toNNReal) (ψ_L ω)
  have hcf' : Coupling.MartMeans.IsCouplingCharFun 2 ![0, 1] ![0] P
      (usualAugmentation (prefixFilt (wallSigma P η₁') (wallSigma_le P η₁') γ
        fun r n k => PocketMeas.measurableSet_prefixEvent (fun ω => (hgood' ω).2.2.2.2.1) hγ_m r n k) P)
      (fun t ω => segDriver (γ ω) t)
      (geomLW (fun t ω => segDriver (γ ω) t) xL)
      (geomRW (fun t ω => segDriver (γ ω) t) (fun _ => ![0]))
      (fun ω => capLife (γ ω))
      (fun ω => Chart.chartTransport (hc ω) 1 (D'.θ₂ * chiC 2) (chiC 2) (D'.h ω)) := hcf
  obtain ⟨-, G, hGm, hPG, N, 𝓖, W', VL', VR', B', hlife, hNm, hN0, hWeq, hae_ev⟩ :=
    exists_ae_isIntegratedSLEEvolution_of_charFun_pos (κ := 2) two_pos
      (nL := 1) (nR := 0) (ρL := ![0, 1]) (ρR := ![0])
      (fun m => by fin_cases m <;> simp [Finset.sum_filter, Fin.sum_univ_two] <;> norm_num)
      (fun m => by fin_cases m; norm_num)
      (wallSigma_le P η₁') (fun ω => (hgood' ω).2.2.2.2.1) hγ_m
      (fun ω => (hgood' ω).2.2.2.2.2.1)
      hxL_m measurable_const (fun ω => (hxL_ord ω).1) (fun _ => rfl)
      (fun ω => (hxL_ord ω).2) (fun _ i j _ => by fin_cases i; fin_cases j; exact le_rfl) hX_int hcf'
  haveI : StandardBorelSpace G := hGm.standardBorel
  haveI : IsProbabilityMeasure (condSub P G) :=
    isProbabilityMeasure_condSub hGm (by rw [hPG]; exact one_ne_zero)
  have hcm_meas : Measurable (cmap N1_1.iso_mirror) := N1_1.measurable_cmap N1_1.iso_mirror
  set F' : HField → Curve := fun ω => completedTrace (η₁' ω) ⊤
  set H' : HField → Curve := fun ω => completedTrace (η₂' ω) ⊤
  set F : HField → Curve := fun ω => cmap N1_1.iso_mirror (F' ω)
  set H_cur : HField → Curve := fun ω => cmap N1_1.iso_mirror (H' ω)
  have hF_𝓦 : Measurable[wallSigma P η₁'] F :=
    hcm_meas.comp (measurable_completedTrace_wallSigma hm₁' (fun ω => (hgood' ω).1))
  have hH'_m : Measurable H' :=
    (measurable_completedTrace_wallSigma (P := P) hm₂' (fun ω =>
      isSimpleChord_of_nnreal (hgood_full ω).2.1 (hgood_full ω).2.2.2.1 (hgood_full ω).2.2.2.2.2.1
        (hgood_full ω).2.2.2.2.2.2.2.1 (hgood_full ω).2.2.2.2.2.2.2.2.2)).mono
      (wallSigma_le P η₂') le_rfl
  have hH_m : Measurable H_cur := hcm_meas.comp hH'_m
  have hF_ae : F =ᵐ[P] N14_1.pathL 2 w := by
    filter_upwards [hae', D.hae, hDη₂] with ω h1 h2 h3
    have e : η₁' ω = fun t => LP.reflectC (D.η₂ ω t) := funext fun t => (h1 t).1
    show cmap N1_1.iso_mirror (completedTrace (η₁' ω) ⊤) = N14_1.pathL 2 w ω
    rw [e, completedTrace_reflectC ⟨h2.2.2.2.1.continuousOn, fun _ => h2.2.2.2.2.2.1⟩,
      cmap_mirror_involutive, ← h2.2.1, h3]
  have hH_ae : H_cur =ᵐ[P] N14_1.pathR 2 w := by
    filter_upwards [hae', D.hae, hDη₁] with ω h1 h2 h3
    have e : η₂' ω = fun t => LP.reflectC (D.η₁ ω t) := funext fun t => (h1 t).2
    show cmap N1_1.iso_mirror (completedTrace (η₂' ω) ⊤) = N14_1.pathR 2 w ω
    rw [e, completedTrace_reflectC ⟨h2.2.2.1.continuousOn, fun _ => h2.2.2.2.2.1⟩,
      cmap_mirror_involutive, ← h2.1, h3]
  have hmapL : P.map F = chordal 2 wL := by
    rw [Measure.map_congr hF_ae, ← (N14_1.pair_marginals two_pos hw.1).1, N14_1.pairLaw,
      Measure.map_map measurable_fst ((N14_1.measurable_pathL two_pos hw.1).prodMk
        (N14_1.measurable_pathR two_pos hw.1))]
    rfl
  have hgoodL_ae : ∀ᵐ L ∂P.map F,
      N4_5I.Good L ∧ Disjoint L.realTrace Side.left.ray ∧ Disjoint L.realTrace Side.right.ray := by
    rw [hmapL]
    filter_upwards [N14_1.ae_left_path hord2 hw,
      N14_1.ae_avoid_full hord2 hwL .left (fun r hr => by
        rw [N14_1.cum_more' _ 0 2 .left hr]; show (0 : ℝ) ≤ 0 + ∑ i : Fin 0, _; simp),
      N14_1.ae_avoid_full hord2 hwL .right (fun r hr => by
        rw [N14_1.cum_more' _ 0 2 .right hr]
        change 0 ≤ 2 + ∑ i : Fin 1, (if |([(x, (1 : ℝ))].get i).1| ≤ r then ([(x, (1 : ℝ))].get i).2 else 0)
        rw [Fin.sum_univ_one]; dsimp; split_ifs <;> norm_num)] with L h1 h2 h3
    exact ⟨h1.1, h2, h3⟩
  obtain ⟨hKm, hKp⟩ := aemeasurable_shoreLaw_right hx hgoodL_ae
  have hN_ker := ae_condExpKernel_null (P := condSub P G) (𝓦 := MeasurableSpace.comap Subtype.val (wallSigma P η₁'))
    (MeasurableSpace.comap_mono (wallSigma_le P η₁')) hNm hN0
  have hmap_val : (condSub P G).map Subtype.val = P := by
    have hGc : P Gᶜ = 0 := (prob_compl_eq_zero_iff hGm).2 hPG
    ext s hs
    rw [Measure.map_apply measurable_subtype_coe hs, condSub, Measure.smul_apply, hPG, inv_one, one_smul,
      Measure.comap_apply Subtype.val Subtype.val_injective (fun t ht => hGm.subtype_image ht) _
        (measurable_subtype_coe hs), Subtype.image_preimage_coe, inter_comm,
      measure_inter_eq_of_compl_zero hGm hGc]
  have hFgood_G' : ∀ᵐ ω₀ : G ∂(condSub P G),
      N4_5I.Good (F ω₀) ∧ Disjoint (F ω₀).realTrace Side.left.ray ∧ Disjoint (F ω₀).realTrace Side.right.ray :=
    ae_of_ae_map measurable_subtype_coe.aemeasurable (hmap_val.symm ▸
      ae_of_ae_map (hF_𝓦.mono (wallSigma_le P η₁') le_rfl).aemeasurable hgoodL_ae)
  have hη₁_ker : ∀ᵐ ω₀ : G ∂(condSub P G),
      ∀ᵐ ω : G ∂(condExpKernel (condSub P G) (MeasurableSpace.comap Subtype.val (wallSigma P η₁')) ω₀),
        ∀ t : ℝ≥0, η₁' ω t = η₁' ω₀ t := by
    have hrat : ∀ r : ℚ, ∀ᵐ ω₀ : G ∂(condSub P G),
        ∀ᵐ ω : G ∂(condExpKernel (condSub P G) (MeasurableSpace.comap Subtype.val (wallSigma P η₁')) ω₀),
          η₁' ω (Real.toNNReal (r : ℝ)) = η₁' ω₀ (Real.toNNReal (r : ℝ)) := fun r => by
      have hm0 : Measurable[wallSigma P η₁'] fun ω => η₁' ω (Real.toNNReal (r : ℝ)) := fun s hs =>
        ⟨hm₁' (Real.toNNReal (r : ℝ)) hs, (fun ω => η₁' ω (Real.toNNReal (r : ℝ))) ⁻¹' s,
          (le_iSup (fun t : ℝ≥0 => MeasurableSpace.comap (fun ω => η₁' ω t) inferInstance)
            (Real.toNNReal (r : ℝ))) _ ⟨s, hs, rfl⟩,
          Eventually.of_forall fun _ => rfl⟩
      exact ae_condExpKernel_eq_of_measurable (MeasurableSpace.comap_mono (wallSigma_le P η₁'))
        (hm0.comp (comap_measurable Subtype.val))
    filter_upwards [ae_all_iff.2 hrat] with ω₀ hω₀
    filter_upwards [ae_all_iff.2 hω₀] with ω hω t
    have hd : Dense (Set.range fun q : ℚ => Real.toNNReal (q : ℝ)) := denseRange_rat_toNNReal
    exact Continuous.ext_on hd (hgood_full ω).1 (hgood_full ω₀).1 (by rintro _ ⟨r, rfl⟩; exact hω r) |> fun h =>
      congrFun h t
  have hγ_tr : ∀ ω, Tendsto (pt ∘ fun t : ℝ≥0 => γ ω t) atTop (𝓝 pole) := fun ω => by
    have hinf2 : Tendsto (fun t : ℝ≥0 => ‖η₂' ω t‖) atTop atTop := by
      have h2 : Tendsto (η₂' ω) atTop (Filter.comap ((↑) : ℂ → OnePoint ℂ) (𝓝 (OnePoint.infty : OnePoint ℂ))) :=
        tendsto_comap_iff.2 (hgood_full ω).2.2.2.1
      rw [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact] at h2
      exact tendsto_norm_cocompact_atTop.comp h2
    have hlim_ψ : Tendsto (fun t : ℝ≥0 => ‖ψ_L ω (η₂' ω t)‖) atTop atTop :=
      (hgood' ω).2.1.1.2.2.2.comp (tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 hinf2,
        tendsto_principal.2 (eventually_gt_atTop (0 : ℝ≥0) |>.mono fun t ht => (hgood' ω).2.2.2.2.2.2 t ht)⟩)
    have hlim_γ : Tendsto (fun t : ℝ≥0 => ‖γ ω t‖) atTop atTop :=
      hlim_ψ.congr' (eventually_gt_atTop (0 : ℝ≥0) |>.mono fun t ht => by simp [γ, not_le.2 (show (0 : ℝ) < t from ht)])
    have hcob : Tendsto (fun t : ℝ≥0 => γ ω t) atTop (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact]; exact tendsto_norm_atTop_iff_cobounded.1 hlim_γ
    rw [← Filter.coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty] at hcob
    exact tendsto_comap_iff.1 hcob
  have hγ_ct_meas : Measurable fun ω : G => completedTrace (fun t : ℝ≥0 => γ ω t) ⊤ := by
    have hγc : ∀ ω : G, Continuous (fun t : ℝ≥0 => γ ω t) := fun ω =>
      (hgood' ω).2.2.2.2.1.continuousOn.comp_continuous continuous_subtype_val (fun t => NNReal.coe_nonneg t)
    let raw_γ : G → RawCurve := fun ω =>
      ⟨fun u => N5_2.ctFun (fun t : ℝ≥0 => γ ω t) ⊤ u,
        (N5_2.continuousOn_ctFun ⟨(hγc ω).continuousOn, fun _ => hγ_tr ω⟩).comp_continuous
          continuous_subtype_val Subtype.prop⟩
    have hraw_m : Measurable raw_γ := by
      refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
      show Measurable fun ω : G => N5_2.ctFun (fun t : ℝ≥0 => γ ω t) ⊤ u
      by_cases hu1 : (u : ℝ) < 1
      · simp only [N5_2.ctFun, hu1, ↓reduceIte, min_eq_right le_top, ENNReal.toNNReal_coe]
        exact PathMeasurable.measurable_pt.comp ((hγ_m _ (NNReal.coe_nonneg _)).comp measurable_subtype_coe)
      · simp only [N5_2.ctFun, hu1, ↓reduceIte]; exact measurable_const
    have heq : (fun ω : G => completedTrace (fun t : ℝ≥0 => γ ω t) ⊤) = fun ω => Curve.ofRaw (raw_γ ω) :=
      funext fun ω => by rw [N5_2.completedTrace_eq]; exact N1_2.ofFun_eq_ofRaw fun _ => rfl
    rw [heq]; exact CurveBorel.continuous_ofRaw.measurable.comp hraw_m
  have hker : ∀ᵐ ω₀ : G ∂(condSub P G),
      (condExpKernel (condSub P G) (MeasurableSpace.comap (Subtype.val : G → HField) (wallSigma P η₁')) ω₀).map
        (H_cur ∘ Subtype.val) = shoreLaw 2 w (F ω₀) (alongRay .right) false true := by
    filter_upwards [hae_ev, hN_ker, hFgood_G', hη₁_ker] with ω₀ hE₀ hN₀ hFg₀ hη₁₀
    set μ₀ := condExpKernel (condSub P G) (MeasurableSpace.comap (Subtype.val : G → HField) (wallSigma P η₁')) ω₀
    haveI : IsProbabilityMeasure μ₀ := inferInstance
    have hWeq₀ : ∀ᵐ ω : G ∂μ₀, ∀ t : ℝ≥0, W' t ω = segDriver (γ ω) t :=
      (measure_eq_zero_iff_ae_notMem.1 hN₀).mono fun ω hω => hWeq ω hω
    obtain ⟨_, bL, -, -, -, -, -, -, hbL_spec, -, -⟩ :=
      exists_leftUniformizer_inv_ext (hgood' ω₀).1 (hgood' ω₀).2.1
    obtain ⟨hb_lim, hb_neg, -⟩ := hbL_spec (-x) (neg_lt_zero.2 hx)
    have hxL1 : xL ω₀ 1 = bL (-x) := hmkXL_val (hgood' ω₀).1 (hgood' ω₀).2.1 hb_lim
    set w1 := Word.one .left (bL (-x)) 1
    set w1s := w1.more 0 0
    have hw1_ord : w1.ordered :=
      ⟨fun i j _ => by
          have hij : i = j := Fin.ext (by have := i.2; have := j.2; dsimp [w1, Word.one, Side.select] at *; omega)
          rw [hij],
       fun i => by
          have hi : i = ⟨0, by simp [w1, Word.one, Side.select]⟩ :=
            Fin.ext (by have := i.2; dsimp [w1, Word.one, Side.select] at *; omega)
          subst hi; exact hb_neg.le,
       fun i => i.elim0, fun i => i.elim0⟩
    have hw1s_ord : w1s.ordered := by
      refine ⟨fun i j hij => ?_, fun i => ?_,
        fun i j _ => by
          have h : i = j := Fin.ext (by have := i.2; have := j.2; dsimp [w1s, w1, Word.more, Word.one, Side.select] at *; omega)
          rw [h],
        fun i => by
          have hi : i = ⟨0, by simp [w1s, w1, Word.more, Word.one, Side.select]⟩ :=
            Fin.ext (by have := i.2; dsimp [w1s, w1, Word.more, Word.one, Side.select] at *; omega)
          subst hi; exact le_rfl⟩
      · fin_cases i <;> fin_cases j
        · exact le_rfl
        · show bL (-x) ≤ 0; exact hb_neg.le
        · exact absurd (Fin.le_iff_val_le_val.1 hij) (by simp [w1, Word.one, Side.select])
        · exact le_rfl
      · fin_cases i
        · exact le_rfl
        · show bL (-x) ≤ 0; exact hb_neg.le
    have hxL_eq : w1s.xL = xL ω₀ := by
      funext i; fin_cases i
      · exact (hxL_ord ω₀).1.symm
      · exact hxL1.symm
    have hρL_eq : w1s.ρL = ![0, 1] := by
      funext i; fin_cases i <;> rfl
    have hxR_eq : w1s.xR = ![0] := by funext i; fin_cases i; rfl
    have hρR_eq : w1s.ρR = ![0] := by funext i; fin_cases i; rfl
    have hE₀' : InteractingSLE.IsIntegratedSLEEvolution 2 w1s.xL w1s.xR w1s.ρL w1s.ρR μ₀ 𝓖 W' VL' VR' B' (fun _ => ⊤) := by
      rw [hxL_eq, hρL_eq, hxR_eq, hρR_eq]; exact hE₀
    have hγ_law : chordal 2 w1s = μ₀.map (fun ω : G => completedTrace (fun t : ℝ≥0 => γ ω t) ⊤) :=
      chordal_eq_map_completedTrace_of_evol (fun ω => (hgood' ω).2.2.2.2.1)
        (fun ω => by simp [γ]) (fun ω u hu => by simp [γ, hu])
        (fun ω u hu => by
          simp only [γ, not_le.2 hu, ↓reduceIte]
          exact (hgood' ω).2.1.1.1.mapsTo ((hgood' ω).2.2.2.2.2.2 u.toNNReal (Real.toNNReal_pos.2 hu)))
        hγ_tr hγ_m hlife hw1s_ord hE₀' hWeq₀
    have hw1s_eq : chordal 2 w1s = chordal 2 w1 :=
      N14_1.chordal_eq_of_cum two_pos hw1s_ord hw1_ord fun s r hr => by
        cases s
        · rw [N14_1.cum_more' _ 0 0 .left hr]; simp [Side.select]
        · rw [N14_1.cum_more' _ 0 0 .right hr]; simp [Side.select]
    rw [hw1s_eq] at hγ_law
    obtain ⟨q, φ, hq, hqs, hdom, hφ, a, ha, hqa⟩ :=
      exists_leftUniformizer_of_isSimpleChord (hgood' ω₀).1
    have hch₀ : chordCurve (fun t : ℝ => η₁' ω₀ t.toNNReal) = cmap N1_1.iso_mirror (F ω₀) := by
      simp only [chordCurve, F, F', Real.toNNReal_coe, cmap_mirror_involutive]
    have hφ_eq : EqOn φ (ψ_L ω₀) (leftComponent (fun t : ℝ => η₁' ω₀ t.toNNReal)) :=
      isLeftUniformizer_unique (hgood' ω₀).1 hφ (hgood' ω₀).2.1
    have hqa' : EqOn (fun z => q.chart (pt (a * z)))
        (fun z => pt (invFunOn (ψ_L ω₀) (leftComponent (fun t : ℝ => η₁' ω₀ t.toNNReal)) z)) H := fun z hz => by
      rw [hqa hz]
      dsimp only
      have hmem := (hφ.1.1.symm hφ.1.1.invOn_invFunOn.symm).mapsTo hz
      have h1 : ψ_L ω₀ (invFunOn φ (leftComponent (fun t : ℝ => η₁' ω₀ t.toNNReal)) z) = z := by
        rw [← hφ_eq hmem]; exact hφ.1.1.invOn_invFunOn.2 hz
      congr 1
      conv_rhs => rw [← h1]
      exact ((hgood' ω₀).2.1.1.1.invOn_invFunOn.1 hmem).symm
    have hqc : ContinuousOn (q.chart ∘ dilation a) (closure half) :=
      hq.2.2.2.2.1.1.1.2.comp (N17_2Rev.continuous_dilation ha).continuousOn (N15_6P.dil_closure ha)
    rw [shoreLaw_right_eq_inChart_mirror hx hFg₀.1 hFg₀.2.1 hFg₀.2.2 (hgood' ω₀).1 hch₀
      (hgood' ω₀).2.1 (hch₀ ▸ hq) hqs hdom ha hqa' hb_neg hb_lim, inChart, hγ_law]
    have hmap_H' : μ₀.map (H' ∘ Subtype.val) =
        (μ₀.map fun ω : G => completedTrace (fun t : ℝ≥0 => γ ω t) ⊤).map (fun c => c.map (q.chart ∘ dilation a)) := by
      rw [AEMeasurable.map_map_of_aemeasurable
        (hγ_law ▸ N14_1.aemeasurable_map_chordal two_pos hw1_ord hqc) hγ_ct_meas.aemeasurable]
      refine Measure.map_congr ?_
      filter_upwards [hη₁₀] with ω hω
      have hη₁_eq : (fun t : ℝ => η₁' ω t.toNNReal) = fun t : ℝ => η₁' ω₀ t.toNNReal :=
        funext fun t => hω t.toNNReal
      have hψ_eq : EqOn (ψ_L ω) (ψ_L ω₀) (leftComponent (fun t : ℝ => η₁' ω₀ t.toNNReal)) :=
        isLeftUniformizer_unique (hgood' ω₀).1 (hη₁_eq ▸ (hgood' ω).2.1) (hgood' ω₀).2.1
      have hγ_eq : (fun t : ℝ≥0 => γ ω t) = fun t : ℝ≥0 => if (t : ℝ) ≤ 0 then 0 else ψ_L ω₀ (η₂' ω t) := by
        funext t
        rcases (zero_le : (0 : ℝ≥0) ≤ t).eq_or_lt with rfl | htpos
        · simp [γ]
        · simp only [γ, not_le.2 (show (0 : ℝ) < t from htpos), ↓reduceIte, Real.toNNReal_coe]
          exact hψ_eq (hη₁_eq ▸ (hgood' ω).2.2.2.2.2.2 t htpos)
      show H' ω = (completedTrace (fun t : ℝ≥0 => γ ω t) ⊤).map (q.chart ∘ dilation a)
      rw [hγ_eq]
      simpa only [Real.toNNReal_coe] using (completedTrace_pocket_map (hgood_full ω₀).1 (hgood_full ω).2.1
        (hgood_full ω₀).2.2.1 (hgood_full ω).2.2.2.1 (hgood_full ω₀).2.2.2.2.1
        (hgood_full ω₀).2.2.2.2.2.2.1 (hgood_full ω).2.2.2.2.2.2.2.1
        (hgood_full ω₀).2.2.2.2.2.2.2.2.1
        (fun t ht => hη₁_eq ▸ (hgood' ω).2.2.2.2.2.2 t ht)
        (hgood' ω₀).2.1 hq hqs ha hqa').symm
    rw [← hmap_H', Measure.map_map hcm_meas (hH'_m.comp measurable_subtype_coe)]
    rfl
  have hGiven := given_of_condExpKernel_map_eq (wallSigma_le P η₁') hGm hPG hF_𝓦 hH_m hKm hKp hker
  have hGiven' := given_congr_ae hGiven hF_ae hH_ae
  exact N14_1.given_map ((N14_1.measurable_pathL two_pos hw.1).prodMk (N14_1.measurable_pathR two_pos hw.1))
    measurable_fst measurable_snd hGiven'

/-- **Strict `Bichord` for the common-field pair law at `κ = 2` and `w = Word.one .right x 1` (`x > 0`).** -/
theorem pairLaw_bichord_strict {x : ℝ} (hx : 0 < x) :
    Bichord 2 (.one .right x 1) (N14_1.pairLaw 2 (.one .right x 1)) :=
  N14_1.pairLaw_bichord_of_conditionals ⟨by norm_num, by norm_num⟩
    (N14_3.legal_one_right hx.le (by norm_num))
    (pair_given_left_strict hx) (pair_given_right_strict hx)

/-- **Strict proof of Node 14.3** (`[propext, Classical.choice, Quot.sound]` only, zero external axioms). -/
theorem n14_3_strict :
    ∃ μ ν, Bichord 2 (.one .right 1 1) μ ∧ Bichord 2 (.one .right 2 1) ν ∧
      μ.map Prod.snd ≠ ν.map Prod.snd :=
  N14_3.n14_3_of_pairLaws (pairLaw_bichord_strict zero_lt_one) (pairLaw_bichord_strict two_pos)

end IGBlueprint.Lib.N14_3Strict