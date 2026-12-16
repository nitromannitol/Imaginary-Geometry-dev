import IGBlueprint.Lib.N2_2Proj
import InteractingSLE.Spec.Coupling.Assembly11
import InteractingSLE.Spec.Coupling.Assembly11BProvider
import InteractingSLE.Spec.Coupling.Locality11
import InteractingSLE.Spec.Coupling.Locality11Gauss
import InteractingSLE.Spec.Coupling.CompactTransfer
import InteractingSLE.Spec.Sec7.LocalExtDGFF

/-!
# Node 2.2, item 6: the reference coupling is an optional hull coupling

On `Ω × 𝒟'(ℍ)` with the law `refμ` of `(ω, href)`, the pulled-back evolution and the field `p ↦ p.2` form an optional
hull coupling of the word (`isOptionalHullCoupling_ref`), by Leo's assembly of Theorem 1.1
(`isOptionalHullCoupling_of_isFamilySampled`):

* the field law: `href` and the coupled field have the same one-dimensional characteristic functions
  (`integral_cexp_href`), hence `href` minus the mean is a zero-boundary GFF;
* sampled at the protected family (`isSampledCoupling_ref`), and family sampled (Leo's
  `isFamilySampled_of_isSampledCoupling`);
* projection independent at the protected family (`isProjIndepCoupling_ref`), hence family local (Leo's
  `isFamilyLocal_of_projCoupling`) and the hulls at the driving stops are local sets (Leo's
  `isLocalSet_hull_of_isFamilyLocal`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito
  LQGMetric LQGMetric.MarkovZB InteractingSLE.GFF InteractingSLE.LocalSets
open SupercriticalConformalCovariance.GM24 (smoothDist)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

theorem measurable_cexp_apply (φ : HTest) :
    Measurable fun x : HField => Complex.exp (Complex.I * (x φ : ℂ)) :=
  Complex.measurable_exp.comp (measurable_const.mul
    (Complex.measurable_ofReal.comp (LQGMetric.measurable_distOn_apply φ)))

/-- **The reference field and the coupled field have the same one-dimensional characteristic functions.** -/
theorem integral_cexp_href (hC : SignedCoupling q w P F X B h) (φ : HTest) :
    ∫ p, Complex.exp (Complex.I * (href hC p φ : ℂ)) ∂(P.prod N2_2Noise.gam) =
      ∫ ω, Complex.exp (Complex.I * (h ω φ : ℂ)) ∂P := by
  have : IsProbabilityMeasure P := hC.1
  have h1 := setIntegral_href hC (isStoppingTime_zero (F := F) (P := P)) (A₀ := Set.univ) MeasurableSet.univ φ
  rw [Set.univ_prod_univ, Measure.restrict_univ, Measure.restrict_univ,
    integral_kexp_eq hC isStoppingTime_zero φ (ilimF_spec hC isStoppingTime_zero φ).2.2] at h1
  rw [h1]
  have e : ∀ ω, Complex.exp (Complex.I * (h ω φ : ℂ)) =
      Complex.exp (Complex.I * ((h ω φ - meanD w q φ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (meanD w q φ : ℂ)) := fun ω => by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [e]
  rw [integral_mul_const, integral_cexp_field hC φ]
  simp only [charGaussian]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The reference coupling is an optional hull coupling of the word.** -/
theorem isOptionalHullCoupling_ref (hC : SignedCoupling q w P F X B h) (hq : 0 < q) :
    IsOptionalHullCoupling q w.xL w.xR w.ρL w.ρR (refμ hC) (filtrationFst F HField)
      (fun t p => drvW X t p.1) (fun i t p => drvL w X i t p.1) (fun i t p => drvR w X i t p.1)
      (fun t p => B t p.1) (fun p => drvζ X p.1) (fun p => p.2) := by
  have hP : IsProbabilityMeasure P := hC.1
  have hE := evol hC
  have hμ1 := refμ_map_fst hC
  have hEμ := IsIntegratedSLEEvolution.fst (X := HField) hμ1 hE
  have hu₀ := mean_ext w q
  have hu₀c : ContinuousOn (w.mean q) H := fun z hz => (hu₀.1 z hz).1.continuousAt.continuousWithinAt
  -- the field law
  have hgff : ∀ u₀' : ℂ → ℝ, IsBoundedHarmonicExtension (forceBoundaryData q w.ρL w.ρR w.xL w.xR)
      (forceJumpSet w.xL w.xR) u₀' →
      IsZBGFFProcess upperHalfPlaneOpens (fun φ (p : Ω × HField) => p.2 φ - ∫ z, u₀' z * φ z) (refμ hC) := by
    intro u₀' hu₀'
    have hc' : ContinuousOn u₀' H := fun z hz => (hu₀'.1 z hz).1.continuousAt.continuousWithinAt
    have hm : ∀ φ : HTest, smoothDist upperHalfPlaneOpens u₀' φ = ∫ z, u₀' z * φ z := fun φ =>
      smoothDist_apply_eq hc' φ
    have h1 := hC.2.1.2.2.1 u₀' hu₀'
    simp_rw [← hm] at h1 ⊢
    refine LocalExt.isZBGFFProcess_of_integral_cexp_eq measurable_snd _ _ h1 fun φ => ?_
    have e : ∀ x : ℝ, Complex.exp (Complex.I * ((x - smoothDist upperHalfPlaneOpens u₀' φ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (x : ℂ)) *
          Complex.exp (-(Complex.I * (smoothDist upperHalfPlaneOpens u₀' φ : ℂ))) := fun x => by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [e, integral_mul_const]
    congr 1
    rw [refμ, integral_map (f := fun a : Ω × HField => Complex.exp (Complex.I * (a.2 φ : ℂ)))
      (measurable_refPair hC).aemeasurable
      ((measurable_cexp_apply φ).comp measurable_snd).aestronglyMeasurable]
    exact integral_cexp_href hC φ
  have hZμ : IsZeroBoundaryGFF upperHalfPlaneOpens
      (fun p : Ω × HField => p.2 - smoothDist upperHalfPlaneOpens (w.mean q)) (refμ hC) :=
    isZeroBoundaryGFF_sub_smoothDist measurable_snd hu₀c (hgff _ hu₀)
  have hharm : IsHarmonicDistOn (smoothDist upperHalfPlaneOpens (w.mean q)) H :=
    isHarmonicDistOn_smoothDist_of hu₀
  -- the family constraints
  obtain ⟨hfamS, hfamL⟩ : IsFamilySampled q w.ρL w.ρR (refμ hC) (filtrationFst F HField)
        (fun t p => drvW X t p.1) (fun i t p => drvL w X i t p.1) (fun i t p => drvR w X i t p.1)
        (fun p => drvζ X p.1) (fun p => p.2) ∧
      IsFamilyLocal (refμ hC) (filtrationFst F HField) (fun t p => drvW X t p.1) (fun p => drvζ X p.1)
        (fun p => p.2 - smoothDist upperHalfPlaneOpens (w.mean q)) := by
    by_cases hseed : ForceWord.ThresholdCondition w.ρL w.ρR 0 w.xL w.xR
    · have hζ0 := ae_zeta_eq_zero_of_threshold hE hseed
      set U0 : Empty → Set ℂ := fun i => i.elim
      set s0 : Empty → Ω → ℝ≥0 := fun i => i.elim
      have hs0 : ∀ i, IsStoppingTime (usualAugmentation F P) fun ω => (s0 i ω : WithTop ℝ≥0) :=
        fun i => i.elim
      have hexh : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < drvζ X ω → ∀ K : Set ℂ, IsCompact K →
          K ⊆ H → Disjoint K (fwdHull (fun r : ℝ => drvW X r.toNNReal ω) t) → ∃ i, K ⊆ U0 i ∧ t ≤ s0 i ω := by
        filter_upwards [hζ0] with ω hω t ht
        rw [hω] at ht
        exact absurd ht not_lt_zero
      have hexhL : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < drvζ X ω → ∀ K : Set ℂ, IsCompact K →
          K ⊆ H → Disjoint K (fwdHull (fun r : ℝ => drvW X r.toNNReal ω) t) → ∀ O : Set ℂ, IsOpen O →
            K ⊆ O → ∃ i, K ⊆ U0 i ∧ U0 i ⊆ O ∧ t ≤ s0 i ω := by
        filter_upwards [hζ0] with ω hω t ht
        rw [hω] at ht
        exact absurd ht not_lt_zero
      exact ⟨isFamilySampled_of_isSampledCoupling hE hq (uExt q w X) (uExt_spec q w X) U0 s0 hs0
          (fun i => i.elim) hexh hμ1 (fun i => i.elim),
        isFamilyLocal_of_projCoupling U0 (fun i => i.elim) (fun i => i.elim) s0 hs0 hexhL hμ1 hharm
          fun i => i.elim⟩
    · obtain ⟨T, hT⟩ := exists_isAnnouncingSeq hE hq hseed
      obtain ⟨s, δ, R, N, hδ, hs, hsafe, hprot, hexh⟩ := N2_2Fam.exists_protFamily hE hq hT
      set U : N2_2Fam.PIdx → Set ℂ := fun i => ballsU i.1.1 with hU
      have hUo : ∀ i, IsOpen (U i) := fun i => isOpen_ballsU _
      have hUK : ∀ i, U i ⊆ ballsK i.1.1 := fun i => ballsU_subset_ballsK _
      have hUH : ∀ i, U i ⊆ H := fun i => (hUK i).trans i.1.2
      have hsafeU : ∀ i, ∀ᵐ ω ∂P, (s i ω : ℝ≥0∞) < drvζ X ω ∧
          Disjoint (U i) (fwdHull (fun r : ℝ => drvW X r.toNNReal ω) (s i ω)) := fun i =>
        (hsafe i).mono fun ω h => ⟨h.1, h.2.mono_left (hUK i)⟩
      have hexhOld : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < drvζ X ω → ∀ K : Set ℂ, IsCompact K →
          K ⊆ H → Disjoint K (fwdHull (fun r : ℝ => drvW X r.toNNReal ω) t) → ∃ i, K ⊆ U i ∧ t ≤ s i ω :=
        hexh.mono fun ω h t ht K hK hKH hdis => by
          obtain ⟨i, h1, -, h3⟩ := h t ht K hK hKH hdis univ isOpen_univ (subset_univ K)
          exact ⟨i, h1, h3⟩
      have hexhL : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < drvζ X ω → ∀ K : Set ℂ, IsCompact K →
          K ⊆ H → Disjoint K (fwdHull (fun r : ℝ => drvW X r.toNNReal ω) t) → ∀ O : Set ℂ, IsOpen O →
            K ⊆ O → ∃ i, K ⊆ U i ∧ U i ⊆ O ∧ t ≤ s i ω :=
        hexh.mono fun ω h t ht K hK hKH hdis O hO hKO => by
          obtain ⟨i, h1, h2, h3⟩ := h t ht K hK hKH hdis O hO hKO
          exact ⟨i, h1, (hUK i).trans h2, h3⟩
      exact ⟨isFamilySampled_of_isSampledCoupling hE hq (uExt q w X) (uExt_spec q w X) U s hs hsafeU
          hexhOld hμ1 fun i => isSampledCoupling_ref hC hq (hUK i) (hs i) (hδ i) (hprot i),
        isFamilyLocal_of_projCoupling U hUo hUH s hs hexhL hμ1 hharm
          fun i => isProjIndepCoupling_ref hC hq (hUo i) (hUK i) i.1.2 (hs i) (hδ i) (hprot i) (hsafe i)⟩
  refine isOptionalHullCoupling_of_isFamilySampled hEμ hq measurable_snd hgff hfamS fun hX τ hτ hτζ => ?_
  have hl := isLocalSet_hull_of_isFamilyLocal hEμ hX hZμ hfamL hτ hτζ
  have hl' := IsLocalSet.add_dist hl hharm
  have e : (fun p : Ω × HField => p.2 - smoothDist upperHalfPlaneOpens (w.mean q) +
      smoothDist upperHalfPlaneOpens (w.mean q)) = fun p => p.2 := funext fun p => sub_add_cancel _ _
  rw [e] at hl'
  exact hl'

end IGBlueprint.Lib.N2_2Integrand
