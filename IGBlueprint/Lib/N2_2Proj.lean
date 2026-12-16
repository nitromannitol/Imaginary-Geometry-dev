import IGBlueprint.Lib.N2_2Samp

/-!
# Node 2.2, item 6: projection independence of the reference coupling at protected stops

Let `s` be a stop protected for the tests supported in a compact `K` avoiding the hull at `s`, `U ⊆ K` open, and
`L = −Δf/2π` with `f ∈ C_c^∞(U)`.

* the active mean of `L` vanishes (Leo's `ae_integral_couplingMean_mul_lapTest_eq_zero`) and so does its mean at time
  `0` (harmonic), hence `I_s(L) = 0`, `E ∫_0^s P(L)² = E I_s(L)² = 0`, and the remaining Green form of `L` is the
  half-plane one: `vcov_s(L, Ξ) = G_ℍ(L, Ξ) = ⟪∇f, covVec_U Ξ⟫` (`IsProt.vcov_lap_eq`, `greenCov_lap`);
* with the kernel of the reference field this is Leo's projection independence at `(U, s)`
  (`isProjIndepCoupling_ref`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito
  LQGMetric LQGMetric.MarkovZB InteractingSLE.GFF InteractingSLE.LocalSets QuantumZipper.K3 QuantumZipper.Thm11Asm

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- The half-plane Green form against a Dirichlet direction. -/
theorem greenCov_lap {V : TopologicalSpace.Opens ℂ} (hV : V ≤ upperHalfPlaneOpens) (f : zsSub (V : Set ℂ))
    (Ξ : HTest) : greenCov (points hWin) (lapTest V f) Ξ = ⟪gradFeat (V : Set ℂ) f.1, covVec (V : Set ℂ) Ξ⟫ := by
  show zeroGFFTestCov QuantumZipper.H (lapTest V f) Ξ = _
  rw [zeroGFFTestCov_eq_inner_covVec isOpen_H subset_rfl, covVec_lapTest hV isOpen_H subset_rfl hV f,
    inner_gradFeat_covVec_eq V.isOpen isOpen_H subset_rfl hV f.2 Ξ]

theorem greenCov_lap_self {V : TopologicalSpace.Opens ℂ} (hV : V ≤ upperHalfPlaneOpens) (f : zsSub (V : Set ℂ)) :
    greenCov (points hWin) (lapTest V f) (lapTest V f) = ‖gradFeat (V : Set ℂ) f.1‖ ^ 2 := by
  rw [greenCov_lap hV f, covVec_lapTest hV V.isOpen hV subset_rfl f, real_inner_self_eq_norm_sq]

section Prot

variable {L : HTest} {σ : Ω → ℝ≥0} {G : Set Ω} {δ R N : ℝ}

/-- **The remaining Green form of a test with vanishing active and initial means** is the half-plane one. -/
theorem IsProt.vcov_lap_eq (hp : IsProt P F q w X B L σ G δ R N) (hC : SignedCoupling q w P F X B h)
    (hq : 0 < q) (hL0 : meanD w q L = 0) (hcm : ∀ᵐ ω ∂P, cmT q w X σ L ω = 0) (Ξ : HTest) :
    ∀ᵐ ω ∂P, vcov P X (stopE σ) L Ξ ω = greenCov (points hWin) L Ξ := by
  have : IsProbabilityMeasure P := hC.1
  have hI0 : ilimF hC hp.stopE_stop L =ᵐ[P] 0 := by
    filter_upwards [hp.cmT_eq hC hq, hcm] with ω h1 h2
    rw [h2, hL0] at h1
    simp only [Pi.zero_apply]
    linarith
  have hEQ : ∫ ω, QfS P X σ L ω ∂P = 0 := by
    rw [← hp.integral_ilimF_sq hC]
    rw [integral_congr_ae (hI0.mono fun ω hω => by simp only [hω, Pi.zero_apply]; ring :
      (fun ω => ilimF hC hp.stopE_stop L ω ^ 2) =ᵐ[P] fun _ => (0 : ℝ))]
    simp
  have hQi : Integrable (QfS P X σ L) P := by
    refine Integrable.of_bound (measurable_QfS hC hp.stopE_stop.measurable' L).aestronglyMeasurable
      (greenCov (points hWin) L L) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (IsProt.QfS_nonneg (P := P) (X := X) σ L ω)]
    exact QfS_le hC σ L ω
  have hQ0 := (integral_eq_zero_iff_of_nonneg (fun ω => IsProt.QfS_nonneg (P := P) (X := X) σ L ω) hQi).1 hEQ
  filter_upwards [hQ0] with ω hω
  set S := below (stopE σ) ω ∩ Ioi 0 with hS
  have hSsub : S ⊆ Ioi 0 := inter_subset_right
  have hint : IntegrableOn (fun u => integrand P X L ω u ^ 2) S := by
    have := integrableOn_mul hC L L ω S hSsub
    simpa only [sq] using this
  have hz : (fun u => integrand P X L ω u ^ 2) =ᵐ[volume.restrict S] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun u => sq_nonneg _) hint).1 hω
  have hprod : (∫ u in S, integrand P X L ω u * integrand P X Ξ ω u) = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_]
    · simp
    filter_upwards [hz] with u hu
    have : integrand P X L ω u = 0 := by
      simpa using hu
    rw [this, zero_mul]
  unfold vcov
  rw [← hS, hprod, sub_zero]

end Prot

/-- **The reference coupling is projection independent at a protected stop.** -/
theorem isProjIndepCoupling_ref (hC : SignedCoupling q w P F X B h) (hq : 0 < q) {U K : Set ℂ}
    (hUo : IsOpen U) (hUK : U ⊆ K) (hKH : K ⊆ H) {s : Ω → ℝ≥0}
    (hs : IsStoppingTime (usualAugmentation F P) fun ω => (s ω : WithTop ℝ≥0)) {δ R N : ℝ}
    (hδ : 0 < δ)
    (hprot : ∀ ψ : ℂ → ℝ, tsupport ψ ⊆ K →
      ∀ᵐ ω ∂P, IsTestProtected (drvW X) (drvL w X) (drvR w X) B (drvζ X) ψ s δ R N ω)
    (hsafe : ∀ᵐ ω ∂P, (s ω : ℝ≥0∞) < drvζ X ω ∧
      Disjoint K (fwdHull (fun r : ℝ => drvW X r.toNNReal ω) (s ω))) :
    IsProjIndepCoupling ⟨U, hUo⟩ hs (refμ hC) := by
  have : IsProbabilityMeasure P := hC.1
  intro f Ξ A₀ hA₀
  have hVH : (⟨U, hUo⟩ : TopologicalSpace.Opens ℂ) ≤ upperHalfPlaneOpens := fun z hz => hKH (hUK hz)
  obtain ⟨L, hLdef⟩ : ∃ L : HTest, L = lapTest ⟨U, hUo⟩ f := ⟨_, rfl⟩
  rw [← hLdef]
  have hLsupp : tsupport (L : ℂ → ℝ) ⊆ K := by
    rw [hLdef]; exact ((tsupport_lapTest_subset hVH f).trans f.2.2.2).trans hUK
  obtain ⟨G, hp⟩ := exists_isProt hC hs hδ (hprot L hLsupp)
  have hA₀m : MeasurableSet A₀ := hs.measurableSpace_le _ hA₀
  have hL0 : meanD w q L = 0 := hLdef ▸
    IsHarmonicDistOn.apply_lapTest_eq_zero isOpen_H (isHarmonicDistOn_smoothDist_of (mean_ext w q)) hVH
      hVH f
  have hcm : ∀ᵐ ω ∂P, cmT q w X s L ω = 0 := hLdef ▸
    ae_integral_couplingMean_mul_lapTest_eq_zero (evol hC) hq (uExt q w X) (uExt_spec q w X) (mean_ext w q)
      hs (V := ⟨U, hUo⟩) hVH (hsafe.mono fun ω hω => ⟨hω.1, hω.2.mono_left hUK⟩) f
  have hcf : ∀ φ : HTest, Measurable fun x : HField => Complex.exp (Complex.I * (x φ : ℂ)) := fun φ =>
    Complex.measurable_exp.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp (LQGMetric.measurable_distOn_apply φ)))
  rw [setIntegral_refμ hC hA₀m (hcf _), setIntegral_refμ hC hA₀m (hcf _),
    setIntegral_href hC hp.stopE_stop hA₀ (L + Ξ), setIntegral_href hC hp.stopE_stop hA₀ Ξ,
    ← integral_const_mul]
  refine setIntegral_congr_ae hA₀m ?_
  filter_upwards [ilimF_add hC hp.stopE_stop L Ξ, hp.cmT_eq hC hq, hcm, hp.vcov_lap_eq hC hq hL0 hcm Ξ,
    hp.vcov_lap_eq hC hq hL0 hcm L] with ω hadd hceq hc0 hv1 hv2 _
  have hIL : ilimF hC hp.stopE_stop L ω = 0 := by
    rw [hc0, hL0] at hceq
    linarith
  have hv : vcov P X (stopE s) (L + Ξ) (L + Ξ) ω =
      vcov P X (stopE s) Ξ Ξ ω + 2 * greenCov (points hWin) L Ξ + greenCov (points hWin) L L := by
    rw [vcov_add_left hC, vcov_add_right hC, vcov_add_right hC, vcov_comm (stopE s) Ξ L, hv1, hv2]
    ring
  have hm : meanD w q (L + Ξ) = meanD w q Ξ := by
    rw [map_add, hL0, zero_add]
  simp only [kexp, charGaussian]
  have hg1 : greenCov (points hWin) L Ξ = ⟪gradFeat U f.1, covVec U Ξ⟫ := by
    rw [hLdef]; exact greenCov_lap hVH f Ξ
  have hg2 : greenCov (points hWin) L L = ‖gradFeat U f.1‖ ^ 2 := by
    rw [hLdef]; exact greenCov_lap_self hVH f
  rw [hv, hm, hadd, Pi.add_apply, hIL, zero_add, hg1, hg2, ← Complex.exp_add]
  simp only [TopologicalSpace.Opens.coe_mk]
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.N2_2Integrand
