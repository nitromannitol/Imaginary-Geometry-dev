import IGBlueprint.Lib.PrintedP5Defs
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N26_1FinIndex
import IGBlueprint.Lib.N30_2FinB1Move
import IGBlueprint.Lib.N22_1FinCongr
import IGBlueprint.Lib.N21_1DiskCovTransport
import IGBlueprint.Lib.N22_1PlaneSplit
import IGBlueprint.Lib.N34_2_Transport
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
# IG IV 1.7: the boundary data on the original domain

The exit coupling is read on the domain moved by the starting point, for the field with the
singular part removed. This file moves the formula for the harmonic part back.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB SupercriticalConformalCovariance
  SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib

/-- A continuous function on an open set times a test supported there is integrable. -/
private theorem integrable_on_supp {O : Set ℂ} {f g : ℂ → ℝ} (hf : ContinuousOn f O)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hsub : tsupport g ⊆ O) :
    Integrable fun y => f y * g y := by
  have h : IntegrableOn (fun y => f y * g y) (tsupport g) volume :=
    ((hf.mono hsub).mul hg.continuousOn).integrableOn_compact hgc
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h
  intro y hy
  exact subset_closure fun h0 => hy (by simp [h0])

set_option maxHeartbeats 1000000 in
/-- Green covariance of tests is unchanged by a translation. -/
theorem greenCov_shift {U D A A' : Window} (w : ℂ)
    (hD : ∀ y, y ∈ points D ↔ y + w ∈ points U)
    (hA'D : (points A' : Set ℂ) ⊆ points D) (hA : ∀ y, y ∈ points A' ↔ y + w ∈ points A)
    (f g : Test D) (F G : Test U) (hF : ∀ z, F z = f (z - w)) (hG : ∀ z, G z = g (z - w)) :
    greenCov (points A) F G = greenCov (points A') f g := by
  have hbij : ∀ (X Y : Window), (∀ y, y ∈ points X ↔ y + w ∈ points Y) →
      IsConformalBijection (fun y => y + w) (X : Set ℂ) (Y : Set ℂ) := by
    intro X Y h
    refine ⟨(differentiable_id.add_const w).differentiableOn, fun y hy => (h y).1 hy,
      (add_left_injective w).injOn, fun z hz => ?_⟩
    exact ⟨z - w, (h _).2 (by rw [sub_add_cancel]; exact hz), sub_add_cancel z w⟩
  have hg : IsConformalBijection (fun y => y + w) (D : Set ℂ) (U : Set ℂ) := hbij D U hD
  have hgo : IsConformalBijection (fun y => y + w) (A' : Set ℂ) (A : Set ℂ) := hbij A' A hA
  have hpush : ∀ (ψ : Test D) (Ψ : Test U), (∀ z, Ψ z = ψ (z - w)) → confPushTest hg ψ = Ψ := by
    intro ψ Ψ hΨ
    refine DFunLike.ext _ _ fun z => ?_
    have hinv : ∀ x ∈ (U : Set ℂ), Function.invFunOn (fun y => y + w) (D : Set ℂ) x = x - w := by
      intro x hx
      have hxD : x - w ∈ points D := (hD _).2 (by rw [sub_add_cancel]; exact hx)
      have h2 := hg.2.injOn.leftInvOn_invFunOn hxD
      simpa only [sub_add_cancel] using h2
    show (U : Set ℂ).indicator (fun y => ‖deriv (Function.invFunOn (fun y => y + w) (D : Set ℂ)) y‖ ^ 2
      * ψ (Function.invFunOn (fun y => y + w) (D : Set ℂ) y)) z = Ψ z
    by_cases hz : z ∈ (U : Set ℂ)
    · have he : Function.invFunOn (fun y => y + w) (D : Set ℂ) =ᶠ[𝓝 z] fun x => x - w :=
        eventually_of_mem (U.isOpen.mem_nhds hz) hinv
      rw [indicator_of_mem hz, he.deriv_eq, hinv z hz, hΨ]
      simp
    · rw [indicator_of_notMem hz, hΨ]
      refine (image_eq_zero_of_notMem_tsupport fun h => hz ?_).symm
      have h' := (hD _).1 (ψ.tsupport_subset h)
      rw [sub_add_cancel] at h'
      exact h'
  have h := IGBlueprint.Lib.N21_1Pair.covariance_conformal_subdomain hg hA'D hgo f g
  rwa [hpush f F hF, hpush g G hG] at h

set_option maxHeartbeats 1000000 in
/-- The harmonic part of the field on the original domain. -/
theorem grounded_move {U D : Window} (w : ℂ) (v : ℝ)
    (hD : ∀ y, y ∈ points D ↔ y + w ∈ points U)
    {K0 : Set ℂ} (hK0 : IsClosed K0)
    (hDz : ZBAdmissible ⟨(D : Set ℂ) \ K0, D.isOpen.sdiff hK0⟩) {C : Set ℂ} {m ins μ G : ℂ → ℝ}
    (hm : Harmonic (points U) m) (hμ : Harmonic K0ᶜ μ)
    (θ : zsSub (D : Set ℂ)) (hθ : ∀ y, y + w ∈ C → θ.1 y = ins (y + w) ∧ negLap θ.1 y = 0)
    (hG : ∀ z, z - w ∉ K0 → G z = μ (z - w) - ins z - v)
    (M₀ : Fld D)
    (hM₀ : ∀ ψ, plateau K0 D ψ 1 → ∀ φ : Test D, tsupport φ ⊆ points D \ K0 →
      M₀ φ = against (fun y => (m (y + w) + v) + ψ y * (μ y - (m (y + w) + v))) φ +
        greenCov (points D \ K0)
          (K0ᶜ.indicator fun y => -negLap (fun z => ψ z * (μ z - (m (z + w) + v))) y) φ)
    (M : Fld U)
    (hM : ∀ (φ : Test U) (φ' : Test D), (∀ y, φ' y = φ (y + w)) →
      M φ = M₀ φ' + greenCov (points D \ K0) (negLap θ.1) φ' - (∫ y, θ.1 y * φ' y)
        - v * ∫ y, φ y) :
    offGrounded m G ((fun y => y + w) '' K0) C M := by
  intro ψ hψ hψC φ hφ
  set K := (fun y => y + w) '' K0 with hK
  have hmemK : ∀ y, y + w ∈ K ↔ y ∈ K0 := fun y => (add_left_injective w).mem_set_image
  obtain ⟨hψs, hψc, hψU, V, hVo, hKV, hψV⟩ := hψ
  set e : ℂ ≃ₜ ℂ := Homeomorph.addRight w with he
  have htsupp : ∀ f : ℂ → ℝ, tsupport (fun y => f (y + w)) = (fun y => y + w) ⁻¹' tsupport f :=
    fun f => tsupport_comp_eq_preimage f e
  set ψ' : ℂ → ℝ := fun y => ψ (y + w) with hψ'
  set V' : Set ℂ := (fun y => y + w) ⁻¹' V with hV'
  have hV'o : IsOpen V' := hVo.preimage (by fun_prop)
  have hK0V : K0 ⊆ V' := fun y hy => hKV ((hmemK y).2 hy)
  have hψ'1 : ∀ y ∈ V', ψ' y = 1 := fun y hy => hψV hy
  have hψ's : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ' := hψs.comp (contDiff_id.add contDiff_const)
  have hψ'c : HasCompactSupport ψ' := hψc.comp_homeomorph e
  have hψ'D : tsupport ψ' ⊆ points D := by
    rw [hψ', htsupp ψ]
    exact fun y hy => (hD y).2 (hψU hy)
  have hψ'C : ∀ y ∈ tsupport ψ', y + w ∈ C := by
    intro y hy
    rw [hψ', htsupp ψ] at hy
    exact hψC hy
  have hVsupp : V' ⊆ tsupport ψ' := fun y hy =>
    subset_tsupport _ (show ψ' y ≠ 0 by rw [hψ'1 y hy]; exact one_ne_zero)
  have hplat : plateau K0 D ψ' 1 := ⟨hψ's, hψ'c, hψ'D, V', hV'o, hK0V, fun y hy => hψ'1 y hy⟩
  -- the test moved to the small domain
  obtain ⟨φ', hφ'⟩ : ∃ φ' : Test D, ∀ y, φ' y = φ (y + w) := by
    have hs : tsupport (fun y => φ (y + w)) ⊆ (D : Set ℂ) := by
      rw [htsupp φ]
      exact fun y hy => (hD y).2 (hφ hy).1
    exact ⟨⟨fun y => φ (y + w), φ.contDiff.comp (contDiff_id.add contDiff_const),
      φ.hasCompactSupport.comp_homeomorph e, hs⟩, fun _ => rfl⟩
  have hφ'sup : tsupport φ' ⊆ points D \ K0 := by
    have : (φ' : ℂ → ℝ) = fun y => φ (y + w) := funext hφ'
    rw [this, htsupp φ]
    exact fun y hy => ⟨(hD y).2 (hφ hy).1, fun h => (hφ hy).2 ((hmemK y).2 h)⟩
  set mm : ℂ → ℝ := fun y => m (y + w) + v with hmm
  set h : ℂ → ℝ := fun y => ψ' y * (μ y - mm y) with hh
  have hmmH : ∀ y ∈ points D, InnerProductSpace.HarmonicAt mm y := by
    intro y hy
    have h1 : InnerProductSpace.HarmonicAt (fun y => m (y + w)) y :=
      Lib.N25_2.harmonicAt_comp_add (hm _ ((hD y).1 hy))
    exact h1.add (InnerProductSpace.harmonicOnNhd_const v y (mem_univ y))
  have hhs : ∀ y ∉ K0, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h y := by
    intro y hy
    by_cases hys : y ∈ tsupport ψ'
    · exact hψ's.contDiffAt.mul
        ((_root_.HarmonicAt.analyticAt (hμ y hy : InnerProductSpace.HarmonicAt μ y)).contDiffAt.sub
          (_root_.HarmonicAt.analyticAt (hmmH y (hψ'D hys))).contDiffAt)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hys] with z hz
      simp [hh, hz]
  -- the three sources
  have hhV : ∀ y ∈ V', y ∉ K0 → negLap h y = 0 := by
    intro y hy hyK
    have hyD : y ∈ points D := hψ'D (hVsupp hy)
    have e1 : h =ᶠ[𝓝 y] fun z => μ z - mm z := by
      filter_upwards [hV'o.mem_nhds hy] with z hz
      simp [hh, hψ'1 z hz]
    rw [Lib.N22_1Fin.negLap_congr e1]
    exact Lib.N26_1Fin.negLap_harmonic ((hμ y hyK).sub (hmmH y hyD))
  have hθV : ∀ y ∈ V', negLap θ.1 y = 0 := fun y hy => (hθ y (hψ'C y (hVsupp hy))).2
  have hθs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ.1 := θ.2.1
  set χ : ℂ → ℝ := fun y => ψ' y * θ.1 y with hχ
  have hχs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := hψ's.mul hθs
  have hχV : ∀ y ∈ V', negLap χ y = 0 := by
    intro y hy
    have e1 : χ =ᶠ[𝓝 y] θ.1 := by
      filter_upwards [hV'o.mem_nhds hy] with z hz
      simp [hχ, hψ'1 z hz]
    rw [Lib.N22_1Fin.negLap_congr e1]
    exact hθV y hy
  -- a function which vanishes near the trace and outside a compact part of the domain is a test
  have mkTest : ∀ (f : ℂ → ℝ) (S : Set ℂ), IsCompact S → S ⊆ points D →
      (∀ y ∉ S, f y = 0) → (∀ y ∈ V', f y = 0) →
      (∀ y ∉ K0, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f y) → ∃ T : Test D, ∀ y, T y = f y := by
    intro f S hS hSD hfS hfV hf
    have hsub : tsupport f ⊆ S :=
      closure_minimal (fun y hy => by_contra fun h => hy (hfS y h)) hS.isClosed
    have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := by
      refine contDiff_iff_contDiffAt.2 fun y => ?_
      by_cases hy : y ∈ K0
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hV'o.mem_nhds (hK0V hy)] with z hz
        exact hfV z hz
      · exact hf y hy
    exact ⟨⟨f, hs, hS.of_isClosed_subset (isClosed_tsupport f) hsub, hsub.trans hSD⟩,
      fun _ => rfl⟩
  have hzero : ∀ (f : ℂ → ℝ) (y : ℂ), y ∉ tsupport f → negLap f y = 0 := by
    intro f y hy
    exact image_eq_zero_of_notMem_tsupport fun h =>
      hy (Lib.N34_2.tsupport_negLap_subset f h)
  obtain ⟨T1, hT1⟩ : ∃ T : Test D, ∀ y, T y = K0ᶜ.indicator (fun y => -negLap h y) y := by
    refine mkTest _ (tsupport ψ') hψ'c hψ'D (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
    · have : negLap h y = 0 :=
        hzero h y fun hc => hy (tsupport_mul_subset_left (f := ψ') (g := fun z => μ z - mm z) hc)
      simp [indicator, this]
    · by_cases hyK : y ∈ K0
      · exact indicator_of_notMem (fun h : y ∈ K0ᶜ => h hyK) _
      · rw [indicator_of_mem (show y ∈ K0ᶜ from hyK), hhV y hy hyK, neg_zero]
    · have e1 : K0ᶜ.indicator (fun y => -negLap h y) =ᶠ[𝓝 y] fun y => -negLap h y := by
        filter_upwards [hK0.isOpen_compl.mem_nhds hy] with z hz
        exact indicator_of_mem hz _
      exact (Lib.N26_1Fin.contDiffAt_negLap (hhs y hy)).neg.congr_of_eventuallyEq e1
  obtain ⟨T2, hT2⟩ : ∃ T : Test D, ∀ y, T y = negLap χ y := by
    refine mkTest _ (tsupport ψ') hψ'c hψ'D (fun y hy => ?_) hχV
      (fun y _ => Lib.N26_1Fin.contDiffAt_negLap hχs.contDiffAt)
    exact hzero χ y fun hc => hy (tsupport_mul_subset_left (f := ψ') (g := θ.1) hc)
  obtain ⟨T3, hT3⟩ : ∃ T : Test D, ∀ y, T y = negLap θ.1 y := by
    refine mkTest _ (tsupport θ.1) θ.2.2.1 θ.2.2.2 (fun y hy => hzero θ.1 y hy) hθV
      (fun y _ => Lib.N26_1Fin.contDiffAt_negLap hθs.contDiffAt)
  -- Green's identity for the part of θ away from the trace
  set A' : Window := ⟨(D : Set ℂ) \ K0, D.isOpen.sdiff hK0⟩ with hA'
  have hA'D : A' ≤ D := sdiff_subset
  set ρ : ℂ → ℝ := fun y => θ.1 y - χ y with hρ
  have hρV : ∀ y ∈ V', ρ y = 0 := fun y hy => by simp [hρ, hχ, hψ'1 y hy]
  have hρmem : ρ ∈ zeroSpace (A' : Set ℂ) := by
    have h1 : tsupport ρ ⊆ tsupport θ.1 := by
      refine closure_minimal (fun y hy => ?_) (isClosed_tsupport _)
      refine subset_tsupport _ fun h0 => hy ?_
      simp [hρ, hχ, h0]
    have h2 : tsupport ρ ⊆ V'ᶜ :=
      closure_minimal (fun y hy h => hy (hρV y h)) hV'o.isClosed_compl
    refine ⟨hθs.sub hχs, θ.2.2.1.of_isClosed_subset (isClosed_tsupport ρ) h1, fun y hy => ?_⟩
    exact ⟨θ.2.2.2 (h1 hy), fun h => h2 hy (hK0V h)⟩
  -- tests which vanish near the trace are tests of the cut set
  have res : ∀ f : Test D, (∀ y ∈ V', f y = 0) → ∃ g : Test A', (g : ℂ → ℝ) = f := by
    intro f hf
    have hs : tsupport f ⊆ (A' : Set ℂ) := by
      intro y hy
      refine ⟨f.tsupport_subset hy, fun hyK => ?_⟩
      refine notMem_tsupport_iff_eventuallyEq.2 ?_ hy
      filter_upwards [hV'o.mem_nhds (hK0V hyK)] with z hz
      exact hf z hz
    exact ⟨⟨f, f.contDiff, f.hasCompactSupport, hs⟩, rfl⟩
  have hT1V : ∀ y ∈ V', T1 y = 0 := by
    intro y hy
    rw [hT1]
    by_cases hyK : y ∈ K0
    · exact indicator_of_notMem (fun h : y ∈ K0ᶜ => h hyK) _
    · rw [indicator_of_mem (show y ∈ K0ᶜ from hyK), hhV y hy hyK, neg_zero]
  obtain ⟨S1, hS1⟩ := res T1 hT1V
  obtain ⟨S2, hS2⟩ := res T2 fun y hy => by rw [hT2]; exact hχV y hy
  obtain ⟨S3, hS3⟩ := res T3 fun y hy => by rw [hT3]; exact hθV y hy
  obtain ⟨φ'', hφ''⟩ : ∃ g : Test A', (g : ℂ → ℝ) = φ' :=
    ⟨⟨φ', φ'.contDiff, φ'.hasCompactSupport, hφ'sup⟩, rfl⟩
  have hgreen : greenCov (points A') (negLap ρ) φ' = ∫ y, ρ y * φ' y := by
    have h := Lib.N26_1Fin.greenCov_lap hDz le_rfl hρmem φ''
    rwa [hφ''] at h
  have hsplit : S3 = S2 + (S3 - S2) := by abel
  have hρlap : ∀ y, negLap ρ y = (T3 - T2 : Test D) y := by
    intro y
    have h1 := Lib.N26_1Fin.negLap_add_smul (f := θ.1) (g := χ) (z := y)
      (hθs.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
      (hχs.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (-1)
    have h2 : (fun w => θ.1 w + -1 * χ w) = ρ := by
      funext z
      simp [hρ, sub_eq_add_neg]
    rw [h2] at h1
    rw [h1]
    show _ = T3 y - T2 y
    rw [hT3, hT2]
    ring
  have e3 : greenCov (points A') (negLap θ.1) φ'
      = greenCov (points A') T2 φ' + ∫ y, ρ y * φ' y := by
    have e4 : (S3 : ℂ → ℝ) = negLap θ.1 := hS3.trans (funext hT3)
    have e5 : ((S3 - S2 : Test A') : ℂ → ℝ) = negLap ρ := by
      funext y
      show S3 y - S2 y = negLap ρ y
      rw [hS3, hS2]
      exact (hρlap y).symm
    have h := Lib.N26_1Fin.greenCov_add_left hDz le_rfl S2 (S3 - S2) φ''
    rw [← hsplit, e4, e5, hS2, hφ'', hgreen] at h
    exact h
  -- the source on the original domain
  have hsrc : ∀ z, Kᶜ.indicator (fun z => -negLap (fun y => ψ y * (G y - m y)) z) z
      = (T1 + T2 : Test D) (z - w) := by
    intro z
    obtain ⟨y, rfl⟩ : ∃ y, z = y + w := ⟨z - w, (sub_add_cancel z w).symm⟩
    rw [add_sub_cancel_right]
    show _ = T1 y + T2 y
    rw [hT1, hT2]
    by_cases hy : y ∈ K0
    · rw [indicator_of_notMem (show y + w ∉ Kᶜ from fun h => h ((hmemK y).2 hy)),
        indicator_of_notMem (show y ∉ K0ᶜ from fun h => h hy), hχV y (hK0V hy), add_zero]
    · rw [indicator_of_mem (show y + w ∈ Kᶜ from fun h => hy ((hmemK y).1 h)),
        indicator_of_mem (show y ∈ K0ᶜ from hy)]
      have e1 : (fun z => (fun y => ψ y * (G y - m y)) (z + w)) =ᶠ[𝓝 y]
          fun z => h z + -1 * χ z := by
        filter_upwards [hK0.isOpen_compl.mem_nhds hy] with z hz
        have hGz := hG (z + w) (by rwa [add_sub_cancel_right])
        rw [add_sub_cancel_right] at hGz
        show ψ (z + w) * (G (z + w) - m (z + w)) = h z + -1 * χ z
        rw [hGz]
        simp only [hh, hχ, hψ', hmm]
        by_cases h0 : ψ (z + w) = 0
        · rw [h0]
          ring
        · have hzC : z + w ∈ C := hψ'C z (subset_tsupport _ h0)
          rw [(hθ z hzC).1]
          ring
      rw [← Lib.N30_2FinB1.negLap_shift (fun y => ψ y * (G y - m y)) w y,
        Lib.N22_1Fin.negLap_congr e1,
        Lib.N26_1Fin.negLap_add_smul ((hhs y hy).of_le (WithTop.coe_le_coe.2 le_top))
          (hχs.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))]
      ring
  have hKc : IsClosed K := e.isClosedMap K0 hK0
  set A : Window := ⟨(U : Set ℂ) \ K, U.isOpen.sdiff hKc⟩ with hAdef
  have hA'A : ∀ y, y ∈ points A' ↔ y + w ∈ points A := by
    intro y
    show (y ∈ points D ∧ y ∉ K0) ↔ (y + w ∈ points U ∧ y + w ∉ K)
    rw [hD y, hmemK y]
  obtain ⟨F, hF⟩ : ∃ F : Test U, ∀ z, F z = (T1 + T2 : Test D) (z - w) := by
    have hs : tsupport (fun z => (T1 + T2 : Test D) (z - w)) ⊆ (U : Set ℂ) := by
      have h1 : tsupport (fun z => (T1 + T2 : Test D) (z - w))
          = (fun z => z - w) ⁻¹' tsupport (T1 + T2 : Test D) :=
        tsupport_comp_eq_preimage _ (Homeomorph.subRight w)
      rw [h1]
      intro z hz
      have h2 := (hD _).1 ((T1 + T2 : Test D).tsupport_subset hz)
      have h3 : z ∈ points U := by simpa only [sub_add_cancel] using h2
      exact h3
    exact ⟨⟨_, (T1 + T2 : Test D).contDiff.comp (contDiff_id.sub contDiff_const),
      (T1 + T2 : Test D).hasCompactSupport.comp_homeomorph (Homeomorph.subRight w), hs⟩,
      fun _ => rfl⟩
  have hcov : greenCov (points A) F φ = greenCov (points A') (T1 + T2 : Test D) φ' :=
    greenCov_shift w hD (fun y hy => hA'D hy) hA'A _ _ _ _ hF
      (fun z => by rw [hφ', sub_add_cancel])
  have hFsrc : (F : ℂ → ℝ) = Kᶜ.indicator fun z => -negLap (fun y => ψ y * (G y - m y)) z :=
    funext fun z => (hF z).trans (hsrc z).symm
  -- the pairings
  have hsum : greenCov (points A') (T1 + T2 : Test D) φ'
      = greenCov (points A') T1 φ' + greenCov (points A') T2 φ' := by
    have h := Lib.N26_1Fin.greenCov_add_left hDz le_rfl S1 S2 φ''
    have e : ((S1 + S2 : Test A') : ℂ → ℝ) = (T1 + T2 : Test D) := by
      funext y
      show S1 y + S2 y = T1 y + T2 y
      rw [hS1, hS2]
    rwa [e, hS1, hS2, hφ''] at h
  have hφ'c : Continuous φ' := φ'.continuous
  have hmmc : ContinuousOn mm (points D) := fun y hy => (hmmH y hy).1.continuousAt.continuousWithinAt
  have hi1 : Integrable fun y => mm y * φ' y :=
    integrable_on_supp hmmc hφ'c φ'.hasCompactSupport φ'.tsupport_subset
  have hi2 : Integrable fun y => h y * φ' y := by
    refine integrable_on_supp (O := K0ᶜ) (fun y hy => (hhs y hy).continuousAt.continuousWithinAt)
      hφ'c φ'.hasCompactSupport (fun y hy => (hφ'sup hy).2)
  have hi3 : Integrable fun y => χ y * φ' y :=
    integrable_on_supp hχs.continuous.continuousOn hφ'c φ'.hasCompactSupport φ'.tsupport_subset
  have hi4 : Integrable fun y => φ' y := hφ'c.integrable_of_hasCompactSupport φ'.hasCompactSupport
  have hi5 : Integrable fun y => θ.1 y * φ' y :=
    integrable_on_supp hθs.continuous.continuousOn hφ'c φ'.hasCompactSupport φ'.tsupport_subset
  have hint : ∫ y, φ' y = ∫ y, φ y := by
    simp only [hφ']
    exact integral_add_right_eq_self (fun y => φ y) w
  have hρint : ∫ y, ρ y * φ' y = (∫ y, θ.1 y * φ' y) - ∫ y, χ y * φ' y := by
    rw [← integral_sub hi5 hi3]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [hρ]; ring)
  have hagainst : against (fun z => m z + ψ z * (G z - m z)) φ
      = (∫ y, (mm y + h y) * φ' y) - v * (∫ y, φ y) - ∫ y, χ y * φ' y := by
    unfold against
    rw [← integral_add_right_eq_self _ w]
    have hsumi : Integrable fun y => (mm y + h y) * φ' y := by
      exact (hi1.add hi2).congr (ae_of_all _ fun y => (add_mul _ _ _).symm)
    have hstep : ∫ y, (m (y + w) + ψ (y + w) * (G (y + w) - m (y + w))) * φ (y + w)
        = ∫ y, ((mm y + h y) * φ' y - v * φ' y - χ y * φ' y) := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      show (m (y + w) + ψ (y + w) * (G (y + w) - m (y + w))) * φ (y + w)
        = (mm y + h y) * φ' y - v * φ' y - χ y * φ' y
      rw [← hφ']
      by_cases h0 : φ' y = 0
      · simp [h0]
      have hyK : y ∉ K0 := (hφ'sup (subset_tsupport _ h0)).2
      have hGz := hG (y + w) (by rwa [add_sub_cancel_right])
      rw [add_sub_cancel_right] at hGz
      rw [hGz]
      simp only [hh, hχ, hψ', hmm]
      by_cases h1 : ψ (y + w) = 0
      · rw [h1]
        ring
      · have hzC : y + w ∈ C := hψ'C y (subset_tsupport _ h1)
        rw [(hθ y hzC).1]
        ring
    have hA1 : Integrable fun y => (mm y + h y) * φ' y - v * φ' y := hsumi.sub (hi4.const_mul v)
    rw [hstep, integral_sub hA1 hi3, integral_sub hsumi (hi4.const_mul v), integral_const_mul,
      hint]
  have h0 := hM₀ ψ' hplat φ' hφ'sup
  have h1 : M₀ φ' = (∫ y, (mm y + h y) * φ' y) + greenCov (points A') T1 φ' := by
    have e1 : (T1 : ℂ → ℝ) = K0ᶜ.indicator fun y => -negLap h y := funext hT1
    rw [h0, e1]
    rfl
  show M φ = against (fun z => m z + ψ z * (G z - m z)) φ +
    greenCov (points U \ K) (Kᶜ.indicator fun z => -negLap (fun y => ψ y * (G y - m y)) z) φ
  have hpts : (points A : Set ℂ) = points U \ K := rfl
  rw [hM φ φ' hφ', ← hpts, ← hFsrc, hcov, hsum, hagainst, h1]
  have e6 : (points D : Set ℂ) \ K0 = points A' := rfl
  rw [e6, e3, hρint]
  ring

end IGBlueprint.PrintedP5
