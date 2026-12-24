import IGBlueprint.Lib.PrintedP7M0
import IGBlueprint.Lib.PrintedP7Small
import IGBlueprint.Lib.PrintedSmallTests

/-!
On the whole plane the mean observed from the record and the mean that carries the bank
values agree, not only on tests of mass zero.  The two noise clauses are enough: a test of
mass one with small variance off the explored set makes both centred fields small.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N22_1Fin

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- Two means which agree on tests of mass zero agree, when there are tests of mass one of
small variance. -/
theorem plane_constant_of_small (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P)
    (M B : Ω → Fld d.b.U) (hM : r.marked P M) (hB : BankMean P r B)
    (h0 : ∀ᵐ x ∂P.restrict r.positive, ∀ φ : Test d.b.U, mass φ = 0 → M x φ = B x φ)
    (T : ℕ → Test d.b.U) (hT : ∀ j, mass (T j) = 1)
    (hs : ∀ᵐ x ∂P.restrict r.positive, ∀ δ : ℝ, 0 < δ →
      ∃ j, greenCov (points (r.complement x)) (T j) (T j) < δ) :
    ∀ᵐ x ∂P.restrict r.positive, M x = B x := by
  have : IsProbabilityMeasure P := hr.1.2.2.2.2.1
  set μ := P.restrict r.positive with hμ
  have hG : readSigma μ r.R ≤ ‹MeasurableSpace Ω› := IGBlueprint.Lib.N21_3.readSigma_le μ r.R
  have hMg : GreenGiven μ (readSigma μ r.R) r.field M (points ∘ r.complement) := hM.2.2.2.2.2.2.1
  have hNg := hB.noise
  have hBm : AEMeasurable B μ := hB.meas
  -- the constant, read on the first test
  set c : Ω → ℝ := fun x => M x (T 0) - B x (T 0) with hc
  have hall : ∀ᵐ x ∂μ, ∀ φ : Test d.b.U, M x φ - B x φ = mass φ * c x := by
    filter_upwards [h0] with x hx φ
    have h1 : mass (φ - mass φ • T 0) = 0 := by
      have hi : ∀ ψ : Test d.b.U, Integrable fun z => ψ z := fun ψ =>
        ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
      have h3 : ∫ z, T 0 z = 1 := hT 0
      change ∫ z, (φ z - mass φ * T 0 z) = 0
      rw [integral_sub (hi φ) ((hi (T 0)).const_mul _), integral_const_mul, h3, mul_one]
      exact sub_self _
    have h2 := hx _ h1
    simp only [map_sub, map_smul, smul_eq_mul] at h2
    show M x φ - B x φ = mass φ * (M x (T 0) - B x (T 0))
    linarith
  have hcm : AEMeasurable c μ :=
    ((measurable_fld_eval (T 0)).comp_aemeasurable hMg.1).sub ((measurable_fld_eval (T 0)).comp_aemeasurable hBm)
  have hMG : ∀ φ : Test d.b.U, AEStronglyMeasurable[readSigma μ r.R] (fun x => M x φ) μ := by
    intro φ
    obtain ⟨hR, f, hf, hfe⟩ := hM.2.2.2.2.1
    refine ⟨fun x => f (hR.mk r.R x) φ, ?_, ?_⟩
    · have hm : Measurable[readSigma μ r.R] fun x => f (hR.mk r.R x) φ := fun S hS =>
        mem_readSigma.2 ⟨(measurable_fld_eval φ).comp (hf.comp hR.measurable_mk) hS,
          (fun y => f y φ) ⁻¹' S, (measurable_fld_eval φ).comp hf hS, hR.ae_eq_mk.mono fun x hx => by
            simp only [mem_preimage, hx]⟩
      let _ := readSigma μ r.R
      exact hm.stronglyMeasurable
    · filter_upwards [hfe, hR.ae_eq_mk] with x h1 h2
      rw [← h1, h2]
  have h0G : ∀ φ : Test d.b.U,
      AEStronglyMeasurable[readSigma μ r.R] (fun _ : Ω => (0 : Fld d.b.U) φ) μ :=
    fun φ => aestronglyMeasurable_const
  have hc0 : ∀ᵐ x ∂μ, c x = 0 := by
    have h := constant_zero_of_small_tests (E := univ) hG hMg hNg hMG h0G MeasurableSet.univ T
      (hs.mono fun x hx _ δ hδ => (hx δ hδ).imp fun _ hj => ⟨hj, hj⟩) c hcm <| by
        filter_upwards [hall] with x hx _ j
        have h4 := hx (T j)
        rw [hT, one_mul] at h4
        rw [← h4, _root_.sub_apply, _root_.zero_apply]
        ring
    exact h.mono fun x hx => hx (mem_univ x)
  filter_upwards [hall, hc0] with x hx h
  refine ContinuousLinearMap.ext fun φ => ?_
  have := hx φ
  rw [h, mul_zero] at this
  exact sub_eq_zero.1 this

/-- The additive constant vanishes on the whole plane. -/
theorem plane_constant_zero (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U = ⊤)
    (M B : Ω → Fld d.b.U) (hM : r.marked P M) (hB : BankMean P r B)
    (h0 : ∀ᵐ x ∂P.restrict r.positive, ∀ φ : Test d.b.U, mass φ = 0 → M x φ = B x φ) :
    ∀ᵐ x ∂P.restrict r.positive, M x = B x := by
  obtain ⟨T, hT, hs⟩ := p7_small_tests P r hr hU
  exact plane_constant_of_small P r hr M B hM hB h0 T hT hs

end IGBlueprint.PrintedIV
