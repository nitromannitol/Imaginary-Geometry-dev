import IGBlueprint.Lib.N25_3_SwapEvent
import IGBlueprint.Lib.N25_3_FullWindow
import IGBlueprint.Lib.N25_3Union
import IGBlueprint.Lib.N21_1DiskJointStop

/-! 25.3: the law of the field on the event that the window is everything. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

theorem EmptyLaw {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : Background} (hb : b.valid) {h : Ω → Fld b.U} (hh : HasLawOn P h b.law) {A : Ω → Window}
    (ha : Measurable A) (hle : ∀ x, A x ≤ b.U) (hc : Containment b P h A) :
    (P.restrict {x | A x = b.U}).map h = P {x | A x = b.U} • b.law := by
  set E : Set Ω := {x | A x = b.U} with hE
  have hEm : MeasurableSet E := ha (FullWindow b.U)
  set h0 := hh.1.mk h with hh0
  have h0m : Measurable h0 := hh.1.measurable_mk
  have hlaw : P.map h0 = b.law := (Measure.map_congr hh.1.ae_eq_mk.symm).trans hh.2
  haveI : IsProbabilityMeasure b.law := hlaw ▸ (Measure.isProbabilityMeasure_map_iff h0m.aemeasurable).2 inferInstance
  set L : Fld b.U → Fld (⊥ : Window) := b.gauge.localize ⊥ with hL
  have hLm : Measurable L := measurable_localize hb bot_le
  haveI : Subsingleton (Fld (⊥ : Window)) :=
    subsingleton_fld_of_empty (by rintro ⟨z, hz⟩; exact hz)
  set K : Kernel (Fld (⊥ : Window)) (Fld b.U) := Kernel.const _ b.law with hK
  have hF : ∀ ω, (L ∘ h0) ω = 0 := fun ω => Subsingleton.elim _ _
  have hk : Given P (L ∘ h0) h0 K := by
    refine ⟨(hLm.comp h0m).aemeasurable, h0m.aemeasurable, K.measurable.aemeasurable,
      Eventually.of_forall fun y => (inferInstance : IsProbabilityMeasure (K y)),
      fun A' B _ hB => ?_⟩
    by_cases h0A : (0 : Fld (⊥ : Window)) ∈ A'
    · have e1 : {ω | (L ∘ h0) ω ∈ A' ∧ h0 ω ∈ B} = h0 ⁻¹' B := by
        ext ω; simp only [hF ω, h0A, true_and, mem_setOf_eq, mem_preimage]
      have e2 : (L ∘ h0) ⁻¹' A' = univ :=
        eq_univ_of_forall fun ω => by rw [mem_preimage, hF ω]; exact h0A
      rw [e1, e2, Measure.restrict_univ, ← Measure.map_apply h0m hB, hlaw]
      simp [hK]
    · have e1 : {ω | (L ∘ h0) ω ∈ A' ∧ h0 ω ∈ B} = ∅ :=
        eq_empty_of_forall_notMem fun ω hω => h0A (hF ω ▸ hω.1)
      have e2 : (L ∘ h0) ⁻¹' A' = ∅ :=
        eq_empty_of_forall_notMem fun ω hω => h0A (hF ω ▸ hω)
      rw [e1, e2, measure_empty, Measure.restrict_empty, lintegral_zero_measure]
  have hce : condExp (readSigma P h0) P (E.indicator (1 : Ω → ℝ)) =ᵐ[P]
      condExp (readSigma P (L ∘ h0)) P (E.indicator (1 : Ω → ℝ)) := by
    have h1 := hc ⊥ bot_le _ (FullWindow b.U)
    have hev : {x | b.wall (A x) ⊆ points (⊥ : Window) ∧ A x ∈ {V : Window | V = b.U}} = E := by
      ext x
      constructor
      · exact fun h => h.2
      · intro h
        have h' : A x = b.U := h
        refine ⟨fun z hz => ?_, h'⟩
        rw [Background.wall, h'] at hz
        exact absurd hz.1 hz.2
    dsimp only at h1
    rw [hev] at h1
    have e1 : readSigma P h = readSigma P h0 := N21_1Pair.disk_readSigma_congr hh.1.ae_eq_mk
    have e2 : readSigma P (b.gauge.localize ⊥ ∘ h) = readSigma P (L ∘ h0) :=
      N21_1Pair.disk_readSigma_congr (hh.1.ae_eq_mk.mono fun x hx => congrArg L hx)
    rw [e1, e2] at h1
    exact h1
  refine Measure.ext fun T hT => ?_
  rw [Measure.map_congr (ae_restrict_of_ae hh.1.ae_eq_mk), ← hh0, Measure.map_apply h0m hT,
    Measure.restrict_apply (h0m hT), Set.inter_comm, SwapEvent h0m hLm hk hEm hce hT,
    Measure.smul_apply, smul_eq_mul]
  simp only [hK, Kernel.const_apply, setLIntegral_const]
  exact mul_comm _ _

end IGBlueprint.Lib.N25_3
