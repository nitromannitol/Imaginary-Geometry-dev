import IGBlueprint.Lib.N27_1Bridge
import IGBlueprint.Lib.N25_1Locality
import IGBlueprint.Lib.N27_1_ReceiverExit
import IGBlueprint.Lib.N27_1_ReceiverEvent
import IGBlueprint.Lib.N27_1_LabelCI

/-! 27.1: exit law and success reader for one label and window. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ProbabilityTheory

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_1

theorem ReceiverPatch {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background}
    {k θ : ℝ} {z : ℕ → ℂ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily b k P z (fun _ => θ) h γ)
    {K : Kernel (Fld b.U) (ℕ → Ray)} [IsMarkovKernel K] (hK : Given P h γ K)
    (hi : ∀ᵐ g ∂P.map h, iIndepFun (fun i (w : ℕ → Ray) => w i) (K g))
    {W : Window} (hw : W ≤ b.U) (i : ℕ) (hz : z i ∈ points W) (hi0 : i ≠ 0) :
    let E := fun x => localExit b.U W (z i)
      (Ray.addIndex (γ x i) (pinShift b (Seed.flow k 0 0).r W (h x)))
    let L := fun T : Fld b.U => b.gauge.localize W T
    ∃ M : Kernel (Fld W) Ray, IsMarkovKernel M ∧
      Given P (L ∘ h) E M ∧ Given P h E (fun T => M (L T)) ∧
      Given P (fun x => (h x,γ x 0)) E (fun q => M (L q.1)) ∧
      ∀ (C : Set ((Fld b.U × Ray) × Ray)), MeasurableSet C →
        ∃ g : Fld b.U × Ray → ℝ≥0∞, Measurable g ∧
          (∀ z, g z = M (L z.1) (Prod.mk z ⁻¹' C)) ∧
          ∀ B, MeasurableSet B →
            P ((fun x => (h x,γ x 0)) ⁻¹' B ∩ {x | ((h x,γ x 0), E x) ∈ C}) =
              ∫⁻ x in (fun x => (h x,γ x 0)) ⁻¹' B, g (h x,γ x 0) ∂P := by
  intro E L
  have : IsProbabilityMeasure P := hf.2.2.1
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty Ray := ⟨γ (Classical.arbitrary Ω) 0⟩
  obtain ⟨M, hM, h1, h2, h3⟩ := ReceiverExit hf hK hi hw i hz hi0
  refine ⟨M, hM, h1, h2, h3, fun C hC => ?_⟩
  obtain ⟨hL, -, -⟩ := LabelCI hf hw i hz
  have hLm : Measurable L := hL
  have hm3 : Given P (fun x => (h x, γ x 0)) E
      (M.comap (L ∘ (Prod.fst : Fld b.U × Ray → Fld b.U)) (hLm.comp measurable_fst)) := h3
  have hr := ReceiverEvent hm3 hC
  exact ⟨fun q => M (L q.1) (Prod.mk q ⁻¹' C), hr.1, fun _ => rfl, hr.2⟩

end IGBlueprint.Lib.N27_1
