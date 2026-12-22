import IGBlueprint.Lib.N29_1BankEquality
import IGBlueprint.Lib.N29_1SublinearOrdering
import IGBlueprint.Lib.N29_1PlaneVersion
import IGBlueprint.Lib.N29_2Assembly

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_2
open IGBlueprint N29_1

/-- The selected lifts of the actual two samples are ordered with the fixed
integer index, by transporting the real bank calibration through the dyadic cut. -/
theorem ae_indexed_ordering {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    (hp : p.good) (hq : p.q < 4) {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ) (hd : θ 1-θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    ∀ᵐ x ∂P, range (Passage.logLine ⊤ (γ x 1) p (θ 1) 0).pos ⊆
      closure (upSet (Passage.logLine ⊤ (γ x 0) p (θ 0) 0).pos) ∩
      closure (downSet (Passage.logLine ⊤ (γ x 0) p (θ 0) 1).pos) := by
  obtain ⟨F,hF⟩ := exists_planeVersion_of_good hp hq
  have hMix := n24_4 p hp
  obtain ⟨J,L,hJ,hshape,hLm,hprop,hread⟩ := exists_canonical_line_reader_with_index hp hF.1
  have hreg₀ : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e :=
    ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ he => he.1).and (ae_logProps hp hq)
  have hreg : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e ∧ Continuous e.tipLog :=
    ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ he => he.1).and ((ae_logProps hp hq).and (ae_continuous_tipLog hp hq))
  have hgen : ∀ᵐ y ∂wpField p.r, (F y).generated ∧ (F y).normalized :=
    ae_planeVersion_of_property hp hF (Q := fun e => e.generated ∧ e.normalized)
      ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ he => ⟨he.1,he.2.2⟩)
  obtain ⟨B,hB,hBe⟩ := exists_measurable_bankRead p
  have hlim := ae_canonicalBank_limit hp (hg.2.2.2.1 0) hF hreg₀ J hJ L hshape hread B hB hBe
  have heq := ae_dyadic_bank_equality hp hF hMix.1 hgen J B hBe hlim
  have hdiff := relative_driver_of_bank_equality hp J ((θ 1-θ 0)*p.σ) heq
  refine fixed_pair_between_of_relative_driver hp hq hg hd hF hreg hMix ?_ J L hLm hshape hread hdiff
  intro φ δ hδ h0 h1 h2
  filter_upwards [ae_ordering_of_sublinear hp hq hδ h0 h1 h2] with x hx
  exact ⟨fun i j => ⟨(hx.2.2.1 i j).1,(hx.2.2.1 i j).2.1⟩,hx.2.1,hx.2.2.2⟩

end IGBlueprint.Lib.N29_2
