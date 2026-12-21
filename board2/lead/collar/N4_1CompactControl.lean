import Mathlib.Probability.Process.Adapted
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Uniform bounds on a fixed compact spatial collar can be read from
a countable dense set and vary continuously with the capacity clock. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem adapted_compact_sup {Ω Z : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    [TopologicalSpace Z] [CompactSpace Z] [SeparableSpace Z] [Nonempty Z]
    {F : ℝ≥0 → Z → Ω → ℝ}
    (hF : ∀ z, Adapted 𝓕 (fun t ω => F t z ω))
    (hc : ∀ ω, Continuous fun p : ℝ≥0 × Z => F p.1 p.2 ω) :
    let X := fun t ω => sSup (range fun z => F t z ω)
    Adapted 𝓕 X ∧ (∀ ω, Continuous (X · ω)) ∧ ∀ t ω z, F t z ω ≤ X t ω := by
  intro X
  have hcont (t : ℝ≥0) (ω : Ω) : Continuous (fun z : Z => F t z ω) :=
    (hc ω).comp (continuous_const.prodMk continuous_id)
  have hb (t : ℝ≥0) (ω : Ω) : BddAbove (range fun z => F t z ω) :=
    (isCompact_range (hcont t ω)).bddAbove
  have he (t : ℝ≥0) (ω : Ω) : X t ω = ⨆ n : ℕ, F t (denseSeq Z n) ω := by
    let A := range fun n : ℕ => F t (denseSeq Z n) ω
    have hsub : A ⊆ range fun z => F t z ω := by rintro x ⟨n,rfl⟩; exact ⟨denseSeq Z n,rfl⟩
    have hA : BddAbove A := (hb t ω).mono hsub
    have hclosed : IsClosed ((fun z : Z => F t z ω) ⁻¹' Iic (sSup A)) :=
      isClosed_Iic.preimage (hcont t ω)
    have hd : range (denseSeq Z) ⊆ (fun z : Z => F t z ω) ⁻¹' Iic (sSup A) := by
      rintro z ⟨n,rfl⟩
      exact le_csSup hA ⟨n,rfl⟩
    have hfull : (univ : Set Z) ⊆ (fun z : Z => F t z ω) ⁻¹' Iic (sSup A) := by
      rw [← (denseRange_denseSeq Z).closure_range]
      exact closure_minimal hd hclosed
    change sSup (range fun z => F t z ω) = sSup A
    apply le_antisymm
    · exact csSup_le (range_nonempty _) (fun x ⟨z,hz⟩ => hz ▸ hfull (mem_univ z))
    · exact csSup_le_csSup (hb t ω) (range_nonempty _) hsub
  refine ⟨?_,?_,fun t ω z => le_csSup (hb t ω) ⟨z,rfl⟩⟩
  · intro t
    have h : Measurable[𝓕 t] (fun ω => ⨆ n : ℕ, F t (denseSeq Z n) ω) :=
      Measurable.iSup fun n => hF (denseSeq Z n) t
    convert h using 1
    funext ω
    exact he t ω
  · intro ω
    have h := (isCompact_univ : IsCompact (univ : Set Z)).continuous_sSup
      (f := fun t z => F t z ω) (hc ω)
    simpa only [image_univ] using h

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.adapted_compact_sup
