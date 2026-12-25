import MoT.S13R1I
import MoT.S13R1J
import MoT.SRO4

/-!
# 13.R1 and 13.R2: labels and charts do not matter (`17-splits.tex` 51 to 65; `21-thin.tex` 232)

Exactly, `S13R1.same_matching`.

A regular chain has a normal form (parts A to D): the beads in the order of their labels, numbered by their areas, each in the chart in which the half-disk
has the area `min (1, half of the area)`. It is a Borel function of the chain of surfaces, so it has the same law for both representations. With independent curves
whose law is invariant under dilations the normal form has independent curves again (part E). Disintegration over the normal form gives, for almost every
chain of the one law, a chain of the other law with the same normal form (`lift_ae`). Sectors and matching are transferred for each sample (parts G, H, I).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint MoT.Anc MoT.Sk13

namespace MoT.S13R1

open scoped Topology NNReal ENNReal Real Classical in
/-- **13.R1, the law**: two laws of labelled fields with the same law of the ordered chain of surfaces, one of them on regular chains. -/
theorem same_law : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {ρ ρ' : Measure (RawChain HField)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (h : ρ.map (plainBeads γ) = ρ'.map (plainBeads γ)) (hreg : ∀ᵐ r ∂ρ', RegChain γ r),
    ((∀ᵐ r ∂ρ, RegChain γ r) ∧
      ∀ Q : RawChain HField → Prop, (∀ᵐ r ∂ρ', Q r) → ∀ᵐ r ∂ρ, ∃ r', Q r' ∧ plainBeads γ r' = plainBeads γ r) ∧
    ∀ {n : ℕ} (v : Fin (n + 1) → ℝ), (∀ i, 0 < v i) →
      HasLawOn (decorate ρ (fanLaw γ v)) (fun r => (beads γ r, fun i => sector γ i r))
        ((decorate ρ' (fanLaw γ v)).map fun r => (beads γ r, fun i => sector γ i r)) ∧
      ∀ Q : RawChain (Dec hWin n) → Prop, (∀ᵐ r ∂decorate ρ' (fanLaw γ v), Q r) →
        ∀ᵐ r ∂decorate ρ (fanLaw γ v), ∃ r', Q r' ∧ beads γ r' = beads γ r := by
  intro γ hγ ρ ρ' _ _ h hreg
  have hg : ∀ᵐ r ∂ρ', IsGood γ r := hreg.mono fun _ => good_of_reg
  refine ⟨⟨?_, fun Q hQ => lift_plain h hg hQ⟩, fun {n} v hv => ?_⟩
  · filter_upwards [lift_plain h hg hreg] with r ⟨r', hr', e⟩
    exact reg_congr e.symm hr'
  · have := (SRO4.fanLaw_spec hγ v hv).2.1
    obtain ⟨G, h1, h2, h3⟩ := exists_good hγ v hv
    exact ⟨sectors_law h1 h3 (inv_fan hγ v hv) h2 h hg, fun Q hQ => lift_deco h hg (inv_fan hγ v hv) hQ⟩

open scoped Topology NNReal ENNReal Real Classical in
/-- **13.R2, matching**: if the cut matches for one regular representation, it matches for every one. -/
theorem same_matching : ∀ {γ x y : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) {ρ ρ' : Measure (RawChain HField)} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ρ'] (h : ρ.map (plainBeads γ) = ρ'.map (plainBeads γ)) (hreg : ∀ᵐ r ∂ρ', RegChain γ r)
    (hm : CutMatches γ (cutAux γ x y ρ')), CutMatches γ (cutAux γ x y ρ) := by
  intro γ x y hγ hx hy ρ ρ' _ _ h hreg hm
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hg : ∀ᵐ r ∂ρ', IsGood γ r := hreg.mono fun _ => good_of_reg
  have : IsProbabilityMeasure (adjLaw (γ ^ 2) (x - 2) (y - 2)) :=
    Lib.StageLaw.isProbabilityMeasure_chordal hk (Lib.N7_1.legal_adj (by linarith) (by linarith)).1
  have : IsProbabilityMeasure (oneCurve (adjLaw (γ ^ 2) (x - 2) (y - 2))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_iff.2 fun _ => measurable_id).aemeasurable).2 inferInstance
  have hr : ∀ᵐ r ∂ρ, RegChain γ r := by
    filter_upwards [lift_plain h hg hreg] with r ⟨r', hr', e⟩
    exact reg_congr e.symm hr'
  show ∀ᵐ r ∂decorate ρ (oneCurve (adjLaw (γ ^ 2) (x - 2) (y - 2))), _
  filter_upwards [lift_deco h hg (inv_chord hk) hm, ae_forget (μ := oneCurve (adjLaw (γ ^ 2) (x - 2) (y - 2))) hr] with r ⟨r', H, e⟩ h1
  exact cut_congr e.symm h1 H

end MoT.S13R1
