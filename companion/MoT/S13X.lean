import MoT.S13XD
import MoT.S13XE

/-!
# 13.X: reflection (`17-splits.tex` 126 to 131)

Shorter than the plan: the mirror `mR` of a cut chain is a measurable involution, so 13.C2 and 13.R1 are
not needed (that the sides are random variables is contained in the hypothesis on their law), and 13.C1 only for one curve, where 12.G gives it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13X

open MoT.Anc MoT.Sk13

/-- **13.X, reflection** (`17-splits.tex` 126 to 131). The reflection `z ↦ -z̄` of all beads exchanges the two sides of a cut
and the two weights, keeps matching, and keeps the laws of the wedges. -/
theorem reflection {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    Measurable flip ∧
    (∀ W > 0, HasLawOn (rawWedge γ W) (fun r => plainBeads γ (r.map flip)) (wedge γ W)) ∧
    ∀ (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ], (∀ᵐ r ∂ρ, RegChain γ r) →
      (∀ᵐ r ∂ρ.map (RawChain.map flip), RegChain γ r) ∧
      ∀ x > 0, ∀ y > 0,
        (∀ (ρA ρB : Measure (RawChain HField)) [IsProbabilityMeasure ρA] [IsProbabilityMeasure ρB],
          HasLawOn (cutAux γ x y ρ) (sides γ) ((ρA.map (plainBeads γ)).prod (ρB.map (plainBeads γ))) →
          HasLawOn (cutAux γ y x (ρ.map (RawChain.map flip))) (sides γ)
            (((ρB.map (RawChain.map flip)).map (plainBeads γ)).prod ((ρA.map (RawChain.map flip)).map (plainBeads γ)))) ∧
        (CutMatches γ (cutAux γ x y ρ) → CutMatches γ (cutAux γ y x (ρ.map (RawChain.map flip)))) := by
  refine ⟨measurable_flip, fun W _ => rawWedge_flip hγ W, fun ρ _ hρ => ⟨?_, fun x hx y hy => ⟨fun ρA ρB _ _ h => ?_, fun h => ?_⟩⟩⟩
  · -- the mirrored chain is regular; `RegChain` need not be measurable, so a measurable set of full measure is taken
    obtain ⟨G, hG, hGm, hG0⟩ := ae_iff_exists_measurableSet_conull hρ
    have h1 : ∀ᵐ r ∂ρ.map (RawChain.map flip), r.map flip ∈ G := by
      refine (ae_map_iff measurable_mapFlip.aemeasurable (measurable_mapFlip hGm)).2 ?_
      filter_upwards [hG0] with r hr
      show (r.map flip).map flip ∈ G
      rwa [map_invol flip_flip]
    filter_upwards [h1] with r hr
    have := reg_flip (hG _ hr)
    rwa [map_invol flip_flip] at this
  · rw [← cutAux_mir hγ hx hy ρ]
    let g : Chain (Bead γ) × Chain (Bead γ) → Chain (Bead γ) × Chain (Bead γ) := fun p => (cF γ p.2, cF γ p.1)
    have hg : Measurable g := (measurable_cF.comp measurable_snd).prodMk (measurable_cF.comp measurable_fst)
    have h1 : ∀ᵐ r ∂cutAux γ x y ρ, sides γ (mR r) = g (sides γ r) := by
      filter_upwards [ae_goodC hγ hx hy ρ, ae_labelled ρ (hρ.mono fun _ h => h.labels)] with r h2 h3
      obtain ⟨d, a1, a2⟩ := sector_mir (γ := γ) h3 h2 .left
      obtain ⟨e, b1, b2⟩ := sector_mir (γ := γ) h3 h2 .right
      refine Prod.ext ?_ ?_
      · show sector γ (sideOf Side.right.opp) (mR r) = cF γ (sector γ (sideOf .right) r)
        rw [b1, b2, cF_plain]
      · show sector γ (sideOf Side.left.opp) (mR r) = cF γ (sector γ (sideOf .left) r)
        rw [a1, a2, cF_plain]
    have h4 : AEMeasurable (fun r => sides γ (mR r)) (cutAux γ x y ρ) :=
      (hg.comp_aemeasurable h.1).congr (h1.mono fun _ e => e.symm)
    have h5 : AEMeasurable (sides γ) ((cutAux γ x y ρ).map mR) := by
      have e : ((cutAux γ x y ρ).map mR).map mR = cutAux γ x y ρ := by
        rw [Measure.map_map measurable_mR measurable_mR, show mR ∘ mR = id from funext mR_mR, Measure.map_id]
      rw [← e] at h4
      have h6 := h4.comp_measurable measurable_mR
      have e2 : (fun r => sides γ (mR r)) ∘ mR = sides γ := funext fun r => by simp only [Function.comp, mR_mR]
      rwa [e2] at h6
    refine ⟨h5, ?_⟩
    have hp : ∀ ρ' : Measure (RawChain HField), (ρ'.map (plainBeads γ)).map (cF γ) = (ρ'.map (RawChain.map flip)).map (plainBeads γ) := fun ρ' => by
      rw [Measure.map_map measurable_cF (measurable_plainBeads γ), Measure.map_map (measurable_plainBeads γ) measurable_mapFlip]
      exact congrArg (fun f => ρ'.map f) (funext cF_plain)
    have e3 : g = Prod.map (cF γ) (cF γ) ∘ Prod.swap := rfl
    calc ((cutAux γ x y ρ).map mR).map (sides γ) = (cutAux γ x y ρ).map (fun r => sides γ (mR r)) :=
          AEMeasurable.map_map_of_aemeasurable h5 measurable_mR.aemeasurable
      _ = (cutAux γ x y ρ).map (g ∘ sides γ) := Measure.map_congr h1
      _ = ((cutAux γ x y ρ).map (sides γ)).map g := (AEMeasurable.map_map_of_aemeasurable hg.aemeasurable h.1).symm
      _ = _ := by
        rw [h.2, e3, ← Measure.map_map (measurable_cF.prodMap measurable_cF) measurable_swap, Measure.prod_swap,
          ← Measure.map_prod_map _ _ measurable_cF measurable_cF, hp, hp]
  · unfold CutMatches at h ⊢
    rw [← cutAux_mir hγ hx hy ρ]
    obtain ⟨G, hG, hGm, hG0⟩ := ae_iff_exists_measurableSet_conull (h.and (ae_goodC hγ hx hy ρ))
    have h1 : ∀ᵐ r ∂(cutAux γ x y ρ).map mR, mR r ∈ G := by
      refine (ae_map_iff measurable_mR.aemeasurable (measurable_mR hGm)).2 ?_
      filter_upwards [hG0] with r hr
      show mR (mR r) ∈ G
      rwa [mR_mR]
    filter_upwards [h1] with r hr
    have := cut_mir (hG _ hr).2 (hG _ hr).1
    rwa [mR_mR] at this

end MoT.S13X
