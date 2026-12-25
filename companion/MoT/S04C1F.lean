import MoT.S10Ca
import MoT.S03F3M
import MoT.Anc_3_text2Def

/-!
# 4.C1b, part F: the reflection `z ↦ -z̄` exchanges the lengths of the banks (for every field)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C1

theorem edge_flip (z : ℂ) : edgeBump (-star z) = edgeBump z := by
  have h : ‖4 * (-star z - Complex.I / 2)‖ = ‖4 * (z - Complex.I / 2)‖ := by
    have e : 4 * (-star z - Complex.I / 2) = -star (4 * (z - Complex.I / 2)) := by
      (apply Complex.ext <;> simp); ring
    rw [e, norm_neg, norm_star]
  rw [S10.edgeBump_eq, S10.edgeBump_eq, radialMollifier, radialMollifier, h]

theorem scale_flip (s x : ℝ) (z : ℂ) : atScale edgeBump (x : ℂ) s (-star z) = atScale edgeBump ((-x : ℝ) : ℂ) s z := by
  unfold atScale
  have e : (Real.exp s : ℂ) * (-star z - x) = -star ((Real.exp s : ℂ) * (z - ((-x : ℝ) : ℂ))) := by
    (apply Complex.ext <;> simp); ring
  rw [e, edge_flip]

theorem dens_flip (γ : ℝ) (h : HField) (s x : ℝ) : lenDens γ (Anc.flipFld h) s x = lenDens γ h s (-x) := by
  obtain ⟨ψ, h1, h2⟩ := S03F3.flip_eval h (S10.edT s x)
  have e : ψ = S10.edT s (-x) := by ext z; rw [h1, S10.edT_coe, S10.edT_coe, scale_flip]
  subst e
  unfold lenDens
  rw [show Anc.flipFld h (asTest hWin (atScale edgeBump x s)) = _ from h2]
  rfl

theorem app_flip (γ : ℝ) (h : HField) (n : ℕ) : lenApp γ (Anc.flipFld h) n = (lenApp γ h n).map (MeasurableEquiv.neg ℝ) := by
  ext B hB
  rw [MeasurableEquiv.map_apply, lenApp, lenApp, withDensity_apply _ hB, withDensity_apply _ ((MeasurableEquiv.neg ℝ).measurable hB)]
  simp only [dens_flip]
  have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun x => ENNReal.ofReal ((n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), lenDens γ h s (-x))) B
  rw [← h1]
  simp only [neg_neg]
  rfl

theorem vague_neg {νs : ℕ → Measure ℝ} {ν : Measure ℝ} (H : QuantumZipper.IsVagueLimitOnR {0}ᶜ νs ν) :
    QuantumZipper.IsVagueLimitOnR {0}ᶜ (fun j => (νs j).map (MeasurableEquiv.neg ℝ)) (ν.map (MeasurableEquiv.neg ℝ)) := by
  obtain ⟨h1, h2, h3⟩ := H
  have e0 : (MeasurableEquiv.neg ℝ) ⁻¹' ({0}ᶜ)ᶜ = ({0}ᶜ)ᶜ := by ext x; show ¬ -x ≠ 0 ↔ ¬ x ≠ 0; simp
  refine ⟨by rw [MeasurableEquiv.map_apply, e0]; exact h1, fun K hK hK' => ?_, fun f hf hfc hfs => ?_⟩
  · rw [MeasurableEquiv.map_apply]
    refine h2 _ ((Homeomorph.neg ℝ).isCompact_preimage.2 hK) fun x hx h0 => hK' (show -x ∈ K from hx) ?_
    show -x = 0
    rw [show x = 0 from h0, neg_zero]
  · simp only [integral_map_equiv]
    refine h3 (fun x => f (-x)) (hf.comp continuous_neg) (hfc.comp_homeomorph (Homeomorph.neg ℝ)) fun x hx h0 => ?_
    have h4 : tsupport (fun x => f (-x)) = (Homeomorph.neg ℝ) ⁻¹' tsupport f := tsupport_comp_eq_preimage f (Homeomorph.neg ℝ)
    rw [h4] at hx
    refine hfs (show -x ∈ tsupport f from hx) ?_
    show -x = 0
    rw [show x = 0 from h0, neg_zero]

theorem map_neg_neg (ν : Measure ℝ) : (ν.map (MeasurableEquiv.neg ℝ)).map (MeasurableEquiv.neg ℝ) = ν := by
  ext B hB
  rw [MeasurableEquiv.map_apply, MeasurableEquiv.map_apply]
  congr 1; ext x; show - -x ∈ B ↔ _; rw [neg_neg]

/-- The length of the reflected field is the reflected length. -/
theorem len_flip (γ : ℝ) (h : HField) : qLen γ (Anc.flipFld h) = (qLen γ h).map (MeasurableEquiv.neg ℝ) := by
  have e : lenSeq γ (Anc.flipFld h) = fun j => (lenSeq γ h j).map (MeasurableEquiv.neg ℝ) := funext fun j => app_flip γ h _
  by_cases H : ∃ ν, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) ν
  · have h1 : QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) (qLen γ h) := by
      unfold qLen qLenOn; rw [dite_eq_left H]; exact H.choose_spec
    have h2 := vague_neg h1
    rw [← e] at h2
    have H' : ∃ ν, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (Anc.flipFld h)) ν := ⟨_, h2⟩
    have h3 : QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (Anc.flipFld h)) (qLen γ (Anc.flipFld h)) := by
      unfold qLen qLenOn; rw [dite_eq_left H']; exact H'.choose_spec
    exact QuantumZipper.CoordChange.isVagueLimitOnR_unique isOpen_compl_singleton h3 h2
  · have H' : ¬∃ ν, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (Anc.flipFld h)) ν := by
      rintro ⟨ν, hν⟩
      have h2 := vague_neg hν
      rw [e] at h2
      simp only [map_neg_neg] at h2
      exact H ⟨_, h2⟩
    unfold qLen qLenOn
    rw [dite_eq_right H, dite_eq_right H', Measure.map_zero]

/-- The reflection exchanges the banks. -/
theorem bank_flip (γ : ℝ) (h : HField) : bankTotal γ (Anc.flipFld h) .right = bankTotal γ h .left := by
  rw [bankTotal_eq, bankTotal_eq, len_flip, MeasurableEquiv.map_apply]
  congr 1
  ext x
  show 0 < Side.sign .right * -x ↔ 0 < Side.sign .left * x
  simp [Side.sign]

end MoT.S04C1
