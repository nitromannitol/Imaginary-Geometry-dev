import IGBlueprint.Lib.PrintedP4Full3Mixture
import IGBlueprint.Lib.PrintedP4FullAssembly
import IGBlueprint.Lib.PrintedP4Full3Law
import IGBlueprint.Lib.PrintedP4Full3Mean
import IGBlueprint.Lib.PrintedP4Full3Values
import IGBlueprint.Lib.PrintedP4Full3TipHolds

/-!
# IG IV, Theorem 1.8, full form, version 3, narrow gaps

The clauses about the dense lines and the start are version 1's (`full_follows_ray`,
`full_follows_line`, `full_follows_unstopped`, `interior_line_graph`). Stops with values in `[-∞, ∞]`
add the law of the field (`full2_law_holds`), the mean (`full2_mean_holds`), the values of the mean
(`full2_values_holds`), the tip (`full2_tip_holds`) and the mixture (`full2_mixture`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

variable {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ}

variable {k : ℝ} {b : Steps} {h : Ω → HField} {x φ : Fin p → ℝ} {z : Fin q → ℂ} {θ : Fin q → ℝ}
  {η : Fin p → Ω → ℝ≥0 → ℂ} {ζ : Fin p → Ω → ℝ≥0∞} {γ : Fin q → Ω → Ray}
  {ξ : Fin N → Fin p ⊕ Fin q} {σ : Fin N → Ω → ℝ≥0∞} {ρ : Fin N → Ω → EReal}

/-- Lemma law: the law of the field given the record and the mean (version 1: `UnionLawFull`). -/
theorem full2_law (P : Measure Ω) [IsProbabilityMeasure P]
    (H₀ : Full2Hyp P k b h x φ z θ η ζ γ ξ σ ρ) :
    AEMeasurable (rec2 η ζ z γ k θ ξ σ ρ) P ∧ ∃ M : Ω → HField, AEMeasurable M P ∧
      (∀ᵐ ω ∂P, HarmonicDist (M ω) (rest2 η z γ k θ ξ σ ρ ω)) ∧
      GreenGiven P (readSigma P (fun ω => (rec2 η ζ z γ k θ ξ σ ρ ω, M ω))) h M
        (rest2 η z γ k θ ξ σ ρ) :=
  full2_law_holds P H₀

/-- Lemma mean: the mean is a function of the record (version 1: `UnionMeanFull`). -/
theorem full2_mean (P : Measure Ω) [IsProbabilityMeasure P]
    (H₀ : Full2Hyp P k b h x φ z θ η ζ γ ξ σ ρ) (M : Ω → HField) (hM : AEMeasurable M P)
    (hharm : ∀ᵐ ω ∂P, HarmonicDist (M ω) (rest2 η z γ k θ ξ σ ρ ω))
    (hgreen : GreenGiven P (readSigma P (fun ω => (rec2 η ζ z γ k θ ξ σ ρ ω, M ω))) h M
      (rest2 η z γ k θ ξ σ ρ)) :
    ∀ χ : HTest, ∃ F : Rec2 N → ℝ, Measurable F ∧
      ∀ᵐ ω ∂P, M ω χ = F (rec2 η ζ z γ k θ ξ σ ρ ω) :=
  full2_mean_holds P H₀ M hM hharm hgreen

/-- Lemma values: the values of the mean on the two kinds of lines and on the real line. -/
theorem full2_values (P : Measure Ω) [IsProbabilityMeasure P]
    (H₀ : Full2Hyp P k b h x φ z θ η ζ γ ξ σ ρ) (M : Ω → HField)
    (hharm : ∀ᵐ ω ∂P, HarmonicDist (M ω) (rest2 η z γ k θ ξ σ ρ ω))
    (hgreen : GreenGiven P (readSigma P (rec2 η ζ z γ k θ ξ σ ρ)) h M
      (rest2 η z γ k θ ξ σ ρ))
    (hF : ∀ χ : HTest, ∃ F : Rec2 N → ℝ, Measurable F ∧
      ∀ᵐ ω ∂P, M ω χ = F (rec2 η ζ z γ k θ ξ σ ρ ω)) :
    ∀ᵐ ω ∂P,
      (∀ j i, ξ j = .inr i →
        let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
        ∀ u ∈ A.I, (u : EReal) < ρ j ω → BankedIn k (M ω) A (rest2 η z γ k θ ξ σ ρ ω) u) ∧
      (∀ j i, ξ j = .inl i →
        let B := boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))
        ∀ u ∈ B.I, B.pos u ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ j ω} →
          BankedIn k (M ω) B (rest2 η z γ k θ ξ σ ρ ω) u) ∧
      (∀ y : ℝ, (∀ j, (y : ℂ) ∉ seen2 η z γ k θ ξ σ ρ j ω) → y ∉ b.changes →
        Tendsto (hvalue (M ω)) (𝓝[rest2 η z γ k θ ξ σ ρ ω] (y : ℂ)) (𝓝 (b.value y))) :=
  full2_values_holds P H₀ M hharm hgreen hF

/-- Lemma tip: the free tip at a finite stop. -/
theorem full2_tip (P : Measure Ω) [IsProbabilityMeasure P]
    (H₀ : Full2Hyp P k b h x φ z θ η ζ γ ξ σ ρ) :
    ∀ᵐ ω ∂P, ∀ j i, ξ j = .inr i → (∀ l, ξ l = ξ j → l ≤ j) →
      let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
      ∀ s : ℝ, ρ j ω = (s : EReal) → s ∈ A.I → A.pos s ∉ others2 η z γ k θ ξ σ ρ j ω →
        tipGerm (z i) (γ i ω) k (θ i) (h ω) (others2 η z γ k θ ξ σ ρ j ω)
          (rest2 η z γ k θ ξ σ ρ ω) s :=
  full2_tip_holds P H₀

theorem commutationHalfPlaneFull2Narrow_holds : CommutationHalfPlaneFull2Narrow := by
  intro Ω _ P _ k b h hk hb hh hlaw p q x φ z θ η ζ γ hη hγ hind hgap N ξ σ ρ hm hζ hmono
    rec₁ before hzero hsl hsr zs C hzs hC record geo seen all rest others
  have H₀ : Full2Hyp P k b h x φ z θ η ζ γ ξ σ ρ :=
    ⟨hk, hb, hh, hlaw, hη, hγ, hind, hgap, hm, hζ, hmono, hzero, hsl, hsr⟩
  obtain ⟨hR, M, hM, hharm, hgreen'⟩ := full2_law P H₀
  have hF := full2_mean P H₀ M hM hharm hgreen'
  have hgreen : GreenGiven P (readSigma P (rec2 η ζ z γ k θ ξ σ ρ)) h M
      (rest2 η z γ k θ ξ σ ρ) := by
    rwa [readSigma_record_pair P (rec2 η ζ z γ k θ ξ σ ρ) M hF] at hgreen'
  have hvals := full2_values P H₀ M hharm hgreen hF
  have htip := full2_tip P H₀
  have hcl : ∀ j ω, IsClosed (seen j ω) := fun j ω => by
    dsimp only [seen]
    rcases ξ j with i | i
    · exact isClosed_closure
    · dsimp only [Sum.elim_inr]
      split_ifs
      · exact isClosed_closure
      · exact isClosed_empty
      · exact isClosed_closure
  have hmo : ∀ᵐ ω ∂P, ∀ j l : Fin N, l < j → ξ l = ξ j → σ l ω ≤ σ j ω ∧ ρ l ω ≤ ρ j ω := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun l => ?_
    by_cases hc : l < j ∧ ξ l = ξ j
    · exact (hmono l j hc.1 hc.2).mono fun ω h1 _ _ => h1
    · exact ae_of_all _ fun ω h1 h2 => absurd ⟨h1, h2⟩ hc
  let ρ' : Fin N → Ω → ℝ := fun j ω => (ρ j ω).toReal
  have hfr := full_follows_ray P k b h hk hb hh hlaw φ z θ γ hγ ξ ρ' seen hcl zs C hzs hC
  have hfl := full_follows_line P k b h hk hb hlaw x φ θ η ζ hη ξ σ seen hcl zs C hzs hC
  have hfu := full_follows_unstopped P k b h hk hb hh hlaw φ z θ γ hγ seen hcl zs C hzs hC
  have hgr := ae_all_iff.2 fun i => interior_line_graph k b h (z i) (θ i) (γ i) hk hb (hγ i)
  refine ⟨hR, M, hharm, hgreen, hF, ?_, full2_mixture P H₀ M hR hgreen⟩
  filter_upwards [hvals, htip, hmo, hfr, hfl, hfu, hgr] with ω hv ht hm' hr hl hu hg
  refine ⟨hv.1, hv.2.1, hv.2.2, ?_, ?_, ?_⟩
  · intro j i hj hlast A s hs hI hoff
    refine ⟨ht j i hj hlast s hs hI hoff, ?_⟩
    have htop : ρ j ω ≠ ⊤ := by rw [hs]; exact EReal.coe_ne_top s
    have hbot : ρ j ω ≠ ⊥ := by rw [hs]; exact EReal.coe_ne_bot s
    have hsv : ρ' j ω = s := by simp [ρ', hs]
    have hown : seen j ω = raySeen (z i) (γ i) k (θ i) (ρ' j) ω := by
      show Sum.elim _ _ (ξ j) = _
      rw [hj]
      exact (if_neg htop).trans (if_neg hbot)
    have hsub : ∀ l, ξ l = ξ j → seen l ω ⊆ seen j ω := by
      intro l e
      rcases (hlast l e).lt_or_eq with h1 | h1
      swap
      · rw [h1]
      have hle := (hm' j l h1 e).2
      have htl : ρ l ω ≠ ⊤ := fun hc => htop (top_le_iff.1 (hc ▸ hle))
      by_cases hbl : ρ l ω = ⊥
      · have he : seen l ω = ∅ := by
          show Sum.elim _ _ (ξ l) = _
          rw [e, hj]
          exact (if_neg htl).trans (if_pos hbl)
        rw [he]
        exact empty_subset _
      have hown' : seen l ω = raySeen (z i) (γ i) k (θ i) (ρ' l) ω := by
        show Sum.elim _ _ (ξ l) = _
        rw [e, hj]
        exact (if_neg htl).trans (if_neg hbl)
      rw [hown, hown']
      exact closure_mono (image_mono (inter_subset_inter_right _
        (Iic_subset_Iic.2 (EReal.toReal_le_toReal hle hbl htop))))
    intro t hst hv'
    have := hr j i hj hown hsub t (by rw [hsv]; exact hst) (by rw [hsv]; exact hv')
    rwa [hsv] at this
  · intro j i hj hlast
    have hown : ∀ l, ξ l = .inl i → seen l ω = lineSeen (η i) (σ l) ω := fun l e => by
      show Sum.elim _ _ (ξ l) = _
      rw [e]
      rfl
    refine hl j i hj (hown j hj) fun l e => ?_
    rcases (hlast l e).lt_or_eq with h1 | h1
    swap
    · rw [h1]
    rw [hown j hj, hown l (e.trans hj)]
    exact closure_mono (image_mono fun t htl => le_trans htl (hm' j l h1 e).1)
  · intro i _ hz A
    have hclosed : IsClosed (all ω) := isClosed_iUnion_of_finite fun j => hcl j ω
    exact ⟨hg i (all ω) hclosed hz, hu i⟩

end IGBlueprint.PrintedIV

#print axioms IGBlueprint.PrintedIV.commutationHalfPlaneFull2Narrow_holds
