import IGBlueprint.S29ConesData
import IGBlueprint.LensFields
import IGBlueprint.Lib.N29_5Projection
import IGBlueprint.Lib.N29_5Uniformize
import IGBlueprint.Lib.N29_8NameUnique
import IGBlueprint.Lib.N29_7WallsBase
import IGBlueprint.Lib.N29_1Fresh
import IGBlueprint.Lib.N28_4Polarity
import IGBlueprint.Lib.N34_3_NoiseDefs
import IGBlueprint.Lib.N34_4PocketNoise

/-! Node 34.4, `mark_lens`. `slit_lens`: for a conic pair the ground ray has, almost
surely, a based and scaled lens at every point off its trace. `mark_lens_of_canonical`:
the same on the law of the ground ray at a fixed point, given a conic pair whose almost
sure statements pass to that law (the shared canonical pair; not proved here).
`sorryAx` enters only through frozen inputs, inside `N29_8.ae_ground_strip`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N29_5

theorem slit_lens {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (h29_7 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
      Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1)))
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    ∀ᵐ x ∂P, ∀ y : ℂ, y ≠ 0 →
      y ∉ Complex.exp '' range (Ray.logPath ⊤ (γ x 0).ground) →
      ∃ j : Lens, j.based p (θ 0) (γ x 0).ground ∧ j.scaled ∧ y ∈ j.physical := by
  have h7 := (h29_7 p P θ h γ hp hk hg hd).2.1
  filter_upwards [Lib.N29_8.ae_ground_strip (γ := γ) (h := h) hp hk hg hd
    (Lib.N29_8.ae_sequence hp hk hg), h7] with x hx hbank y hy0 hy
  obtain ⟨b, hs⟩ := hx
  set a := sheets p (θ 0) (γ x 0).ground 0 with ha
  set c := sheets p (θ 0) (γ x 0).ground 1 with hc
  have hslit : y ∈ a.slitRegion := by
    have e : range a.pos = range (Ray.logPath ⊤ (γ x 0).ground) := by
      congr 1
      funext t
      show deck 0 (Ray.logPath ⊤ (γ x 0).ground t) = _
      simp [deck]
    unfold Passage.slitRegion
    rw [e, mem_compl_iff, mem_insert_iff, not_or]
    exact ⟨hy0, hy⟩
  have hpair := deckPair_of_strip hs
  obtain ⟨ζ, hζ, hey⟩ := exp_surjOn_gap hpair hslit
  rw [← gapRegion_eq hpair] at hζ
  set U := connectedComponentIn (a.gapRegion c) ζ with hU
  have hcomp : IsComp (a.gapRegion c) U := ⟨ζ, hζ, rfl⟩
  obtain ⟨x', y', hcell⟩ := (cells hs (pinOrder hs)).1 U hcomp
  obtain ⟨l, hl, hdl, -, -⟩ := uniformize hs (pinOrder hs) hcell
  obtain ⟨j, hj, hjd, hjs⟩ := (hbank l hl).1
  refine ⟨j, hj, hjs, ζ, ?_, hey⟩
  rw [hjd, hdl, hU]
  exact mem_connectedComponentIn hζ

/-- `mark_lens` of the sub-root, from a canonical conic pair (`htr`). -/
theorem mark_lens_of_canonical {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω)
    (γ : Ω → Fin 2 → Ray) (hk : flowing k) (hu : k < 4)
    (h29_7 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
      (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
      p.good → p.q < 4 → conicPair p P θ h γ →
      θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      let X := fun x => γ x 0
      let A := fun x => (X x).ground
      Recovers P (Ray.geometry ⊤ 0 ∘ X) A ∧
      (∀ᵐ x ∂P, absoluteBanks p (θ 0) (θ 1) (A x) ((X x).companion (γ x 1))) ∧
      Conditional P A (fun x => (X x).groundField p (h x)) (LensFields p (θ 0) (θ 1)))
    (htr : ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (H' : Ω' → PlaneField) (γ' : Ω' → Fin 2 → Ray),
      conicPair (Lib.N34_3.fp k) P' ![π/2,3*π/2] H' γ' ∧
      ∀ Q : Ray → Prop, (∀ᵐ x ∂P', Q (γ' x 0).ground) →
        ∀ᵐ a ∂P.map (Lib.N34_3.rayA γ), Q a)
    (y : ℂ) (hy : y ≠ 0) :
    ∀ᵐ a ∂P.map (Lib.N34_3.rayA γ), ∃ f : Lens,
      f.based (Lib.N34_3.fp k) (π/2) a ∧ f.scaled ∧ y ∈ f.physical := by
  obtain ⟨Ω', _, P', H', γ', hc, htr⟩ := htr
  refine htr _ ?_
  obtain ⟨hchi, hper⟩ := flow_params k hk.1 hu
  have hp : (Lib.N34_3.fp k).good := Lib.PlaneTurn.flow_good hk
  have hq : (Lib.N34_3.fp k).q < 4 := hu
  have hd : (![π/2,3*π/2] : Fin 2 → ℝ) 1 - (![π/2,3*π/2] : Fin 2 → ℝ) 0 ∈
      Ioo 0 ((Lib.N34_3.fp k).r/(Lib.N34_3.fp k).σ) := by
    have e : (Lib.N34_3.fp k).r/(Lib.N34_3.fp k).σ = 2*π := by
      change (Seed.flow k 0 0).r / chi k = 2*π
      rw [hper, mul_div_assoc, div_self hchi.ne', mul_one]
    rw [e]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have : IsProbabilityMeasure P' := hc.2.1
  obtain ⟨e, hm, hlaw, hseq⟩ := Lib.N29_7.exists_canonical_sample hc hp
  have hlawp : ∀ᵐ a ∂(Lib.N34_3.fp k).rayLaw, Lib.N29_1.LogProps a ∧ y ∉ range a.η :=
    (Lib.N29_1.ae_logProps hp hq).and (Lib.N28_4.polarity _ hp hq hy)
  have he : ∀ᵐ x ∂P', Lib.N29_1.LogProps (e x) ∧ y ∉ range (e x).η :=
    ae_of_ae_map hm (hlaw.symm ▸ hlawp)
  filter_upwards [slit_lens (Lib.N34_3.fp k) P' ![π/2,3*π/2] H' γ' h29_7 hp hq hc hd, he,
    hseq] with x hx hex hsx
  obtain ⟨i, hi⟩ := hsx
  have hg : (γ' x 0).ground = Lib.N29_7.groundOf (e x) :=
    Lib.N29_7.ground_of_sample hex.1.toTipProps hi
  refine hx y hy ?_
  rintro ⟨w, ⟨t, ht⟩, hw⟩
  refine hex.2 ⟨t, ?_⟩
  rw [hg, Lib.N29_7.groundOf, Lib.N29_1.logPath_sequence hex.1.toTipProps] at ht
  rw [← hw, ← ht, Lib.N29_1.exp_deck, Lib.N29_1.exp_tipLog (hex.1.tip t) (hex.1.ne t)]

end IGBlueprint.Lib.N34_4
