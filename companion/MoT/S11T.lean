import MoT.S11TC

/-!
# 11.T: the zoom at the root of the slit (text Lemma 11.4, `13-roots.tex` 288 to 311)

Parts: A (the constant goes into the height; scale invariance of the
chord), B (the random constant is absorbed; the chord after its last visit), C (the three clauses).
-/

set_option autoImplicit false
noncomputable section

namespace MoT.S11T

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
/-- **11.T** (text 11.4). Random height, uniform on `[N, 2N]` and independent. (1) The zoomed field on a window together with the WHOLE
rescaled chord tends in total variation to the wedge of weight `w + 2` with an independent chord; (2) the scale tends to `0` in
probability; (3) the slit and the whole chord are close in the zoom. -/
theorem terminal_zoom : ∀ {γ w : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {S : Ω → IGBlueprint.Stage} {G : Ω → IGBlueprint.HField} {σ : IGBlueprint.Test IGBlueprint.hWin} (hγ : γ ∈ Set.Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : MoT.Anc.SlitSample γ w P S G σ),
    (∀ R > 0, Filter.Tendsto (fun N : ℝ => QuantumZipper.TV.tvDist
        ((P.prod (MoT.Anc.heightLaw N)).map fun q =>
          (MoT.Anc.near R (MoT.Anc.zoom γ (.len .left) 1 q.2 (MoT.Anc.fieldJ γ w σ (S q.1) (G q.1))),
            S11G.zoom (S q.1) (MoT.Anc.scaleJ γ w σ (S q.1) (G q.1) q.2)))
        (((MoT.Anc.unitWedge γ (w + 2) (.len .left)).map (MoT.Anc.near R)).prod
          ((IGBlueprint.stageLaw (γ ^ 2) (.adjacent (w - 2) 0)).map fun a => S11G.zoom a 1)))
      Filter.atTop (𝓝 0)) ∧
    (∀ δ > 0, Filter.Tendsto (fun N : ℝ => (P.prod (MoT.Anc.heightLaw N))
        {q | δ ≤ MoT.Anc.scaleJ γ w σ (S q.1) (G q.1) q.2}) Filter.atTop (𝓝 0)) ∧
    ∀ δ > 0, Filter.Tendsto (fun N : ℝ => (P.prod (MoT.Anc.heightLaw N))
        {q | δ ≤ S11G.cutError (S q.1) (MoT.Anc.lastVisit (S q.1)) (MoT.Anc.scaleJ γ w σ (S q.1) (G q.1) q.2)})
      Filter.atTop (𝓝 0) := fun hγ hw hS =>
  ⟨fun _ hR => zoom_tendsto hγ hw hS hR, fun _ hδ => scale_tendsto hγ hw hS hδ, fun _ hδ => cut_tendsto hγ hw hS hδ⟩

end MoT.S11T
