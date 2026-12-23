import IGBlueprint.Lib.N37_4FinLawGat
import IGBlueprint.Lib.N37_4FinLawDefs

/-!
# Node 37.4: `BankPath` from its pieces

`tracedIn`: `traced` for one nest. `covers`: a chart `c` whose nest `N'` contains the nest `N` of the view `v`, with the transition map.

The pieces:
* `ViewChange`: the path which is traced in a chart is traced in each view which it covers (4.1 for a fixed first ray).
* `CanonPath`: each nest of a view is covered by a chart in which the path is traced.
* `AwayTwin`: a twin whose first ray does not come back to the window. `TwinRead`: `CanonPath` from such twins.
`bankPath_from`: `BankPath` from `ViewChange`, `AwayTwin` and `TwinRead`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_8Prop (Twin)
open IGBlueprint.Lib.N28_4Fin (Pr cw)

/-- The path of the field in the view is an initial part of the response, in one nest. -/
def tracedIn {C : Window} (v : SlitView) (N : Nest) (p : Seed) (φ l r : ℝ) (L : ℂ → ℂ) (α : ℂ → ℝ) (a : Curve) (J : Measure (Reply C)) : Prop :=
  ∀ G, atOpening N p.q (Word.adjacent l r) G →
    ∀ᵐ x ∂J, a.join ((G (restrictField N.middle.inside (v.field p φ L α x.2))).map v.f) ∈ x.1.initial

/-- **The nest `N'` of the chart `c` contains the nest `N` of the view `v`**: `χ` is the transition map, with its derivative branch `β`. -/
def covers (c : SlitView) (N' : Nest) (v : SlitView) (N : Nest) (l r : ℝ) : Prop :=
  ∃ (χ : SphereMap) (β : ℂ → ℝ), Launch.valid N ⟨Word.adjacent l r, χ, β⟩ ∧
    (∀ x ∈ Ioo N.outer.l N.outer.r, Tendsto β (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0)) ∧
    (∀ z ∈ closure (onSphere N.outer.inside), v.f z = c.f (χ z)) ∧
    MapsTo χ (closure (onSphere N.outer.inside)) (onSphere N'.inner.inside ∪ realPt '' Ioo N'.inner.l N'.inner.r)

/-- **The change of the chart**, for one law with the Green form of the face. -/
def ViewChange : Prop := ∀ {C : Window} (p : Seed) (φ l r : ℝ) (M : Fld C) (J : Measure (Reply C)), IsProbabilityMeasure J →
  LQGMetric.ZBAdmissible C → Greenian C → HarmonicDist M (points C) →
  GreenGiven J ⊥ Prod.snd (fun _ => M) (fun _ => points C) →
  ∀ c v : SlitView, c.valid C → v.valid C → ∀ N N' : Nest, N.valid → N.outer.flat ⊆ v.I → N'.valid → N'.outer.flat ⊆ c.I →
    covers c N' v N l r → ∀ (L L' : ℂ → ℂ) (α α' : ℂ → ℝ), bankHeights v p φ l r L α M → bankHeights c p φ l r L' α' M →
      tracedIn c N' p φ l r L' α' (Curve.const (c.f (pt 0))) J → tracedIn v N p φ l r L α (Curve.const (v.f (pt 0))) J

/-- **Each nest of a view is covered by a chart in which the path is traced.** -/
def CanonPath : Prop := AeLaw fun p U θ a J => ∀ d : SlitFace, d.valid p U a → ¬ insideCompactly d.C U →
  J {y | Enters U y.1 d.C} ≠ 0 → ∀ M : Fld d.C, MeanIn d.C J M → ∀ v : SlitView, v.followsBanks d U a →
    ∀ N : Nest, N.valid → N.outer.flat ⊆ v.I → ∃ (c : SlitView) (N' : Nest) (L : ℂ → ℂ) (α : ℂ → ℝ),
      c.valid d.C ∧ N'.valid ∧ N'.outer.flat ⊆ c.I ∧ covers c N' v N (wl p θ) (wr p θ) ∧
      bankHeights c p (θ 1) (wl p θ) (wr p θ) L α M ∧
      tracedIn c N' p (θ 1) (wl p θ) (wr p θ) L α (Curve.const (c.f (pt 0))) (arrival d.C J)

/-- From the position at time `T` one can go to infinity off the window `V` and off the past. -/
def Free (e : PlaneRay) (T : ℝ) (V : Window) : Prop :=
  ∃ γ : ℝ → ℂ, Continuous γ ∧ γ 0 = e.η T ∧ Tendsto γ atTop (Bornology.cobounded ℂ) ∧ ∀ s > 0, γ s ∉ closure (points V) ∧ γ s ∉ e.trace T

/-- **A twin whose first ray does not come back.** If the first ray of a twin in the larger window `cw j` is outside of `cw i` at a time `T`, and
free there, some twin in `cw i` has the same first ray up to `T`, and after `T` its first ray stays off `cw i`. The property `Q` of the plane pair
is any property which holds almost surely. -/
def AwayTwin : Prop := ∀ {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω] (d : ConeSample p U Ω) (m : ℂ → ℝ) (P : Measure Ω),
  d.valid P m → ∀ {Q : Ray → Ray → PlaneField → Prop},
    (∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (h' : Ω' → PlaneField) (γ' : Ω' → Fin 2 → Ray),
      conicPair p P' d.θ h' γ' → ∀ᵐ x ∂P', Q (γ' x 0).ground ((γ' x 0).companion (γ' x 1)) ((γ' x 0).groundField p (h' x))) →
    ∀ᵐ x ∂P, ∀ i j k, Pr (cw i) (cw j) → Pr (cw j) (cw k) → insideCompactly (cw k) U →
      ∀ e₀ B₀ g₀ M₀, Twin p (d.θ 0) (d.θ 1) (d.h x) (d.first x) (d.second x) (cw j) e₀ B₀ g₀ M₀ →
        ∀ T, (∀ u < T, e₀.η u ∈ points (cw j)) → e₀.η T ∉ points (cw j) → Free e₀ T (cw i) →
          ∃ e B g M, Twin p (d.θ 0) (d.θ 1) (d.h x) (d.first x) (d.second x) (cw i) e B g M ∧ Q e.sequence B g ∧
            (∀ t ≤ T, e.η t = e₀.η t) ∧ ∀ t ≥ T, e.η t ∉ closure (points (cw i))

/-- **The reading of the twins.** -/
def TwinRead : Prop := AwayTwin → CanonPath

/-- **`BankPath` from its pieces.** -/
theorem bankPath_from (hView : ViewChange) (hTwin : AwayTwin) (hRead : TwinRead) (hFace : FaceStep) (hPass : PassStep) (hMeas : MeasStep)
    (hField : FieldStep) (hLocal : LocalStep) : BankPath := by
  intro p U Ω _ d m P hd K hK
  have hU : LQGMetric.ZBAdmissible U := hd.2.2.1.1.2
  filter_upwards [ae_fibre hFace hPass hMeas hField hLocal hd hK, hRead hTwin d m P hd K hK]
    with a ⟨D₀, G, F⟩ k1 f hf hi h0 M hM v hv L α hL N hN hNI
  have hr : ∀ C, Face U a C → Measurable fun h : Fld U => restrictField C h := fun C hC => N2_3R.measurable_restrictField hC.le
  have hC : Face U a f.C := hf.1
  have hadm : LQGMetric.ZBAdmissible f.C := InteractingSLE.GFF.zbAdmissible_mono hC.le hU
  have hpr : IsProbabilityMeasure (arrival f.C (K a)) := F.prob_arrival hr hC h0
  obtain ⟨c, N', L', α', h1, h2, h3, h4, h5, h6⟩ := k1 f hf hi h0 M hM v hv N hN hNI
  exact hView p _ _ _ M _ hpr hadm ⟨hC.nonempty, hadm⟩ hM.1
    (green_of_mean hadm hM.1 ((F.arrival_snd hr hC h0).trans hM.2)) c v h1 hv.1 N N' hN hNI h2 h3 h4 L L' α α' hL h5 h6

end IGBlueprint.Lib.N37_4Fin
