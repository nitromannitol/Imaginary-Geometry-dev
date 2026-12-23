import IGBlueprint.Lib.N72_4FinLnd
import IGBlueprint.Lib.N72_4FinHrdAsm

/-!
# Node 72.4: the restarts of a probe, in a small window (statement)

`Rst` is the fact on the flat word `adjacent h (-2-h)` which `OrdStep` and `ProbeStep` need. The charts of `Rg` have their image in the window, so the graph of
the whole half-plane is not allowed: each piece is read in a half disc, as a sample of a second word (5.1/4.1, comparison of matching launches).

A sample `(C, G)` is `Fine` if for each window `hb z R` on which `G` is a field `f` in the chart `y ↦ y + z`, as long as `C` stays in a disc of radius `R/c`:

* `start`: a first part of `C` is an ordinary graph of `adjacent h (-2-h)` over `f`;
* `land`: near each contact `t` with the negative line there is `η > 0` such that from each landing `b` in `(t-η, t]` the path until `t+η` is an ordinary graph of
  `adjacent h 0` over `f` (`η` does not depend on `b`; `b = t` is allowed if `t` is a landing);
* `rise`: each landing `t` is the end of an ordinary graph of some word `W`, which lands at a point of weight `h`; it starts as late as we like.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib

/-- **The path lands at the time `b`** on the negative line: it comes from an excursion in the open half-plane. -/
def LandsNeg (C : Curve) (b : ℝ) : Prop := (∃ y < (0 : ℝ), C.run b = realPt y) ∧ ∃ a ∈ Ico 0 b, ∀ r ∈ Ioo a b, C.run r ∈ half

/-- **A sample of the flat word whose restarts are ordinary graphs.** -/
structure Fine (k h : ℝ) (T : TestFamily) (c : ℝ) (C : Curve) (G : HField) : Prop where
  start : ∀ (z R : ℝ) (f : Fld (hb z R)), 0 < R →
    restrictField (N6_3Nest.semiCap R).inside G = coordField (N6_3Nest.semiCap R).inside (fun y => y + (z : ℂ)) (fun _ => 0) (chi k) f →
    ∀ t ∈ Ioo (0 : ℝ) 1, (C.part 0 t).trace ⊆ pt '' Metric.ball 0 (R/c) →
      Rg k T f (.adjacent h (-2-h)) ((C.part 0 t).map (translate (z : ℂ))) fun _ _ _ _ => True
  land : ∀ (z R : ℝ) (f : Fld (hb z R)), 0 < R →
    restrictField (N6_3Nest.semiCap R).inside G = coordField (N6_3Nest.semiCap R).inside (fun y => y + (z : ℂ)) (fun _ => 0) (chi k) f →
    ∀ t ∈ Ioo (0 : ℝ) 1, (∃ y < (0 : ℝ), C.run t = realPt y) → (C.part 0 t).trace ⊆ pt '' Metric.ball 0 (R/c) →
      ∃ η > 0, t + η < 1 ∧ ∀ b ∈ Ioc (t-η) t, LandsNeg C b →
        Rg k T f (.adjacent h 0) ((C.part b (t+η)).map (translate (z : ℂ))) fun _ _ _ _ => True
  rise : ∀ (z R : ℝ) (f : Fld (hb z R)), 0 < R →
    restrictField (N6_3Nest.semiCap R).inside G = coordField (N6_3Nest.semiCap R).inside (fun y => y + (z : ℂ)) (fun _ => 0) (chi k) f →
    ∀ t ∈ Ioo (0 : ℝ) 1, LandsNeg C t → (C.part 0 t).trace ⊆ pt '' Metric.ball 0 (R/c) →
      ∀ a₁ < t, ∃ a ∈ Ioo (max a₁ 0) t, ∃ W : Word, Rg k T f W ((C.part a t).map (translate (z : ℂ))) (Lands W h (translate (z : ℂ) (C.run t)))

/-- **Fact (ii)**: almost every sample of the flat word is `Fine`; the constant `c` does not depend on anything. -/
def Rst : Prop := ∃ c > (1 : ℝ), ∀ k h T, flowing k → (Word.adjacent h (-2-h)).ready → Full k T →
  ∀ᵐ u ∂paired k (.adjacent h (-2-h)), Fine k h T c u.1 u.2

end IGBlueprint.Lib.N72_4Fin
