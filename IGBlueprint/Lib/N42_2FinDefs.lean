import IGBlueprint.Lib.N42_2FinEnd
import IGBlueprint.Lib.N42_2FinOld

/-!
# Node 42.2: the steps of the comparison with the old path

The retained tip chord, mapped by the retained chart, is an initial part of the old path. The steps:

* `TurnStep422`: along a good path of states the current field is the first field read in the current
  chart, with the argument of the derivative normalised at the seen real points;
* `OldStep422`: the old word may be replaced by the normal word of the same wall data;
* `FollowStep422`: for a fixed retained state, almost every tip chord, read in the inverted chart, is
  an initial part of the old path as long as it stays over the seen set;
* `EndStep422`: the mapped tip chord stays over the seen set before its end;
* `PrefixStep422`: the prefix relation is a Borel set, which allows to pass from the fibres over the
  retained state back to the law of the field.

`caps422_of` in the module `N42_2FinAsm` derives the comparison from these steps.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N42_1Fin

/-- The current field is the first field read in the current chart. -/
def TurnStep422 (k : ℝ) : Prop :=
  ∀ (b : Steps) (u : BoundaryPlan) (h : HField), Path k b u h → ∀ n : ℕ,
    (Outward.atStage k b u h n).state.done = false →
    Read422 k (Outward.atStage k b u h n).state.chart (Outward.atStage k b u h n).state.past h
      (Outward.atStage k b u h n).state.h

/-- The normal word of the same wall data. -/
def OldStep422 (K : ℝ) : Prop :=
  ∀ (v : Word) (b : Steps), Fits422 K v b → Fits422 K (b.innerWord K) b

/-- The tip chord of a fixed retained state follows the old path over the seen set. -/
def FollowStep422 (K : ℝ) : Prop :=
  ∀ (b : Steps) (u : BoundaryPlan) (f : SphereMap) (q : Curve) (w : Word) (l : ℝ), b.valid →
    Fit (dual K) b u f q w l → Hol f → (b.innerWord K).ready → (innerOf K (l, w)).ready →
    ∀ Φ : Fam K (b.innerWord K),
    ∀ᵐ p ∂paired K (innerOf K (l, w)), p.1.run 0 = pt 0 → p.1.trace ⊆ closure half →
      ∀ h h' : HField, Read422 (dual K) f q h h' → Φ.good (signedIn (dual K) h) →
      p.2 = signedIn (dual K) h' → ∀ T ∈ unitInterval,
      (∀ t ∈ Icc 0 T, Seen422 f q (p.1.run t)) →
      ((p.1.part 0 T).map (inv422 f)).Prefix (graphPath K (b.innerWord K) (signedIn (dual K) h))

/-- The mapped tip chord stays over the seen set before its end. -/
def EndStep422 (K : ℝ) : Prop :=
  ∀ (c : Outward) (d : Curve), Geo c.state.chart c.state.past → Clean422 K c →
    (c.tipChord K).run 0 = pt 0 → (c.tipChord K).trace ⊆ closure half →
    (∀ T ∈ unitInterval,
      (∀ t ∈ Icc 0 T, Seen422 c.state.chart c.state.past ((c.tipChord K).run t)) →
      (((c.tipChord K).part 0 T).map (inv422 c.state.chart)).Prefix d) →
    ∀ t ∈ Ico (0 : ℝ) 1, ((D422 K c).part 0 t).Prefix (d.map exchange)

/-- The prefix relation is a Borel set. -/
def PrefixStep422 : Prop := MeasurableSet {p : Curve × Curve | p.1.Prefix p.2}

theorem turnStep422 (k : ℝ) : TurnStep422 k := fun _ _ _ hp n hd => read_path hp n hd

theorem oldStep422 {K : ℝ} (hK : 0 < K) : OldStep422 K := fun _ _ hm => inner_fits hK hm

theorem followStep422 {K : ℝ} (hK : 0 < K) (h41 : Local41 K) : FollowStep422 K :=
  fun _ _ _ _ _ _ hb hFit hf hr0 hr1 Φ => tip_follow hK h41 hb hFit hf hr0 hr1 Φ

theorem endStep422 (K : ℝ) : EndStep422 K :=
  fun _ _ hG hd h0 hsub hF _ ht => prefix_of_follow hG hd h0 hsub hF ht

theorem prefixStep422 : PrefixStep422 := measurable_prefix

end IGBlueprint.Lib.N42_2
