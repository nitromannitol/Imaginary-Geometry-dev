import IGBlueprint.Rectangles
import IGBlueprint.Lib.N14_4ChartLaw
import IGBlueprint.Lib.N15_4FinStop
import IGBlueprint.Lib.StrongMarkovWord
import IGBlueprint.Lib.StrongMarkovLive

/-!
# Node 11.4, step S6: the domain Markov property at the two gates (statements and paper)

The two clauses `markov₁`, `markov₂` of `Stroke.ValidW`. Laws only, no labels. Nothing is proved
here: the three statements are the propositions `GateMarkov`, `PrefixMarkov`, `JointRest`, for
the theorems `gate_markov`, `prefix_markov`, `joint_rest` to come.

**Gate `w` (`markov₁`).** `GateMarkov`: cut the chord of `d` at the first hit of the closed set
`Z`; on the cuts in `A` (all ending in `Z`) the law of (cut, rest) is the law of the cut times one
kernel `L`, and `L u` is the law of the chord in the slit data `gateData k d Z u`.

**Gate near `G` (`markov₂`).** `PrefixMarkov`: the same for a prefix stop and a word. `JointRest`:
if the laws of (cut, tail) depend measurably on a parameter `u`, then `condKernel` is one kernel,
jointly measurable in `(u, cut)`, which for almost every `u` is the slit law.

**Paper.** For every `k > 0` the strong Markov property of the chordal law holds at the first hit of
a closed set, and the kernel is the law of the whole rest of the curve, which may return to the gate
or swallow points (`k ≤ 2`, `2 < k ≤ 8/3`, `8/3 < k < 4` alike). This is `restart_live` in the
half-plane: given the cut `y`, the rest is the image by `segChart y` of a chordal curve with the
force points `segWord d.w y`.

For the chart `d.f` of `gateData`: cutting commutes with `d.f` (`through_map`), and the gates do not
contain the launch point or the goal. To write `L` as a kernel of the cut `u = d.f ∘ y` one needs
`y` back from `u`, measurably. `d.f` is continuous on the closed half-plane and injective on the
open half-plane, and its boundary values miss `d.region` (the pole value is not in `d.region`).
So for simple curves from `0` whose interior points are dense in them, equal images give equal
traces (up to one point, removed by density), hence equal curves. Such curves carry the law, and a
measurable map between standard Borel spaces which is injective on a set carrying a measure has a
measurable left inverse almost everywhere (Lusin–Souslin on a Borel subset of full measure).

For `JointRest`: apply `PrefixMarkov` for each `u` and use that the conditional kernel of a finite
kernel is jointly measurable and unique almost everywhere.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_4Gate

open IGBlueprint IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N14_4 (mapOnTrace)
open IGBlueprint.Lib.N15_4Fin (setStop)

/-- The law of the half-plane path cut at the first hit of the gate, read in the chart. -/
def gateCut (k : ℝ) (d : ChordData) (Z : Set Sph) : Measure Curve :=
  ((chordal k d.w).restrict (setStop (closure half ∩ d.f ⁻¹' Z)).live).map
    (setStop (closure half ∩ d.f ⁻¹' Z)).cut

/-- A measurable way from the cut chord back to the half-plane path. -/
def gateBack (k : ℝ) (d : ChordData) (Z : Set Sph) : Curve → Curve :=
  Classical.epsilon fun B : Curve → Curve => Measurable B ∧
    ∀ᵐ y ∂gateCut k d Z, B (mapOnTrace (closure half) d.f y) = y

/-- **The slit data after the cut chord `u`.** -/
def gateData (k : ℝ) (d : ChordData) (Z : Set Sph) (u : Curve) : ChordData :=
  ⟨segWord d.w (gateBack k d Z u), d.f ∘ segChart (gateBack k d Z u)⟩

/-- **The domain Markov property at the first hit of a gate.** -/
def GateMarkov : Prop :=
  ∀ (k : ℝ), ordinary k → ∀ (d : ChordData), d.good → d.w.ready →
    ∀ (Z : Set Sph), IsClosed Z → Z ⊆ half → d.launch ∉ Z → d.goal ∉ Z →
    ∃ L : Kernel Curve Curve, IsFiniteKernel L ∧
      (∀ A : Set Curve, MeasurableSet A → (∀ u ∈ A, u.finish ∈ Z) →
        ((d.law k).restrict ((fun c => c.through Z) ⁻¹' A)).map
            (fun c => (c.through Z, c.after (c.through Z))) =
          (((d.law k).restrict ((fun c => c.through Z) ⁻¹' A)).map fun c => c.through Z) ⊗ₘ L) ∧
      ∀ᵐ u ∂(((d.law k).restrict {c | (c.through Z).finish ∈ Z}).map fun c => c.through Z),
        L u = (gateData k d Z u).law k ∧ (gateData k d Z u).good ∧ (d.w.legal → (gateData k d Z u).w.legal) ∧
        (gateData k d Z u).w.ready ∧ (gateData k d Z u).launch = u.finish ∧
        (gateData k d Z u).goal = d.goal ∧
        ∀ (N : ℕ) (B : ℝ), d.bounded N B → (gateData k d Z u).bounded N B

/-- **The strong Markov property of a chordal law at a prefix stop.** -/
def PrefixMarkov : Prop :=
  ∀ (k : ℝ), ordinary k → ∀ (w : Word), w.ready → ∀ (S : PrefixStop), S.Valid → c0 ∉ S.hits →
    ∃ L : Kernel Curve Curve, IsFiniteKernel L ∧
      ((chordal k w).restrict S.live).map (fun c => (S.cut c, S.tail c)) =
        (((chordal k w).restrict S.live).map S.cut) ⊗ₘ L ∧
      ∀ᵐ y ∂(((chordal k w).restrict S.live).map S.cut),
        L y = chordIn (segChart y) k (segWord w y)

/-- **One kernel for a family of restarts**, jointly measurable in the parameter and the cut. -/
def JointRest : Prop :=
  ∀ (U : Type) [MeasurableSpace U] (k : ℝ), ordinary k → ∀ (w : U → Word)
    (S : U → PrefixStop) (κ : Kernel U (Curve × Curve)) [IsFiniteKernel κ] (μ : Measure U),
    (∀ᵐ u ∂μ, (w u).ready ∧ (S u).Valid ∧ c0 ∉ (S u).hits ∧
      κ u = ((chordal k (w u)).restrict (S u).live).map fun c => ((S u).cut c, (S u).tail c)) →
    ∀ᵐ u ∂μ,
      κ u = (((chordal k (w u)).restrict (S u).live).map (S u).cut) ⊗ₘ
        κ.condKernel.comap (Prod.mk u) measurable_prodMk_left ∧
      ∀ᵐ y ∂(((chordal k (w u)).restrict (S u).live).map (S u).cut),
        κ.condKernel (u, y) = chordIn (segChart y) k (segWord (w u) y)

end IGBlueprint.Lib.N11_4Gate
