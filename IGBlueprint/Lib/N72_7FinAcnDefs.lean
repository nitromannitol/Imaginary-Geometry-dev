import IGBlueprint.Lib.N72_7FinAbsDefs
import IGBlueprint.Lib.N72_7FinAcnMea
import IGBlueprint.Lib.N72_7FinAbfId

/-!
# Node 72.7, `AbsCut`: the open step

`Wd`: what is known of the word at the time `v`. `CutFam`: for the words with `Wd` there are countably many measurable maps to the chords from the tip to `y`. For each word the
image of the field is dominated by the field of the chord, and for each random word each allowed time is served by one of the maps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_7Fin.Abf (ph ad)

/-- The parameter of the chord from the tip `w` to `y`. -/
def tp (y w : ℝ) : ℝ := Real.cos ((w - y) / 2) / Real.sin ((w - y) / 2)

/-- The word of the domain at the time `v`: all marks lie between the tip and the closed arc, which ends before the tip. -/
structure Wd (p : ConeProfile) (y ρ : ℝ) (b : CircleWord) : Prop where
  legal : b.legal
  tot : b.total = p.c
  trn : ∀ i, b.turns i = 0
  lo : ∀ i, b.w < b.v i
  hi : ∀ i, b.v i < y - ρ
  gap : b.w < y - ρ
  tip : y + ρ < b.w + 2 * π

/-- `Alive`, for the path of the domain itself. -/
def Live (r : Radial) (w y ρ : ℝ) (s : ℝ≥0) : Prop := (∀ s' < s, cis y ∈ closure (r.dom s')) ∧
  ∃ z ∈ Ioo (y + ρ) (w + 2 * π), cis z ∈ closure (connectedComponentIn (r.dom s \ nbh y ρ) 0) \ r.trace s

/-- One map serves the time `s`: the path is an initial part of the chord, and up to a constant the field is the outward field of the chord in the coordinate of `kh`. -/
def Serves (p : ConeProfile) (y ρ : ℝ) (b : CircleWord) (r : DiskPair) (s : ℝ≥0) (w : Word) (g : HField) : Prop :=
  (∃ σ ∈ Icc (0 : ℝ) 1, r.1.arc s = ((crd p.K w g).part 0 σ).map (circ y (tp y b.w) ∘ exchange)) ∧
    ∃ c : ℝ, rd (dual p.K) ρ (tp y b.w) (centeredOut (dual p.K) g) = shift (pullAdd cap (ph y ρ) (ad p y ρ 0 0) (-r.2)) c

/-- **The maps to the chords.** `V n`: the words for which the map `n` is used. -/
structure Maps (p : ConeProfile) (y ρ : ℝ) (W : ℕ → CircleWord → Word) (Φ : ℕ → CircleWord × DiskField → HField) (V : ℕ → Set CircleWord) : Prop where
  mW : ∀ n, Measurable (W n)
  mΦ : ∀ n, Measurable (Φ n)
  mV : ∀ n, MeasurableSet (V n)
  legal : ∀ n, ∀ b ∈ V n, (W n b).legal
  clean : ∀ n, ∀ b ∈ V n, Clean p (W n b) ρ (tp y b.w)
  dom : ∀ n, ∀ b ∈ V n, (diskK p.K (-p.b) p.C b).map (fun r => Φ n (b, r.2)) ≪ (W n b).field p.K

/-- For each random word: `β` is the word, a function of the past `F`; `G` is the pair in the domain of this word. -/
def Serve (p : ConeProfile) (y ρ : ℝ) (W : ℕ → CircleWord → Word) (Φ : ℕ → CircleWord × DiskField → HField) (V : ℕ → Set CircleWord) : Prop :=
  ∀ (Ω X : Type) [MeasurableSpace Ω] [MeasurableSpace X] (ν : Measure Ω) (F : Ω → X) (G : Ω → DiskPair) (β : X → CircleWord), IsProbabilityMeasure ν → Measurable β →
    Given ν F G (fun z => diskK p.K (-p.b) p.C (β z)) → ∀ᵐ x ∂ν, Wd p y ρ (β (F x)) → ∀ s, Live (G x).1 (β (F x)).w y ρ s →
      ∃ n, β (F x) ∈ V n ∧ Serves p y ρ (β (F x)) (G x) s (W n (β (F x))) (Φ n (β (F x), (G x).2))

/-- **The open step.** -/
def CutFam : Prop := ∀ p, Fit p → crit p.K < p.c → ∀ y ρ : ℚ, 0 < ρ → ρ < 1 → ∃ W Φ V, Maps p y ρ W Φ V ∧ Serve p y ρ W Φ V

end IGBlueprint.Lib.N72_7Fin.Acn
