import IGBlueprint.S47TipsData
import IGBlueprint.S47HighData
import IGBlueprint.Lib.N47_3FinDefs

/-!
# Node 47.4: the statement, and the steps

`retains` is here their text, with `Z.Simple`. Node 47.3 is false with this text (finding F-47.3), so its corrected form `N47_3Fin.Statement` is the
input. Node 47.4 speaks only about programs with a last angle; their path runs from the tip to the opening, so it is not one point and both
texts agree.

The steps (each a `def … : Prop` which stands alone).
* Deterministic: `LimitStep` (the band of the limit), `LiftStep` (its lift to the logarithmic plane), `ChartStep` (other domains).
* One candidate: `MeetStep` (the two walks do not meet inside), `InStep` (a strict program stays on the chord), `DenseStep` (the strict programs
  with a given beginning are dense in the chord up to the end of this beginning), `HeadStep`, `StopStep` (beginnings of programs), and
  `N47_3Fin.ContStep` of node 47.3.
* `LawStep`: the law of the field in the cells, given the two limiting walks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_4Fin

export IGBlueprint.HitProgram (retains)
export IGBlueprint (tippedWords radialPath highBanks upperProper)
export IGBlueprint.HitBook (reached ranges)

open IGBlueprint
export IGBlueprint (radialTarget interiorTarget interiorGraph)
export IGBlueprint (jointGraph targetBranch comparisons componentGraphs)
export IGBlueprint.Outward (tipChord firstAt)
export IGBlueprint.Candidate (boundary cut represents comparison disintegrates)
export IGBlueprint.RoundCell (drawn)
export IGBlueprint.Lib.N47_2Fin (Open35_3 Open42_2 Whole)
export IGBlueprint.HitProgram (origin agrees limitAlong earlierTips)
export IGBlueprint (radialComparisons fromCenter)
export IGBlueprint.Lib.N47_3Fin (Case)

/-! ### The definitions -/

/-- **47.4**. -/
def Statement : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ),
    8 ≤ K → w.branching K → u ∈ H → D.forProfile w u → upperProper D K w u

/-! ### Deterministic steps -/

section Bands

/-- `X` is `Y` from some time on, and both beginnings lie in `V`. -/
def Joined (V : Region) (X Y : Curve) : Prop :=
  ∃ a ∈ Ioo (0 : ℝ) 1, ∃ b ∈ Ioo (0 : ℝ) 1, (X.part 0 a).trace ∪ (Y.part 0 b).trace ⊆ V ∧ X.part a 1 = Y.part b 1

/-- The band `Y` of the radial path up to the time `v`, with its tip in `V`, whose walks are those of `Z` outside of `V`. -/
structure Late (K : ℝ) (r : Radial) (Z Y : BankPair) (v : ℝ≥0) (V : Region) : Prop where
  band : Y.bandLaw K (r.arc v)
  off : pt 0 ∉ Y.closed
  meet : Y.contacts ∩ disc = {pt (r.tip v)}
  tail : ∀ s, Joined V (Z s) (Y s)

/-- **The band of the limit** (deterministic): two simple curves from the target to the opening which are limits of the walks of late bands of the
radial path form the band of the whole path. -/
def LimitStep : Prop := ∀ (K : ℝ) (r : Radial) (Z : BankPair), 8 ≤ K → Whole r → r.path.start ∈ unitCircle →
  (∀ s, (Z s).Simple ∧ (Z s).start = pt 0 ∧ (Z s).finish = r.path.start ∧ (Z s).trace ⊆ closure disc) →
  (∀ V ∈ 𝓝 (pt 0), ∀ t : ℝ≥0, ∃ v > t, ∃ Y : BankPair, Late K r Z Y v V) →
    Z.bandLaw K r.path ∧ Z.contacts ∩ disc = {pt 0}

/-- **The lift of a band which ends at the target** (deterministic). -/
def LiftStep : Prop := ∀ (K : ℝ) (Z : BankPair) (X : Curve) (u : ℂ), 8 ≤ K → u ∈ H → Z.bandLaw K X →
  X.start = pt (cis (2*u.arg)) → X.finish = pt 0 → Z.inCover u X

/-- **A band in another domain** (deterministic). -/
def ChartStep : Prop := ∀ (K : ℝ) (Z : BankPair) (X : Curve) (u : ℂ) (U : Region) (a b : Sph) (f : SphereMap), 8 ≤ K → u ∈ H →
  Z.bandLaw K X → StripChart f U a b →
    let F := f ∘ diskToHalf u
    (Z.projected F).ordered (X.map F) ∧ (Z.projected F).closed = (X.map F).trace ∧
      (Z.projected F).disks = (fun C => C.image F) '' Z.disks

end Bands

/-! ### One candidate -/

section Words

/-- **The two walks of a candidate meet inside the disc only at the tip** (`8 ≤ K`). -/
def MeetStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (d : Candidate), 8 ≤ K → w.branching K → u ∈ H → d.valid K w →
  ∀ᵐ g ∂w.field K, d.available K w g → (d.banks K w u g).contacts ∩ disc = {d.tip K w u g}

/-- **A strict program from the tip stays on the chord to the tip** (from 42.2 and 42.3). -/
def InStep : Prop := Open42_2 → ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (p : HitProgram) (d : Candidate), Case D K w u p →
  p.strict → p.last.isSome → d.valid K w →
    ∀ᵐ g ∂w.field K, d.available K w g → (p.path D K w u g d).trace ⊆ (cut d K w u g).trace

/-- **The strict programs with a given beginning are dense in the chord to the end of the beginning** (from 42.2, 42.3 and 47.1). The beginning is one
rational angle `θ`, held up to the first hit of the test `i` at a point inside. -/
def DenseStep : Prop := Open42_2 → ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (θ : ℝ) (i : HitName) (d : Candidate),
  Case D K w u ⟨[(θ,i)],none⟩ → θ ∈ rationalAngles → d.valid K w → ∀ᵐ g ∂w.field K, d.available K w g →
    let b := (⟨[(θ,i)],none⟩ : HitProgram).outcome D K w u g d
    let F := d.chart K w u g
    b.insideTip → (∃ e, b.log.getLast? = some e ∧ e.used = true) → d.tip K w u g ∉ pt '' D.tests i →
      ((tipChord b K).map (F ∘ b.state.chart ∘ exchange)).trace ⊆
        closure (⋃ p ∈ {p ∈ HitProgram.dictionary D | p.tests.head? = some (θ,i)},
          ⋃ (_ : reached D (p.path D K w u g d) p.tests), (p.path D K w u g d).trace)

/-- **Programs with the same first letter and test start in the same way.** -/
def HeadStep : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (p : HitProgram) (θ : ℝ) (i : HitName) (d : Candidate), Case D K w u p →
  p.tests.head? = some (θ,i) → d.valid K w → ∀ᵐ g ∂w.field K, d.available K w g →
    ((⟨[(θ,i)],none⟩ : HitProgram).path D K w u g d).Prefix (p.path D K w u g d)

/-- **The first hit of a test ball by one angle is seen by the program with this test.** -/
def StopStep : Prop := ∀ (D : HitBook) (K : ℝ) (w : Word) (u : ℂ) (θ : ℝ) (q : ℚ × ℚ × ℚ) (d : Candidate), Case D K w u ⟨[(θ,.inl q)],none⟩ →
  θ ∈ strictAngles → d.valid K w → ∀ᵐ g ∂w.field K, d.available K w g → d.tip K w u g ∉ pt '' D.tests (.inl q) →
    (((⟨[],some θ⟩ : HitProgram).path D K w u g d).trace ∩ pt '' D.tests (.inl q)).Nonempty →
      let b := (⟨[(θ,.inl q)],none⟩ : HitProgram).outcome D K w u g d
      b.insideTip ∧ (∃ e, b.log.getLast? = some e ∧ e.used = true) ∧ d.chart K w u g b.state.past.finish ∈ pt '' D.tests (.inl q)

end Words

/-! ### The law of the field in the cells -/

/-- **The mark of a cut is still joined with the target**: the boundary chord of the candidate has not left the path to the target. -/
def Ahead (d : Candidate) (K : ℝ) (w : Word) (u : ℂ) (g : HField) : Prop := availableTogether disc (roundIn u d.e) (pt 0) (cut d K w u g) 1

/-- **The law of the pieces in the cells, given the two limiting walks.** The walks `Z` are the limits of the walks of the candidates of a
comparison family which has cuts before the split with tips as near to the target as we like. -/
def LawStep : Prop := Open35_3 → Open42_2 → ∀ (K : ℝ) (w : Word) (u : ℂ) (Z : HField → BankPair) (B : Set Candidate),
  8 ≤ K → w.branching K → u ∈ H → comparisons K w u B → (∀ d ∈ B, disintegrates d K w u) → AEMeasurable Z (w.field K) →
  (∀ᵐ g ∂w.field K, (Z g).bandLaw K (radialPath K w u g) ∧ (Z g).contacts ∩ disc = {pt 0} ∧
    ∀ V ∈ 𝓝 (pt 0), ∃ N ∈ 𝓝 (pt 0), ∀ d ∈ B, d.available K w g → d.tip K w u g ∈ N →
      ∀ s, Joined V (Z g s) (d.banks K w u g s)) →
  (∀ᵐ g ∂w.field K, ∀ V ∈ 𝓝 (pt 0), ∃ d ∈ B, d.available K w g ∧ Ahead d K w u g ∧ d.tip K w u g ∈ V) →
    Conditional (w.field K) Z id (fun z => componentGraphs K w u z (radialPath K w u))

end IGBlueprint.Lib.N47_4Fin
