/-
Root file, not part of the library: it derives `markedCode` from the pieces below; the open ones carry `sorry`.

Open: `markedLines` (not refereed).
`markedWalls`, `markedUnique`, `markedSelect` are proved: `N34_4_MarkedWalls`, `N34_4_MarkedLens`, `N34_4_MarkedSelect`.
A piece named here as proved may still carry `sorry` below; use the theorem of the module.
Compiled on 22 December with modules that are now on the branch `team/lead-stage` (commit 6153c0c2); not in `main` yet: `N34_4_SampleWalls`.
-/
import IGBlueprint.S34Cells
import IGBlueprint.S34CellsData
import IGBlueprint.S32Walls
import IGBlueprint.S29LiftsData
import IGBlueprint.Lib.N29_1W
import IGBlueprint.Lib.N29_5Defs
import IGBlueprint.Lib.N34_4_SampleWalls

/-! Sub-root of card 34.4/06 (markedCode): the statement follows from three pieces. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

variable {Ω : Type} [MeasurableSpace Ω]

/-- The two walls of one side are whole proper logarithmic lines (defined at all times) whose packed curves are simple and visit
their common points in one order. -/
def WallLines (k : ℝ) (d : Walls) (e : Side) : Prop :=
  let b := incidentPair k d e
  b.1.line ∧ b.2.line ∧
    b.1.packedLine.Simple ∧ b.2.packedLine.Simple ∧
    ∀ x ∈ N29_5.Pins b.1 b.2, ∀ y ∈ N29_5.Pins b.1 b.2,
      b.1.packedLine.precedes x y → b.2.packedLine.precedes x y

/-- Piece 1. The two walls are a measurable function of the sample. -/
theorem markedWalls (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    AEMeasurable (wallData L R) P := by
  sorry

/-- Piece 2. The geometry of the walls. -/
theorem markedLines (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ∀ᵐ x ∂P, ∀ e, WallLines k (wallData L R x) e := by
  sorry

/-- Piece 3. Two marked lenses of one point between good walls have the same chart code. -/
theorem markedUnique (k : ℝ) (hk : 0 < k) (hu : k < 4) (d : Walls) (e : Side) (v : ℂ)
    (hw : WallLines k d e)
    (hi : InjOn Complex.exp ((incidentPair k d e).1.gapRegion (incidentPair k d e).2))
    (l j : Lens) (hl : l.atWalls k d e) (hls : l.scaled) (hlv : v ∈ l.physical)
    (hj : j.atWalls k d e) (hjs : j.scaled) (hjv : v ∈ j.physical) :
    l.chartCode = j.chartCode := by
  sorry

/-- Piece 4. On good walls the chart code of the marked lens is, almost everywhere, a measurable
function of the walls, the case of no lens included. -/
theorem markedSelect {X : Type} [MeasurableSpace X] (k : ℝ) (hk : 0 < k) (hu : k < 4) (e : Side)
    (v : ℂ) (μ : Measure X) [IsFiniteMeasure μ] (d : X → Walls) (hd : AEMeasurable d μ)
    (hs : ∀ᵐ x ∂μ, SampleRay (d x).1 ∧ SampleRay (d x).2)
    (hn : ∀ᵐ x ∂μ, WallLines k (d x) e ∧
      InjOn Complex.exp ((incidentPair k (d x) e).1.gapRegion (incidentPair k (d x) e).2)) :
    ∃ β : Walls → Window × SphereMap × ℝ, Measurable β ∧
      ∀ᵐ x ∂μ, (diskAt k (d x) e v).chartCode = β (d x) := by
  sorry

theorem markedCode (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (w : ℂ) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    let B := fun x => (l x).chartCode
    Recovers J d B := by
  intro c d J l B
  have hdP : AEMeasurable d P := markedWalls k P z h L R hk hu hp hl hr
  have hJP : J ≤ P := Measure.restrict_le_self
  have hdJ : AEMeasurable d J := hdP.mono_measure hJP
  have hgood : ∀ᵐ x ∂J, WallLines k (d x) .right ∧
      InjOn Complex.exp ((incidentPair k (d x) .right).1.gapRegion
        (incidentPair k (d x) .right).2) := by
    refine ae_mono hJP ?_
    filter_upwards [markedLines k P z h L R hk hu hp hl hr, hg] with x h1 h2
    refine ⟨h1 .right, fun a ha b hb hab => (h2 .right).1.injOn ha hb ?_⟩
    change Complex.exp a + z = Complex.exp b + z
    rw [hab]
  have hsample : ∀ᵐ x ∂J, SampleRay (d x).1 ∧ SampleRay (d x).2 :=
    ae_mono hJP (walls_sample k P z h L R (lt_trans two_pos hk) hu hp hl hr)
  obtain ⟨β, hβ, hβa⟩ :=
    markedSelect k (lt_trans two_pos hk) hu .right (w - z) J d hdJ hsample hgood
  exact ⟨hdJ, β, hβ, hβa.mono fun x hx => hx.symm⟩

end IGBlueprint.Lib.N34_4

open Lean Elab Command in
/-- `#leftovers T`: every declaration under `T` that contains `sorry` itself, and every non-standard axiom. -/
elab "#leftovers " n:ident : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let mut seen : NameSet := ({} : NameSet).insert c
  let mut st : Array Name := #[c]
  let mut out : Array Name := #[]
  let mut blind : Array Name := #[]
  while !st.isEmpty do
    let m := st.back!
    st := st.pop
    let some ci := env.find? m | continue
    if let .axiomInfo _ := ci then
      unless [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx].contains m do out := out.push m
    if let .thmInfo t := ci then
      if t.value.hasSyntheticSorry then blind := blind.push m
    let used := ci.getUsedConstantsAsSet
    if used.contains ``sorryAx then out := out.push m
    for u in used do
      unless seen.contains u do
        seen := seen.insert u
        st := st.push u
  logInfo m!"LEFTOVERS {c}: {out.size} open, {seen.size} constants seen\n{"\n".intercalate (out.toList.map toString)}\nERRORS {blind.toList}"

#leftovers IGBlueprint.Lib.N34_4.markedCode
