import IGBlueprint.Lib.N11_4ScwWrd
import IGBlueprint.Lib.N11_4RgdCor

/-! # Node 11.4, the middle of a walk: to shut one gate (the words, no labels)

`Cuts`: a conformal rectangle `g` in the domain of a chord, longer than the gate, with its rails on the boundary, which cuts a cap off the launch point.
`Shut`: the gate is shut: the cap is replaced by the half of the rectangle beyond the middle line. So the new domain is a PART of the old one, and it is a
function of the part before the gate and of the gate. The jump of the readings which lies in the cap (or the goal) goes to the middle of the end of the rectangle. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Scw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Rgd (ChordFam)

/-- The closed rectangle. -/
def long : Set ℂ := {p | |p.re| ≤ 4 ∧ p.im ∈ Icc 0 1}

/-- The part of the domain before the gate. -/
def frontOf (U : Region) (g : ℂ → Sph) : Region := connectedComponentIn (U \ g '' transverse) (g ⟨-1, 1/2⟩)

/-- **The rectangle `g` cuts a cap off the launch point.** With `far` the goal is in the cap, else it is before the gate. -/
structure Cuts (far : Bool) (δ : ℝ) (d : ChordData) (g : ℂ → Sph) : Prop where
  cont : ContinuousOn g long
  inj : InjOn g long
  inside : ∀ p ∈ long, p.im ∈ Ioo 0 1 → g p ∈ d.region
  rails : ∀ p ∈ long, p.im = 0 ∨ p.im = 1 → g p ∉ d.region
  marks : ∀ v ∈ d.w.marks, d.f (realPt v) ∉ g '' long
  launch : d.launch ∉ g '' long
  goal : d.goal ∉ g '' long
  conf : ∃ a ∈ Icc (min δ 1) 1, DifferentiableOn ℂ (value ∘ g ∘ N11_4.stretch a) {z : ℂ | |z.re| < 4 * a ∧ z.im ∈ Ioo 0 1} ∧
    δ ≤ ‖deriv (value ∘ g ∘ N11_4.stretch a) rCenter‖ / ‖(value ∘ g ∘ N11_4.stretch a) rCenter‖
  front : pt 0 ∈ closure (half ∩ d.f ⁻¹' frontOf d.region g)
  side : pole ∈ closure (half ∩ d.f ⁻¹' frontOf d.region g) ↔ far = false

/-- Two gates in one domain: each lies before the other. -/
structure Apart (d : ChordData) (g g' : ℂ → Sph) : Prop where
  disj : Disjoint (g '' long) (g' '' long)
  snd : g' rCenter ∈ frontOf d.region g
  fst : g rCenter ∈ frontOf d.region g'

theorem Apart.symm {d : ChordData} {g g' : ℂ → Sph} (h : Apart d g g') : Apart d g' g := ⟨h.disj.symm, h.fst, h.snd⟩

/-- `G` is the gate in the chart of the chord. -/
structure LiftOf (d : ChordData) (g : ℂ → Sph) (G : Gate) : Prop where
  cont : ContinuousOn G withRails
  maps : MapsTo G rect half
  pic : EqOn (d.f ∘ G) g withRails

/-- **The gate `g` is shut**: `E.before.d` is the chord before, `E.alt.d` the chord after it. -/
structure Shut (far : Bool) (δ : ℝ) (g : ℂ → Sph) (E : Comparison 1) : Prop where
  cuts : Cuts far δ E.before.d g
  place : ∀ t, EqOn ((E.A t).place 0) g withRails
  front : ∀ t, (E.A t).d.f '' (E.A t).common = frontOf E.before.d.region g
  region : E.alt.d.region = frontOf E.before.d.region g ∪ g '' rect
  launch : E.alt.d.launch = E.before.d.launch
  marks : ∀ v ∈ E.alt.d.w.marks, v ≠ 0 → E.alt.d.f (realPt v) = g ⟨4, 1/2⟩ ∨
    ∃ u ∈ E.before.d.w.marks, u ≠ 0 ∧ E.alt.d.f (realPt v) = E.before.d.f (realPt u)
  goal : far = false → E.before.core pole = pole ∧ E.alt.core pole = pole
  cap : far = true → E.alt.d.goal = g ⟨4, 1/2⟩
  /-- on either half of the end one reads what the rail next to it reads -/
  ends : ∀ s : Side, ∀ v ∈ s.ray, v ∉ E.alt.d.w.marks → ∀ y ∈ Ioo (0 : ℝ) 1, y ≠ 1/2 → E.alt.d.f (realPt v) = g ⟨4, y⟩ →
    ∀ x : ℝ, E.alt.gate 0 ⟨0, if y < 1/2 then 0 else 1⟩ = realPt x → E.alt.d.w.cum s |v| = E.alt.d.w.cum s |x|

/-- A word without idle marks. -/
def Tight (w : Word) : Prop := ∀ s, (w.atSide s).Pairwise (fun a b => |a.1| < |b.1|) ∧ ∀ a ∈ w.atSide s, a.2 ≠ 0

/-- The scales which are left free by `Shut`; with them the comparison is a function of the chord and the gate. -/
structure Canon (far : Bool) (g : ℂ → Sph) (E : Comparison 1) : Prop where
  word : Tight E.alt.d.w
  chart : ∃ p : ℂ, ‖p‖ = 1 ∧ 0 < p.im ∧ E.alt.d.f (pt p) = g rCenter
  core : ∃ p : ℂ, ‖p‖ = 1 ∧ 0 < p.im ∧ E.before.d.f (E.before.core (pt p)) = g ⟨-1, 1/2⟩
  tip : far = true → ∀ t, (E.A t).core pole = (E.A t).gate 0 rCenter

/-- `σ` is an initial part of a simple path of the chord, or the launch point only. -/
def Run (d : ChordData) (σ : Curve) : Prop := σ = Curve.const d.launch ∨
  (σ.Simple ∧ σ.start = d.launch ∧ ∃ (a : Stage) (t : ℝ≥0), N11_1FinDefs.Fine d.w a ∧ 0 < t ∧ (t : ℝ≥0∞) ≤ a.life ∧ (a.segment t).map d.f = σ)

/-- The readings on the rails are the same. -/
def SameRails (E E' : Comparison 1) : Prop := ∀ q ∈ withRails \ rect, E.before.d.sameReading E'.before.d (E.before.gate 0 q) (E'.before.gate 0 q)

/-! ### The steps on one gate -/

/-- **S1. A gate can be shut.** -/
def ShutStep : Prop := ∀ (N : ℕ) (B δ : ℝ), 0 < B → 0 < δ → ∃ (N' : ℕ) (B' : ℝ), N ≤ N' ∧ B ≤ B' ∧ ∀ (far : Bool) (d : ChordData) (g : ℂ → Sph),
  d.good → d.bounded N B → Cuts far δ d g → ∃ E : Comparison 1, E.before.d = d ∧ Comparison.validW E N' B' δ ∧ Shut far δ g E ∧ Canon far g E

/-- **S2. The next gate**, after the gate `g` has been shut: it still cuts, with the same readings on the rails, and lies as before to the others. -/
def NextStep : Prop := ∀ (N : ℕ) (B δ : ℝ) (g : ℂ → Sph) (E : Comparison 1), 0 < δ → Comparison.validW E N B δ → Shut false δ g E →
  ∀ (far : Bool) (g' : ℂ → Sph), Cuts far δ E.before.d g' → Apart E.before.d g g' → Cuts far δ E.alt.d g' ∧
    (∀ G G', LiftOf E.before.d g' G → LiftOf E.alt.d g' G' → ∀ q ∈ withRails \ rect, E.before.d.sameReading E.alt.d (G q) (G' q)) ∧
    ∀ (far' : Bool) (g'' : ℂ → Sph), Cuts far' δ E.before.d g'' → Apart E.before.d g g'' → Apart E.before.d g' g'' → Apart E.alt.d g' g''

/-- **S3. A path off the gate is a path of the new chord.** -/
def RunStep : Prop := ∀ (k : ℝ) (N : ℕ) (B δ : ℝ) (far : Bool) (g : ℂ → Sph) (E : Comparison 1), ordinary k → 0 < δ → Comparison.validW E N B δ → Shut far δ g E →
  ∀ σ, Run E.before.d σ → Disjoint σ.trace (g '' long) → Run E.alt.d σ

/-- **S4. FALSE, not used any more**: the end of the gate can be seen without its rails, and then its place in the order is not known (F114T3.md). In its place:
`N11_4Sqc.LocStepR` (Lib/N11_4SqcTxt), for the bands which contain the whole gate or miss it. -/
def LocStep : Prop := ∀ (k : ℝ) (N : ℕ) (B δ : ℝ) (far : Bool) (g : ℂ → Sph) (E E' : Comparison 1), ordinary k → 0 < δ →
  Comparison.validW E N B δ → Comparison.validW E' N B δ → Shut far δ g E → Shut far δ g E' → SameRails E E' →
  ∀ σ σ', Run E.before.d σ → Run E'.before.d σ' → Disjoint σ.trace (g '' long) → Disjoint σ'.trace (g '' long) →
    ∀ c, c ∈ E.alt.d.region → c ∈ E'.alt.d.region → ∀ r : ℝ, 0 < r → Twn k c r E.before.d σ E'.before.d σ' → Twn k c r E.alt.d σ E'.alt.d σ'

/-- **S5. The same if the gate is shut in one of them** and lies off the domain of the other. -/
def SealStep : Prop := ∀ (k : ℝ) (N : ℕ) (B δ : ℝ) (far : Bool) (g : ℂ → Sph) (E : Comparison 1) (d' : ChordData), ordinary k → 0 < δ →
  Comparison.validW E N B δ → d'.good → Shut far δ g E → Disjoint d'.region (g '' long) →
  ∀ σ σ', Run E.before.d σ → Run d' σ' → Disjoint σ.trace (g '' long) → ∀ c, c ∈ E.alt.d.region → ∀ r : ℝ, 0 < r →
    (Twn k c r E.before.d σ d' σ' → Twn k c r E.alt.d σ d' σ') ∧ (Twn k c r d' σ' E.before.d σ → Twn k c r d' σ' E.alt.d σ)

/-- **S6. Shut gates of a Borel family are a Borel family.** -/
def FamStep : Prop := ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z] (V : Set Z) (E : Z → Comparison 1) (g : Z × ℂ → Sph) (far : Bool) (N : ℕ) (B δ : ℝ),
  0 < δ → ChordFam V (fun q => (E q).before.d) → Measurable g →
    (∀ q ∈ V, Comparison.validW (E q) N B δ ∧ Shut far δ (fun p => g (q, p)) (E q) ∧ Canon far (fun p => g (q, p)) (E q)) → Fam V E

end IGBlueprint.Lib.N11_4Scw
