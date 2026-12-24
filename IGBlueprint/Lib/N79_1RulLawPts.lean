import IGBlueprint.Lib.N79_1RulPts
import IGBlueprint.S25FieldsData

/-!
# `LawStep` (step 1b of node 79.1): the parts

The held line is a local set of the field of the cut, and the harmonic mean off the line is a function of the line.

* `RefineStep`: a graph follows its rays and edge lines in windows as small as we like.
* `LocStep`: the window off the held line is local (25.3). It follows from `RefineStep` and uniqueness of the graphs.
* `SureStep`: the harmonic mean off the held line depends on the line only.
* `NeatStep`: the disks of the held line are components of the window off the line.
* `ReadStep`: from the law off the line to the laws in the disks.

`seenOff I second E A` is the window off the line `A` if `A` is in `E` and lands, and the empty window otherwise. The set `E` serves to
keep the whole line in the record, not only the window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Law

open IGBlueprint IGBlueprint.Lib.N79_1Rul

/-- The part of the physical window off the image of the curve. -/
def off (I : AnnularCut) (A : Curve) : Window := win (pt ⁻¹' (I.region \ (I.logPoint ∘ value) '' A.trace))

/-- The held line as a function of the field. -/
def line (p : PairParameters) (I : AnnularCut) (second : Bool) (h : Fld I.window) : Curve := held second (I.experiment p h)

/-- The held line lands in its own receiver. -/
def lands (I : AnnularCut) (second : Bool) : Set Curve := {A | A.finish ∈ I.receive (!second)}

/-- The window off the line, on the event `E` and if the line lands. -/
def seenOff (I : AnnularCut) (second : Bool) (E : Set Curve) (A : Curve) : Window := if A ∈ E ∧ A ∈ lands I second then off I A else ⊥

/-- The field of the cut as a background of 25.3. -/
def bg (p : PairParameters) (I : AnnularCut) : Background := .proper I.window (I.physicalMean p)

/-- The clause `follows`, with windows smaller than `r`. -/
def finely (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) (r : ℝ) : Prop :=
    (∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.strip →
      ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2*(ε : ℝ) < π ∧ (ε : ℝ) < r ∧
        let V := win (Metric.ball c δ)
        let O := win (Metric.ball c η)
        let U := win (Metric.ball c ε)
        z ∈ points V ∧ onSphere U ⊆ I.strip ∧ 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
          (A.part a b).subarc (I.localRay p s V O U z h)) ∧
    ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base →
      ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ (ε : ℝ) < r ∧ |y-c| < ε ∧
        ((t = 0 ∧ a = 0 ∧ y = if s then I.force else I.driver) ∨
          (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
        ((I.edgeSteps p c ε).word p.q (-y) (AnnularCut.pathAngle p s)).ready ∧ t < b ∧ b < 1 ∧
          (A.part a b).subarc (I.edgeLine p s c ε y h)

theorem follows_of_finely {p : PairParameters} {I : AnnularCut} {h : Fld I.window} {s : Bool} {A : Curve} {r : ℝ}
    (H : finely p I h s A r) : I.follows p h s A := by
  refine ⟨fun t ht hA => ?_, fun t ht hA => ?_⟩
  · obtain ⟨c, z, δ, η, ε, a, b, h1, h2, h3, h4, h5, -, h6⟩ := H.1 t ht hA
    exact ⟨c, z, δ, η, ε, a, b, h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨c, ε, y, a, b, h1, h2, -, h3⟩ := H.2 t ht hA
    exact ⟨c, ε, y, a, b, h1, h2, h3⟩

/-- **Small windows.** Almost surely each graph of either path follows its rays and edge lines in windows as small as we like. -/
def RefineStep : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated →
  ∀ᵐ h ∂I.gaussian p, ∀ (s : Bool) (A : Curve), I.graphAt p h s A → ∀ r > 0, finely p I h s A r

/-- **The held line is a local set of the field**, also when it is recorded on an event `E` of the line only. The mean `M` may depend on
more than the line. -/
def LocStep : Prop := InAll fun p I second => ∀ E : Set Curve, MeasurableSet E →
  ∃ M : Fld I.window → Fld I.window,
    LocalMean (bg p I) (I.gaussian p) (fun h => h) (fun h => seenOff I second E (line p I second h)) M

/-- **The mean is a function of the line.** `m A` is one harmonic function for each line `A`: its boundary values are the levels of the
line on its two sides and the levels of the cut on the rest of the edges. -/
def SureStep : Prop := InAll fun p I second => ∃ m : Curve → ℂ → ℝ, ∀ E : Set Curve, MeasurableSet E →
  ∀ M : Fld I.window → Fld I.window,
    LocalMean (bg p I) (I.gaussian p) (fun h => h) (fun h => seenOff I second E (line p I second h)) M →
      ∀ᵐ h ∂I.gaussian p, line p I second h ∈ E → line p I second h ∈ lands I second →
        EqOn (hvalue (M h)) (m (line p I second h)) (points (off I (line p I second h)))

/-- The conditional law of the field off the held line. -/
def OffStep : Prop := InAll fun p I second => ∀ K, Version p I second K →
  ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)),
    IsProbabilityMeasure (K A) ∧ ∃ m : ℂ → ℝ, Harmonic (points (off I A)) m ∧
      HasLawOn (K A) (restrictField (off I A)) (gffLaw (off I A) m)

/-- The disk, read in the physical window. -/
def seat (I : AnnularCut) (D : Chamber) : Set ℂ := (fun z => value (I.logPoint z)) '' (pt ⁻¹' D.U)

/-- The disks of the line are components of the window off the line, each is read once, and no two of the disks in question are the same
component. -/
def Neat (I : AnnularCut) (A : Curve) (second : Bool) : Prop :=
  (∀ D ∈ I.disks A second, InjOn (fun z => value (I.logPoint z)) (pt ⁻¹' D.U) ∧ IsComp (points (off I A)) (seat I D)) ∧
    ∀ D₀, IsLast I A second D₀ → ∀ D C, (D ∈ complete I A second ∨ D = D₀) → (C ∈ complete I A second ∨ C = D₀) → D ≠ C →
      Disjoint (seat I D) (seat I C)

def NeatStep : Prop := InAll fun p I second => ∀ᵐ h ∂onHeld p I second, Neat I (line p I second h) second

/-- From the law off the line to the laws in the disks (one line, no conditioning). -/
def ReadStep : Prop := ∀ (p : PairParameters) (I : AnnularCut) (second : Bool) (A : Curve) (J : Measure (Fld I.window)) (M : ℂ → ℝ),
  p.good → I.marked → IsProbabilityMeasure J → Harmonic (points (off I A)) M →
    HasLawOn J (restrictField (off I A)) (gffLaw (off I A) M) → Neat I A second →
    ∀ a : Chamber → ℂ → ℝ, (∀ D ∈ I.disks A second, Lift H (localCoord D.chart) (a D)) →
      ∃ m : Chamber → ℂ → ℝ,
        (∀ D ∈ I.disks A second, Harmonic H (m D) ∧ HasLawOn J (readDisk p I second D (a D)) (gffLaw hWin (m D))) ∧
        ∀ D₀, IsLast I A second D₀ →
          iIndepFun (fun D : {D // D ∈ complete I A second ∨ D = D₀} => readDisk p I second D.1 (a D.1)) J

end IGBlueprint.Lib.N79_1Rul.Law
