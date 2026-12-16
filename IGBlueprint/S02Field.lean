import IGBlueprint.Couplings
import IGBlueprint.Lib.N2_2Clause

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! §2. Optional field and measurable dependence. -/

/-- 2.2. No lifetime limit, announcing sequence, projection property or
conditional character on swept interiors is an input. -/
theorem n2_2 {Ω : Type} [mΩ : MeasurableSpace Ω] (q : ℝ) (w : Word) (hq : 0 < q)
    (hw : w.ordered) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (X : Ω → Stage) (B : ℝ≥0 → Ω → ℝ) (h : Ω → HField)
    (hC : SignedCoupling q w P F X B h) :
    (∀ᵐ ω ∂P, (X ω).toDrive.finiteLimits w) ∧
    ∃ r : RecordedDrive w X,
      (w.ready → Announced P (driveInfo P w X r) (fun ω => (X ω).life)) ∧
      ∀ (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime (driveInfo P w X r) τ),
        (∀ᵐ ω ∂P, τ ω < (X ω).life) →
          AtChordStop P hτ.measurableSpace q w X h B τ := by
  exact ⟨Lib.N2_2.finiteLimits_of_coupling hq hC, Lib.N2_2.recordedDrive_of_coupling hC,
    fun hr => Lib.N2_2.announced_of_coupling hq hr hC _,
    fun τ hτ hτζ => Lib.N2_2Integrand.atChordStop_of hC hq hw _ hτ hτζ⟩

/-- A straightening chart with *real* forward derivative argument. The stage
in this chart always records the curve in the prime-end compactification.
Boundary extensions are also reported in physical coordinates when available. -/
structure Frame where
  dom : Window
  coord : InteractingSLE.Chart

namespace Frame
instance : MeasurableSpace Frame := observed fun f : Frame => (f.dom,f.coord)
def valid (f : Frame) := Forward f.coord (points f.dom)
def write (f : Frame) (σ : ℝ) (h : HField) :=
  coordField f.dom f.coord.1 f.coord.2.2 σ h

def ext (f : Frame) (g : SphereMap) : Prop :=
  Extended g half (onSphere f.dom) ∧ ∀ z ∈ H, g (pt z) = pt (f.coord.2.1 z)

def physical (f : Frame) (c : Curve) : Option Curve :=
  if ∃ g, f.ext g then some (c.map (Classical.epsilon f.ext)) else none

def restrict (f : Frame) (U : Window) (h : Fld f.dom) : Patch :=
  ⟨f.dom ⊓ U, restrictField (f.dom ⊓ U) h⟩
end Frame

structure ChartExperiment where
  q : ℝ
  w : Word
  frame : Frame

namespace ChartExperiment
instance : MeasurableSpace ChartExperiment := observed fun p : ChartExperiment => (p.q,p.w,p.frame)
def valid (p : ChartExperiment) : Prop := 0 < p.q ∧ p.w.ordered ∧ p.frame.valid

abbrev Raw := Stage × HField
abbrev Full := Raw × Curve × Option Curve × Patch
abbrev Cut := Option Curve × Option Curve × Patch

def fullObs (p : ChartExperiment) (x : Raw) : Full :=
  (x, x.1.path, p.frame.physical x.1.path, ⟨p.frame.dom, p.frame.write (chi p.q) x.2⟩)

def stopObs (p : ChartExperiment) (S : PrefixStop) (U : Window) (x : Raw) : Cut :=
  let c := x.1.path
  let v := p.frame.restrict U (p.frame.write (chi p.q) x.2)
  if c ∈ S.hits then (some (S.cut c),p.frame.physical (S.cut c),v) else (none,none,v)

def law (p : ChartExperiment) := coupled p.q p.w

/-- The target can include marks. This states the uniform version even when
determination holds on only a subset of the inputs. No measure on inputs. -/
def UniformGraph {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    (F : ChartExperiment → Raw → Y) (G : ChartExperiment → Raw → Z) : Prop :=
  ∃ g : ChartExperiment × Y → Z, Measurable g ∧ ∀ p, p.valid →
    Recovers p.law (F p) (G p) →
      ∀ᵐ x ∂p.law, g (p, F p x) = G p x
end ChartExperiment

open ChartExperiment in
/-- 2.3. Joint Borel kernels in variance, list, domain, chart and branch,
including immediate killing. The last clause also allows other Borel observations
encoded in standard Borel spaces. -/
theorem n2_3 :
    (∀ q : ℝ, 0 < q → ∀ w : Word, w.ordered →
      (∃! μ, IsCoupledLaw q w μ) ∧ (∃! ν, IsStageLaw q w ν)) ∧
    ProbKernelOn {p : ChartExperiment | p.valid} (fun p => p.law.map p.fullObs) ∧
    (∀ S : PrefixStop, S.Valid →
      ProbKernelOn {p : ChartExperiment × Window | p.1.valid}
        (fun p => p.1.law.map (p.1.stopObs S p.2)) ∧
      ∀ U : Window, UniformGraph (fun p x => (p.stopObs S U x).2.2)
        (fun p x => (p.stopObs S U x).1)) ∧
    UniformGraph (fun _ x => x.2) (fun _ x => x.1) ∧
    (∀ {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
      [StandardBorelSpace Y] [StandardBorelSpace Z] [Nonempty Z]
      (F : ChartExperiment → Raw → Y) (G : ChartExperiment → Raw → Z),
      Measurable (Function.uncurry F) → Measurable (Function.uncurry G) →
      UniformGraph F G) := by
  sorry

end IGBlueprint
