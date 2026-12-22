import IGBlueprint.RoundKernels
import IGBlueprint.S42FirstData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! A boundary comparison keeps every choice made before taking
the field sample. The slit result still includes the stages and
the current field. A bank pair remembers both directions. -/

structure Candidate where
  e : Sph
  x : ℝ
  plan : BoundaryPlan

def foreverTurn (θ : ℝ) (s : Side) : BoundaryTurn :=
  ⟨θ,s,fun _ _ => ⊤,fun _ _ => ⊤⟩

def Outward.extendsBy (c : Outward) (k : ℝ) (s : Side) :=
  Outward.result k (c.stepMean k) [foreverTurn s.θ s] c.state.h

namespace Candidate

def frame (d : Candidate) :=
  (if d.e = pole then id else targetMap (value d.e).re) ∘ exchange ∘ translate d.x

def profile (d : Candidate) (K : ℝ) (w : Word) :=
  (if d.e = pole then w else w.retarget K (value d.e).re).outerSteps K

def valid (d : Candidate) (K : ℝ) (w : Word) :=
  d.e ∈ frontier half ∧ d.e ≠ pt 0 ∧ d.plan.strict ∧
    (d.profile K w).connectorTo (dual K) d.x

def place (d : Candidate) (u : ℂ) := roundIn u ∘ d.frame

def slit (d : Candidate) (K : ℝ) (w : Word) (g : HField) :=
  let k := dual K
  let h := centeredOut k (if d.e = pole then g else targetField K (value d.e).re g)
  Outward.result k ((d.profile K w).moved d.x) d.plan (moveField hWin d.x 0 h)

def available (d : Candidate) (K : ℝ) (w : Word) (g : HField) :=
  (d.slit K w g).insideTip

def tip (d : Candidate) (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  d.place u (d.slit K w g).state.past.finish

def boundary (d : Candidate) (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  (targetBranch K w d.e g).map (roundIn u)

def cut (d : Candidate) (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  (d.boundary K w u g).through {d.tip K w u g}

def represents (d : Candidate) (K : ℝ) (w : Word) (u : ℂ) (g : HField) (t : ℝ≥0) :=
  d.available K w g ∧ (radialTarget K w u g).arc t = d.cut K w u g

def chart (d : Candidate) (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  d.place u ∘ (d.slit K w g).state.chart

def walks (d : Candidate) (K : ℝ) (w : Word) (g : HField) : BankPair :=
  fun s => ((d.slit K w g).extendsBy (dual K) s).state.past

def banks (d : Candidate) (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  (d.walks K w g).projected (d.chart K w u g)

def comparison (d : Candidate) (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  let c := d.slit K w g
  let Z := d.walks K w g
  let A := d.banks K w u g
  let X := d.cut K w u g
  c.firstAt K (d.place u) (d.boundary K w u g) ∧
    frontierOrder (Z .left) (Z .right) ((c.tipChord K).map exchange) ∧
    A.bandLaw K X ∧
    (∀ s, ((c.state.past.map (d.place u)).join (A s)).Simple) ∧
    (∀ C ∈ Z.disks, InjOn (d.chart K w u g) (closure C.U)) ∧
    A.disks = (fun C => C.image (d.chart K w u g)) '' Z.disks

/-- The slit is disclosed before the two walks. Selection using
the radial path takes place only after this law has been used. -/
def disintegrates (d : Candidate) (K : ℝ) (w : Word) (u : ℂ) :=
  let P := (w.field K).restrict {g | d.available K w g}
  Conditional P (fun g => ((d.slit K w g).info,d.banks K w u g)) id
    (fun z => componentGraphs K w u z.2 (d.cut K w u))

end Candidate

def comparisons (K : ℝ) (w : Word) (u : ℂ) (B : Set Candidate) :=
  B.Countable ∧ (∀ d ∈ B, d.valid K w) ∧
  ∀ᵐ g ∂w.field K, let r := radialTarget K w u g
    ∀ s t, s < t → r.beforeFusion (w.circular K u) t →
      ∃ v ∈ Ioo s t, ∃ d ∈ B, d.represents K w u g v

end IGBlueprint
