import IGBlueprint.Lib.PrintedP16Statements
import IGBlueprint.S22Data
import IGBlueprint.RayFamilies
import IGBlueprint.Lib.PrintedP16ExhaustDefs

/-!
# Theorem 1.6 of arXiv 1302.4738 in a proper domain: the statements

Print: `K > 4`, `α < chi K`, any `β`, a domain `D ≠ ℂ` with harmonically non-trivial boundary, a
point `z` of `D`, a free field `h` on `D` with given boundary data, and the path from `z` stopped
when it first hits the boundary of `D`. Statements only.

Before the boundary is hit the curve determines the harmonic function of the print only up to a
harmonic function which is `0` on the boundary of `D` and one integer multiple of `2π(chi + α)` on
the path (the footnote of Theorem 1.4 and the paragraph after that theorem, lines 529 and 532). So
"given the curve the field is a free field with a known mean" is **not** stated: for `κ′ = 6`,
`α = -2χ`, `β = 0` in the disk a pairing of the field is not normal given the path (`n26_5`). Instead:

* given the stored ray, which carries the driver with its lift and hence the integer, the field is
  a free field off the curve plus the grounded mean (`ProperMarkov`);
* given the ray without the lift, the conditional law is the mixture over the integer
  (`posterior`, in `ProperExistsUnique`).

Frames. A coupling `J` lives on pairs `(e, k)` in the frame of the seed: `e` is the ray from `0`
(the curve is `e.η + z`) and `k` is `-h` seen from `z`, a field on `around D z` with mean
`w ↦ -m (w + z)`. `backField` returns to `h`.

What is not said here, although the print says it or one might read it in:

* every clause stops at the exit of a window compactly inside `D`, or before the time at which the
  boundary is hit. Nothing is said at the hit time itself and no end point
  of the path there is given;
* `posterior` is a bare disintegration. It does not say that its kernels are Gaussian; that follows
  from `ProperMarkov`;
* `SidesAt` describes the values at the path through the mean of the plane, which `CurveValues`
  links to the mean in `D`. In a component with a hole of `D` in it the values are described at the
  path only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

/-- The data of the print: the domain, the start point and the boundary data of `h`. -/
def CounterData (D : Window) (z : ℂ) (m : ℂ → ℝ) : Prop :=
  Greenian D ∧ IsConnected (points D) ∧ z ∈ points D ∧ D ≠ ⊤ ∧ Harmonic (points D) m

/-- The boundary data in the frame of the seed. -/
def seedMean (z : ℂ) (m : ℂ → ℝ) : ℂ → ℝ := fun w => -m (w + z)

/-- From the field of the seed back to `h` on `D`. -/
def backField (D : Window) (z : ℂ) (k : Fld (around D z)) : Fld D :=
  -(moveField D (-z) 0 k)

/-- The field of the coupling has the law of `h`: a free field on `D` with boundary data `m`.
This is the check that the two changes of frame are the right ones. -/
def ProperFieldLaw (D : Window) (z : ℂ) (m : ℂ → ℝ)
    (J : Measure (ExitPair (around D z))) : Prop :=
  GFF J (fun x => backField D z x.2) m

/-- The Markov property in the frame of `h`: given the stored ray up to `τ`, the field `h` is the
grounded mean plus a zero-boundary free field on `D` off the curve. At the curve this mean has the
values of the mean of the plane (`CurveValues`), so `SidesAt` describes it there. -/
def ProperMarkov (p : Seed) (D : Window) (z : ℂ) (m : ℂ → ℝ)
    (J : Measure (ExitPair (around D z))) (τ : PlaneRay → ℝ) : Prop :=
  let H := fun x : ExitPair (around D z) => (τ x.1, x.1.absolute (τ x.1))
  ∃ M : ExitPair (around D z) → Fld (around D z),
    (∀ᵐ x ∂J, x.1.grounded p (seedMean z m) (τ x.1) (M x) ∧ CurveValues x.1 p (τ x.1) (M x)) ∧
    GreenGiven J (readSigma J H) (fun x => backField D z x.2) (fun x => backField D z (M x))
      (fun x => points D \ (fun w => w + z) '' x.1.trace (τ x.1))

/-- The values on the two sides at one time `s`: the body of `CounterSides`, for one ray. -/
def SidesAt (K α β : ℝ) (e : PlaneRay) (s : ℝ) : Prop :=
  let p := Seed.counter K α β
  e.X s ∈ Icc 0 fullTurn ∧
  e.lifted p.ρ s = CircleWord.reciprocal (-e.U s) (-(e.U s + e.X s)) p.ρ ∧
  (∀ t ∈ Ioo (-e.U s - e.X s) (-e.U s),
    chartData K α β (e.U s) (e.X s) t = flowSide' K (π / 2) (t + 3 * π / 2) 1) ∧
  (∀ t ∈ Ioo (-e.U s) (-e.U s + fullTurn - e.X s),
    chartData K α β (e.U s) (e.X s) t = flowSide' K (-(π / 2)) (t + π / 2) (-1)) ∧
  (∃ Q L : ℂ → ℂ,
    (DifferentiableOn ℂ Q (e.exterior s) ∧ Tendsto Q (cocompact ℂ) (𝓝 0) ∧
      ∀ w ∈ e.exterior s, Complex.exp (Q w) = w * e.jCoord s w / Real.exp s) ∧
    (DifferentiableOn ℂ L (e.exterior s) ∧ Tendsto L (cocompact ℂ) (𝓝 0) ∧
      ∀ w ∈ e.exterior s, Complex.exp (L w) = -w ^ 2 * deriv (e.jCoord s) w / Real.exp s) ∧
    ∀ w ∈ e.exterior s, e.mean p s w =
      (e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s w) + p.a * (Q w).im - p.σ * (L w).im
        + p.b * ((Q w).re + s) - π * p.σ) ∧
  ∀ (V : Set ℂ) (F LF LD : ℂ → ℂ), Cutoff.CutOff e s V → Cutoff.DiskMap F V →
    Cutoff.Branches F LF LD → ∃ uP ∈ Ico 0 fullTurn, ∃ m c,
      Cutoff.Sides e F (e.loss (F 0)) uP m ∧ Cutoff.period p c ∧
        Cutoff.MeanData p e s F LF LD uP m c

/-- Existence, uniqueness, the Markov property and the values on the two sides, up to the exit of
every compact window of the domain; and a maximal family of stopped paths for each exhaustion of
the domain, with no limit at the boundary. Uniqueness is in the class
`ExitPrescription` (a capacity trace with continuous driver and coherent marks; if the weight `ρ`
of the mark is `0`, the mark also has to move with the flow, `passiveTo`). For
`α ≤ -3 chi / 2` the stopped path is determined by the field. -/
def ProperExistsUnique (K α β : ℝ) (D : Window) (z : ℂ) (m : ℂ → ℝ) : Prop :=
  let p := Seed.counter K α β
  let U := around D z
  let m₀ := seedMean z m
  properData U m₀ ∧
  (∀ V, exitWindow V U →
    ∃ J : Measure (ExitPair U), ExitPrescription p m₀ V J ∧
      (∀ J', ExitPrescription p m₀ V J' → J' = J) ∧
      ProperFieldLaw D z m J ∧
      (∀ τ, exitStop V J τ → ProperMarkov p D z m J τ ∧ posterior J τ) ∧
      (∀ᵐ x ∂J, ∀ s ≤ x.1.exitTime V, SidesAt K α β x.1 s) ∧
      (α ≤ -3 * chi (dual K) / 2 → Recovers J Prod.snd (fun x => x.1.exitPath V))) ∧
  (∃ V, Exhausts U V) ∧
  (∀ V, Exhausts U V → ∃! J, Maximal p U m₀ V J)

/-- Theorem 1.6 in a proper domain. The last three parts are statements of the library.
`CounterWholeStmt` is existence and uniqueness in the class of the print, where the lift of the path
is not observed; `CounterMemberStmt` says that the coupling of the first part belongs to that class;
`CounterStopStmt` is the conditional law at every stopping time before the boundary. -/
def CounterProperStmt : Prop :=
  (∀ (K α β : ℝ), 4 < K → α < chi K → ∀ (D : Window) (z : ℂ) (m : ℂ → ℝ),
    CounterData D z m → ProperExistsUnique K α β D z m) ∧
  CounterWholeStmt ∧ CounterMemberStmt ∧ CounterStopStmt

end IGBlueprint.PrintedIV
