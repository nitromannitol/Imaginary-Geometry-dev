import IGBlueprint.Lib.N28_2FinPerDef
import IGBlueprint.Lib.N27_3FinPar
import IGBlueprint.Lib.N28_2P1
import IGBlueprint.Lib.N27_4FinRead

/-!
# Node 28.2, piece P2: the vocabulary of the halves

`Behind W p τ f c`: the map `f` of the half-plane onto the domain behind the landing of the path `p` at the time `τ`
on the wall `W`, and the chord `c` whose image is the path after the landing. `Inlay N V c B β`: the normalized
conformal map of the half-plane onto the component of `c` in `V`, regular on the base of the nest `N`. `launchOf`: the
launch of such a map. `Fresh`: a strand with its field which is independent of the past.
This file is not changed any more.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer

namespace IGBlueprint.Lib.N28_2P2

/-- **The chart behind a landing** of the path `p` at the time `τ` on the wall `W`: the image of the closed half-plane
is bounded by the wall and the real line, and the path after `τ` is the image of the chord `c`. -/
structure Behind (W : Set ℂ) (p : ℝ → ℂ) (τ : ℝ) (f : ℂ → ℂ) (c : Curve) : Prop where
  closed : IsClosed W
  holo : DifferentiableOn ℂ f H
  cont : ContinuousOn f (closure H)
  inj : InjOn f (closure H)
  far : Tendsto (fun z => ‖f z‖) (Bornology.cobounded ℂ ⊓ 𝓟 (closure H)) atTop
  maps : MapsTo f H H
  off : ∀ z ∈ H, f z ∉ W
  rim : ∀ x : ℝ, f x ∈ W ∨ (f x).im = 0
  chord : c.Simple ∧ halfChord c
  clock : ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Ico τ 1) ∧ StrictMonoOn ρ (Ico τ 1) ∧ ρ τ = 0 ∧ (∀ t ∈ Ico τ 1, ρ t < 1) ∧
    Tendsto ρ (𝓝[<] 1) (𝓝 1) ∧ ∀ t ∈ Ico τ 1, p t = f (value (c.run (ρ t)))

/-- **The normalized map onto a cell** `connectedComponentIn V c`, with a lift `β` of the argument of its derivative:
it extends to the closed outer cap, is real on its base, fixes the origin, and `β` vanishes at the base. -/
structure Inlay (N : Nest) (V : Set ℂ) (c : ℂ) (B : ℂ → ℂ) (β : ℂ → ℝ) : Prop where
  holo : DifferentiableOn ℂ B H
  bij : BijOn B H (connectedComponentIn V c)
  base : B Complex.I = c
  cont : ContinuousOn B (closure (points N.outer.inside))
  inj : InjOn B (closure (points N.outer.inside))
  real : ∀ x ∈ N.outer.flat, (B x).im = 0
  zero : B 0 = 0
  lift : Lift H B β
  flat : ∀ x ∈ Ioo N.outer.l N.outer.r, Tendsto β (𝓝[points N.outer.inside] (x : ℂ)) (𝓝 0)

/-- The launch of a map of the plane. -/
def launchOf (w : Word) (B : ℂ → ℂ) (β : ℂ → ℝ) : Launch := ⟨w, atInfinity B, β⟩

theorem launchOf_field (w : Word) (B : ℂ → ℂ) (β : ℂ → ℝ) (N : Nest) (k : ℝ) (g : HField) :
    (launchOf w B β).localField N k g = coordField N.middle.inside B β (chi k) g := rfl

/-- What the reading function says for one map, one chord and its field. -/
def Reads (k m : ℝ) (s : Side) (N : Nest) (B : ℂ → ℂ) (β : ℂ → ℝ) (x : Curve × HField) : Prop :=
  landG k m s N (coordField N.middle.inside B β (chi k) x.2) = (launchOf (.one s 0 m) B β).segment N x.1 ∧
    ∀ i : Side, BankVal N i (coordField N.middle.inside B β (chi k) x.2) ((Word.one s 0 m).heights k i.sign)

/-- **A strand which is independent of the past.** On the event `E` the past `z` gives a map `f z` of the half-plane;
the chord with its field `x` has the law of one force `m` at the root on the side `s`, and is independent of the
past; its field is the given field in the coordinate `f z`, after a shift by `c₀`. -/
structure Fresh {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] (P : Measure Ω) (k m : ℝ) (s : Side) (c₀ : ℝ)
    (h : Ω → HField) (E : Set Ω) (z : Ω → Z) (f : Z → ℂ → ℂ) (α : Z → ℂ → ℝ) (x : Ω → Curve × HField) : Prop where
  me : NullMeasurableSet E P
  mz : AEMeasurable z (P.restrict E)
  mf : ∀ w ∈ H, Measurable fun a => f a w
  mx : AEMeasurable x (P.restrict E)
  law : (P.restrict E).map (fun ω => (z ω, x ω)) ≪ ((P.restrict E).map z).prod (paired k (.one s 0 m))
  cont : ∀ᵐ ω ∂P.restrict E, ContinuousOn (f (z ω)) H
  lift : ∀ᵐ ω ∂P.restrict E, Lift H (f (z ω)) (α (z ω))
  field : ∀ᵐ ω ∂P.restrict E, (x ω).2 = coordField hWin (f (z ω)) (α (z ω)) (chi k) (shift (h ω) c₀)

end IGBlueprint.Lib.N28_2P2
