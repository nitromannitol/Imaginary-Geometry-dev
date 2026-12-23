import IGBlueprint.Lib.N53_1FinDefs
import IGBlueprint.Lib.N62_8Fin
import IGBlueprint.Lib.N36_2FinReaHlf
import IGBlueprint.Lib.N47_2FinPieCel

/-!
# Node 53.1: flow paths in the half-plane

`Flo K S q w h x e β T`: the path `β` on `[0, T]` is the ray of the angle `ang e` of the unsigned field `h`, started at `x`, followed
through its contacts with the
real line up to the time `T`; `Flow`: up to the time `T` when it runs into the line of the side `e`. It is described by the field only: it
starts as the curve read in a small window at `x`,
inside it is covered by the curves `cds` of a dense list, and at a contact it is the path of a good stage in a cap (`Cap`, `Rid`). The cap begins at
the contact or shortly before it (`con`). `goE`: a good stage which comes to a contact with `β` goes on with
`β`. `stopL`, `stopE`: nothing goes on at the end. A flow path need not be injective: for `K < 6` it meets itself near its start.

`HostGood`: the two flow paths from a label bound the past of the reversed filling at the label.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (ang)
open IGBlueprint.Lib.N43_1Fin (Basis)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N62_8Fin (Sample StageGoodD)
open IGBlueprint.Lib.N28_2Fin (arc)
open IGBlueprint.Lib.N48_1Fin (pairG)

/-- The law of the unsigned field, moved by half a turn. -/
abbrev UU (K : ℝ) : Measure HField := (plainHeights (dual (dual K))).law

/-- A conformal half disk at the time `r₀` of the path `β`, with a good stage `X` of the field in it. The flat side of `s` lies on the line, away from the
origin, the other flat side on a last part of `β` before `r₀`. Nothing is said on the older part of `β`. -/
structure Cap (K : ℝ) (S : Set Sample) (h : HField) (e : Side) (β : ℝ → ℂ) (r₀ : ℝ) (O : Set ℂ) (s : Side) (ρ : ℝ) (X : Stage) (g : HField) (f : ℂ → ℂ)
    (α : ℂ → ℝ) : Prop where
  good : StageGoodD (dual K) S (Word.one s 0 ρ) X g
  mem : (Word.one s 0 ρ, (X.path, g)) ∈ S
  cont : ContinuousOn f (closure (halfDisk 2))
  inj : InjOn f (closure (halfDisk 2))
  diff : DifferentiableOn ℂ f (halfDisk 2)
  lift : Lift (halfDisk 2) f α
  up : MapsTo f (halfDisk 2) H
  near : MapsTo f (closure (halfDisk 2)) O
  root : f 0 = β r₀
  free : ∀ x ∈ s.ray, |x| ≤ 2 → (f x).im = 0 ∧ 0 < s.sign * (f x).re
  old : ∃ v ∈ Ico 0 r₀, InjOn β (Icc v r₀) ∧ (∀ x ∈ s.opp.ray, |x| ≤ 2 → f x ∈ β '' Ico v r₀) ∧ Disjoint (f '' halfDisk 2) (β '' Icc v r₀)
  field : restrictField (hCap 2) g = coordField (hCap 2) f α (chi (dual K)) (shift h (ang e * chi (dual K)))

/-- From the time `t₀` to the time `t₁` the stage `X`, seen through `f`, runs along `β`, with the clock `σ`, before it leaves the half disk of radius `2`. -/
structure Rid (X : Stage) (f : ℂ → ℂ) (β : ℝ → ℂ) (t₀ t₁ : ℝ) (σ : ℝ → ℝ) : Prop where
  cont : ContinuousOn σ (Icc t₀ t₁)
  mono : StrictMonoOn σ (Icc t₀ t₁)
  along : ∀ u ∈ Icc t₀ t₁, ∃ z ∈ N62_8Fin.base 2, X.path.run u = pt z ∧ f z = β (σ u)

/-- On `[u, v]` the path `β` runs along the curve `c`, before its end. -/
structure Along (c : Curve) (β : ℝ → ℂ) (u v : ℝ) (σ : ℝ → ℝ) : Prop where
  cont : ContinuousOn σ (Icc u v)
  mono : StrictMonoOn σ (Icc u v)
  mem : ∀ r ∈ Icc u v, σ r ∈ Ico (0 : ℝ) 1 ∧ pt (β r) = c.run (σ r)

/-- A path of the angle `ang e` from `x` up to some time `T`, followed through its contacts. -/
structure Flo {ι : Type} (K : ℝ) (S : Set Sample) (q : ℕ → ℂ) (w : ι → Window × Window) (h : HField) (x : ℂ) (e : Side) (β : ℝ → ℂ) (T : ℝ) : Prop where
  pos : 0 < T
  cont : ContinuousOn β (Icc 0 T)
  loc : ∀ t ∈ Ioo 0 T, ∃ d > t, InjOn β (Icc t d)
  start : β 0 = x
  mem : ∀ t ∈ Ico 0 T, β t ∈ H ∨ (β t).im = 0 ∧ (β t).re ≠ 0
  ini : ∀ p : Ix q w, q p.1.1 = x → ∃ t ∈ Ioo 0 T, ∃ σ, σ 0 = 0 ∧ Along (cds (dual K) (ang e) q w h p) β 0 t σ
  cover : ∀ t ∈ Ioo 0 T, β t ∈ H → ∃ u ∈ Ioo 0 t, ∃ v ∈ Ioo t T, ∃ p : Ix q w, ∃ σ, 0 < σ u ∧ Along (cds (dual K) (ang e) q w h p) β u v σ
  con : ∀ t ∈ Ioo 0 T, (β t).im = 0 → ∀ O ∈ 𝓝 (β t), ∃ r₀ ∈ Ioc 0 t, ∃ s ρ X g f α, Cap K S h e β r₀ O s ρ X g f α ∧
    ((r₀ < t ∧ ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ σ, σ 0 = r₀ ∧ σ t₁ = t ∧ Rid X f β 0 t₁ σ) ∨
      (r₀ = t ∧ ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∃ σ, σ 0 = t ∧ σ t₁ ≤ T ∧ Rid X f β 0 t₁ σ))
  goE : ∀ t ∈ Ioo 0 T, (β t).im = 0 → ∃ O ∈ 𝓝 (β t), ∀ r₀ ∈ Ioo 0 t, ∀ s ρ X g f α, Cap K S h e β r₀ O s ρ X g f α →
    ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ σ, σ 0 = r₀ → σ t₁ = t → Rid X f β 0 t₁ σ → ∃ t₂ ∈ Ioo t₁ 1, ∃ τ, τ t₁ = t ∧ τ t₂ ≤ T ∧ Rid X f β t₁ t₂ τ

/-- The path up to the time when it runs into the line of the side `e`: there is no cap at the end, and no good stage comes to the end along the path. -/
structure Flow {ι : Type} (K : ℝ) (S : Set Sample) (q : ℕ → ℂ) (w : ι → Window × Window) (h : HField) (x : ℂ) (e : Side) (β : ℝ → ℂ) (T : ℝ) : Prop
    extends Flo K S q w h x e β T where
  last : (β T).im = 0 ∧ 0 < e.sign * (β T).re
  stopL : ∃ O ∈ 𝓝 (β T), ∀ s ρ X g f α, ¬ Cap K S h e β T O s ρ X g f α
  stopE : ∃ O ∈ 𝓝 (β T), ∀ r₀ ∈ Ioo 0 T, ∀ s ρ X g f α, Cap K S h e β r₀ O s ρ X g f α →
    ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ σ, σ 0 = r₀ → σ t₁ = T → ¬ Rid X f β 0 t₁ σ

/-- The past `A` of the label, read in the unsigned coordinate, is bounded by the two flow paths. -/
structure Past (A : Curve) (β : Side → ℝ → ℂ) (T : Side → ℝ) : Prop where
  sub : ∀ e, ∀ t ∈ Icc 0 (T e), exchange (pt (β e t)) ∈ A.trace
  rim : ∀ z ∈ H, exchange (pt z) ∈ frontier A.trace → ∃ e, ∃ t ∈ Icc 0 (T e), z = β e t
  side : ∀ e, ∀ x ∈ e.ray, exchange (realPt x) ∈ A.trace ↔ e.sign * x ≤ e.sign * (β e (T e)).re

/-- What is known at one label for almost every field. -/
def HostGood {ι : Type} (K : ℝ) (G : HGraph) (S : Set Sample) (q : ℕ → ℂ) (w : ι → Window × Window) (x : ℂ) (h : HField) : Prop :=
  ∃ (β : Side → ℝ → ℂ) (T : Side → ℝ), (∀ e, Flow K S q w h x e (β e) (T e)) ∧
    Past ((pairG K G (signedIn (dual K) h)).byLabel (value (exchange (pt x)))) β T

/-- **The flow paths of a label bound its past**, for each prescribed label. -/
def HostStep : Prop := ∀ (K : ℝ) (G : HGraph), Inp K G → ∀ S : Set Sample, N62_8Fin.Carrier (dual K) S → ∀ {ι : Type} [Countable ι]
  (q : ℕ → ℂ) (w : ι → Window × Window), denseList hWin q → Basis (points hWin) w → ∀ n, ∀ᵐ h ∂UU K, HostGood K G S q w (q n) h

end IGBlueprint.Lib.N53_1Fin
