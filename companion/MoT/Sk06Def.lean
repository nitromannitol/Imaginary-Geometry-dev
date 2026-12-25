import MoT.Anc6EDef
import MoT.Anc4Def

/-!
# Words for the of Sections 5 and 6

1. The filtration of the legal observations, stopping times with values in `[0,∞]`, legal cuts, observation, hitting and waiting times.
2. The entrance times of a level and the marks in the first-hit charts; the same lists for a labelled chain.
3. The mixed field beyond a cut: its coefficients, its reflected area (its law, mode by mode: `S03F5`); the error `eq:outerr`.

Stopping times have values in `WithTop ℝ≥0`; the value `⊤` means "does not occur". The time as a number is `tm σ ω`, which is `0` at `⊤`;
all statements about it are on events on which `σ ω ≠ ⊤`. Further words: `S06P2Def` (`StopAE`, `trial`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk06

open Anc6

/-! ## 1. Legal observations -/

section Times

variable {Ω : Type}

/-- The filtration with all measurable null sets of `P` added at every time. -/
def withNull [mΩ : MeasurableSpace Ω] (P : Measure Ω) (𝒢 : Filtration ℝ≥0 mΩ) : Filtration ℝ≥0 mΩ where
  seq t := 𝒢 t ⊔ MeasurableSpace.generateFrom {N | MeasurableSet N ∧ P N = 0}
  mono' _ _ h := sup_le_sup_right (𝒢.mono h) _
  le' t := sup_le (𝒢.le t) (MeasurableSpace.generateFrom_le fun _ h => h.1)

/-- `𝒢⁺`, the filtration of the **legal observations** (text: "Complete the filtration and take its right-continuous augmentation"). -/
def plus [mΩ : MeasurableSpace Ω] (P : Measure Ω) (𝒢 : Filtration ℝ≥0 mΩ) : Filtration ℝ≥0 mΩ := (withNull P 𝒢).rightCont

/-- The time `σ` as a number (`0` if `σ = ⊤`). -/
def tm (σ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0 := (σ ω).untopD 0

variable (D : ℝ≥0 → Ω → ℝ) (S : ℕ → Ω → ℝ≥0) (H : ℝ≥0 → Ω → Fld quantumStrip) (pos : ℝ≥0 → Ω → ℝ)

/-- The event that `σ` is a **legal cut**: `σ` occurs, after the initial zero, at positive separation. -/
def Legal (σ : Ω → WithTop ℝ≥0) : Set Ω := {ω | σ ω ≠ ⊤ ∧ S 0 ω ≤ tm σ ω ∧ 0 < D (tm σ ω) ω}

/-- The field of the current component in the chart with the cut `σ` at `x = 0`. -/
def cutField (σ : Ω → WithTop ℝ≥0) (ω : Ω) : Fld quantumStrip := H (tm σ ω) ω

/-- The radial coordinate at the cut, `a_0(0)`. -/
def a0 (t : ℝ≥0) (ω : Ω) : ℝ := mode 0 (H t ω) 0

/-- The area of the current component to the left of the moving cut. -/
def leftArea (γ : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ := qArea γ (H t ω) {z | z.re < 0}

/-- The total area of the components completed by the block end `S j`. -/
def blockArea (γ : ℝ) (j : ℕ) (ω : Ω) : ℝ≥0∞ := ∑' g : Gap D S ω, if g.1.2 ≤ S j ω then g.area γ H else 0

/-- The points of a set of times in their order, from the number `0` on; `⊤` when they are used up. (For sets which are finite in each `[0,T]`.) -/
def nthTime (A : Set ℝ≥0) : ℕ → WithTop ℝ≥0
  | 0 => sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' A)
  | k + 1 => sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t ∈ A | nthTime A k < t})

/-- The times of the **area observations**: "the crossing of `ε` in each component with area `> ε`". -/
def obsSet (γ ε : ℝ) (ω : Ω) : Set ℝ≥0 := {t | S 0 ω ≤ t ∧ 0 < D t ω ∧ leftArea H γ t ω = ENNReal.ofReal ε}

/-- The `i`-th area observation. -/
def obs (γ ε : ℝ) (i : ℕ) (ω : Ω) : WithTop ℝ≥0 := nthTime (obsSet D S H γ ε ω) i

/-- From the legal cut `σ` on, the first time in the same gap at which the radial coordinate is at least `r` (`σ` itself, if it is so there);
`⊤` if there is none before the gap ends. -/
def hit (r : ℝ) (σ : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
    {t | ω ∈ Legal D S σ ∧ tm σ ω ≤ t ∧ Together D S ω (tm σ ω) t ∧ r ≤ a0 H t ω})

/-- From the legal cut `σ` on, the time in the same gap at which the cut has moved by `l` units of the strip. -/
def wait (l : ℝ) (σ : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
    {t | ω ∈ Legal D S σ ∧ tm σ ω ≤ t ∧ Together D S ω (tm σ ω) t ∧ l ≤ pos t ω - pos (tm σ ω) ω})

/-! ## 2. The lists of a level -/

/-- The **entrance times** of the level `r`: the times at which the radial coordinate of a component is `r` for the first time. -/
def entSet (r : ℝ) (ω : Ω) : Set ℝ≥0 :=
  {t | S 0 ω ≤ t ∧ 0 < D t ω ∧ a0 H t ω = r ∧ ∀ s < t, Together D S ω s t → a0 H s ω < r}

/-- The `k`-th entrance time: it belongs to the `k`-th component, in exploration order, with radial maximum at least `r`. It is not a
stopping time that the text uses: the entrance is recognized through the area observations. -/
def ent (r : ℝ) (k : ℕ) (ω : Ω) : WithTop ℝ≥0 := nthTime (entSet D S H r ω) k

/-- The `k`-th **mark** of the level `r` (the text's `M_{k+1}`): the complete field of that component in its first-hit chart. -/
def mark (r : ℝ) (k : ℕ) (ω : Ω) : Fld quantumStrip := cutField H (ent D S H r k) ω

end Times

/-- The law `Q_r` (text before `eq:sequential`): "the normalized law in `eq:excursion` given `H ≥ r`, in its first-hit chart, with
independent stationary lateral field", as a field on the strip; `c = γ/2 - w/γ`. -/
def hitLaw (γ c r : ℝ) : Measure (Fld quantumStrip) :=
  (fieldSample hWin latH).map fun p => toStrip γ (radField γ (Anc.firstDown 2 c r p.1) p.2)

section Lists

variable (γ : ℝ)

/-- The radial part of the bead reaches the level `ρ`. -/
def Reaches (ρ : ℝ) (h : HField) : Prop := ∃ x : ℝ, ρ ≤ mode 0 (toStrip γ h) x

/-- The labels of the beads which reach the level `ρ`. -/
def upSet (ρ : ℝ) (r : RawChain HField) : Set ℝ≥0 :=
  {s | ∃ i, (r i).isSome ∧ (lab r i).toNNReal = s ∧ Reaches γ ρ (fieldAt r i)}

/-- `i` is the entry of the `k`-th bead, in the order of the labels, which reaches the level `ρ`. -/
def IsPick (ρ : ℝ) (r : RawChain HField) (k i : ℕ) : Prop :=
  (r i).isSome ∧ Reaches γ ρ (fieldAt r i) ∧ ((lab r i).toNNReal : WithTop ℝ≥0) = nthTime (upSet γ ρ r) k

/-- A field on the strip seen from the first section at which its radial part has the value `ρ`. -/
def recenter (ρ : ℝ) (K : Fld quantumStrip) : Fld quantumStrip := slide (sInf {x | mode 0 K x = ρ}) K

/-- The `k`-th mark of the level `ρ` of a labelled chain, in its first-hit chart. (Junk: the zero field.) -/
def chainMark (ρ : ℝ) (r : RawChain HField) (k : ℕ) : Fld quantumStrip :=
  if h : ∃ i, IsPick γ ρ r k i then recenter ρ (toStrip γ (fieldAt r h.choose)) else 0

end Lists

/-- The list of the level `ρ`, **completed**: the actual marks, and when they are used up (`n` of them) the marks of a second chain from its
beginning. -/
def fullMark {Ω : Type} (γ : ℝ) (D : ℝ≥0 → Ω → ℝ) (S : ℕ → Ω → ℝ≥0) (H : ℝ≥0 → Ω → Fld quantumStrip) (ρ : ℝ) (k : ℕ)
    (p : Ω × RawChain HField) : Fld quantumStrip :=
  if ent D S H ρ k p.1 ≠ ⊤ then mark D S H ρ k p.1
  else chainMark γ ρ p.2 (k - {i | ent D S H ρ i p.1 ≠ ⊤}.ncard)

/-- **The Poisson chain realizes the marks.** On the product `Ω × X`, with an independent auxiliary space `(X, μ)`, the labelled chain `r` has the law of
the Poisson sample of intensity `ds n_w`, is independent of what is observed at the start (`𝒪`), and its lists of the levels `0, -1, -2, …` begin with
the lists of the actual marks. -/
structure Realizes {Ω X : Type} (𝒪 : MeasurableSpace Ω) [MeasurableSpace Ω] [MeasurableSpace X] (γ w : ℝ) (P : Measure Ω)
    (D : ℝ≥0 → Ω → ℝ) (S : ℕ → Ω → ℝ≥0) (H : ℝ≥0 → Ω → Fld quantumStrip) (μ : Measure X) (r : Ω × X → RawChain HField) : Prop where
  prob : IsProbabilityMeasure μ
  law : HasLawOn (P.prod μ) r (thinRaw γ w)
  indep : Indep (𝒪.comap Prod.fst) (MeasurableSpace.comap r inferInstance) (P.prod μ)
  agree : ∀ᵐ p ∂P.prod μ, ∀ n k : ℕ, ent D S H (-(n : ℝ)) k p.1 ≠ ⊤ →
    (∃ i, IsPick γ (-(n : ℝ)) (r p) k i) ∧ chainMark γ (-(n : ℝ)) (r p) k = mark D S H (-(n : ℝ)) k p.1

/-! ## 3. Beyond a cut -/

/-- `a` is the `n`-th vertical coefficient of a field on the right half-strip, as a continuous function which is zero for `x ≤ 0`, tested on
`x > 0` ("the independent mixed modes vanish continuously at the cut"). -/
def IsModeR (n : ℕ) (G : Fld rightStrip) (a : ℝ → ℝ) : Prop :=
  Continuous a ∧ (∀ x ≤ 0, a x = 0) ∧ ∀ ψ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 →
    Tendsto (fun l => G (asTest rightStrip (modeTest n l ψ))) atTop (𝓝 (∫ x, a x * ψ x))

/-- The `n`-th coefficient of a field on the right half-strip (zero if there is none). -/
def modeR (n : ℕ) (G : Fld rightStrip) : ℝ → ℝ := if h : ∃ a, IsModeR n G a then h.choose else 0

/-- `∑_{n ≥ 1} α_n e^{-nx} cos(ny)`, the part known at the cut, for coefficients `α 0, α 1, …` of `cos y, cos 2y, …`. -/
def tailFun (α : ℕ → ℝ) (z : ℂ) : ℝ :=
  ∑' n : ℕ, α n * Real.exp (-((n + 1 : ℕ) : ℝ) * z.re) * Real.cos (((n + 1 : ℕ) : ℝ) * z.im)

/-- `A = ∑_{n ≥ 1} n^{-2} |α_n|` of `eq:outerr`. -/
def coefSize (α : ℕ → ℝ) : ℝ≥0∞ := ∑' n : ℕ, ‖α n‖ₑ / ((n + 1 : ℕ) : ℝ≥0∞) ^ 2

/-- The error `eq:outerr` at the distance `u = D - L`: `1` for `u < 1`, else `1 ∧ C (e^{-2u} + A e^{-u})`. -/
def outErr (C : ℝ) (A : ℝ≥0∞) (u : ℝ) : ℝ≥0∞ :=
  if u < 1 then 1 else min 1 (ENNReal.ofReal (C * Real.exp (-2 * u)) + A * ENNReal.ofReal (C * Real.exp (-u)))

/-- The part `x > -ℓ` of the strip. -/
def farStrip (l : ℝ) : Window := win {z | z ∈ stripArea ∧ -l < z.re}

/-- The area of a field on the right half-strip, reflected evenly across the horizontal edges ("onto the cylinder"). -/
def reflArea (γ : ℝ) (G : Fld rightStrip) : Measure ℂ := qArea γ G + (qArea γ G).map star

/-- The band `(1,2) × (0,π)` in front of the cut. -/
def packBand : Set ℂ := {z | z ∈ stripArea ∧ z.re ∈ Ioo (1 : ℝ) 2}

end MoT.Sk06
