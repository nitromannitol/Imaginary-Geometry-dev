import IGBlueprint.Capacities
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N30_2FinG

/-!
# Node 30.3: definitions, and statements of separate steps

`Flat v` is the open set where a function is locally a constant integer. `turnF` is the translation of
the background field by `p.r • v`, brought back to its section in the plane; `turnN` is the integer
used for this. `OneShift`, `AdvStep`, `CircleBound` and `JoinedKnown` are steps which are proved on
their own.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_3Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB

/-- The set where `v` is locally a constant integer. -/
def Flat (v : ℂ → ℝ) : Set ℂ := {x | ∃ j : ℤ, ∀ᶠ y in 𝓝 x, v y = j}

/-- The integer which brings `g + p.r • v` back to the section of the plane field. -/
def turnN (b : Background) (r : ℝ) (v : zsSub (b.U : Set ℂ)) (g : Fld b.U) : ℤ :=
  if b.U = ⊤ then Classical.epsilon fun j : ℤ =>
    b.gauge.pin (g + r • regular b.U v.1) = shift (g + r • regular b.U v.1) (j * r) else 0

/-- The field translated by `p.r • v`. -/
def turnF (b : Background) (r : ℝ) (v : zsSub (b.U : Set ℂ)) (g : Fld b.U) : Fld b.U :=
  shift (g + r • regular b.U v.1) (turnN b r v g * r)

/-- **One ray under a translation of the field.** If `v` is the integer `c` near the window `V` moved
to the seed, then the field and the ray stopped at the exit of `V` have, under the density
`dens b.m v (-p.r)`, the law of the pair in which the field is translated and the ray gains `c` turns. -/
def OneShift : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (b : Background) (p : Seed) (h : Ω → Fld b.U)
    (γ : Ω → Ray) (z : ℂ) (θ : ℝ), p.good → b.fits p → IsProbabilityMeasure P → Measurable h →
    P.map h = b.law → RaySample b p P z θ h γ →
    ∀ (v : zsSub (b.U : Set ℂ)) (c : ℤ) (V : Window), exitWindow V (around b.U z) →
      (∃ O : Set ℂ, IsOpen O ∧ (∀ w ∈ closure (points V), w + z ∈ O) ∧ ∀ y ∈ O, v.1 y = c) →
      ∀ F : Fld b.U × PlaneRay → ℝ≥0∞, Measurable F →
        ∫⁻ x, F (h x, Ray.stop (around b.U z) V (γ x)) ∂P =
          ∫⁻ x, ENNReal.ofReal (N26_1Fin.dens b.m v (-p.r) (h x)) *
            F (turnF b p.r v (h x),
              (Ray.stop (around b.U z) V (γ x)).addIndex (c + turnN b p.r v (h x))) ∂P

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- The first requests of `r`, and one more. -/
def snocRun (r : SurveyRun d m Ω) (l : Ω → Fin n) (c : Ω → RayCut) : SurveyRun d (m + 1) Ω :=
  ⟨r.h, r.γ, fun x => Fin.snoc (r.s x) ⟨l x, c x, false⟩⟩

/-- The last request is still inside the window `W` at its seed. -/
def within (r : SurveyRun d m Ω) (W : Fin n → Window) (l : Ω → Fin n) (c : Ω → RayCut) : Set Ω :=
  {x | (c x).pointsSeen d.b.U (d.z (l x)) (r.γ x (l x)) ⊆ (· + d.z (l x)) '' points (W (l x))}

/-- **Advancing the last request by successive exits.** The windows `W q` are tried one after the
other. The window `W q` is used on an event `G q` read from the old record and the label. At this step
the request goes on until it leaves the window or is complete. -/
def AdvStep : Prop :=
  ∀ {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω)
    (l : Ω → Fin n) (c : Ω → RayCut), d.samples P r.h r.γ →
    (snocRun r l c).geometric P → (snocRun r l c).compact P →
    ∀ (W : ℕ → Fin n → Window) (G : ℕ → Fin n → Set (Reports n)), (∀ q i, MeasurableSet (G q i)) →
    (∀ q i, exitWindow (W q i) (around d.b.U (d.z i))) →
    ∃ c' : ℕ → Ω → RayCut,
      (∀ q, (snocRun r l (c' q)).geometric P ∧ (snocRun r l (c' q)).compact P ∧
        Recovers P (snocRun r l c).Z (snocRun r l (c' q)).Z ∧
        Recovers P (snocRun r l (c' (q + 1))).Z (snocRun r l (c' q)).Z) ∧
      (∀ x, c' 0 x = .seed) ∧
      ∀ q, ∃ D : Set (Reports n), MeasurableSet D ∧ ∀ᵐ x ∂P,
        ((snocRun r l (c' q)).Z x ∈ D ↔
          r.Z x ∈ G q (l x) ∧ c x ≠ .seed ∧ x ∈ within r (W q) l (c' q)) ∧
        ((snocRun r l (c' q)).Z x ∉ D → c' (q + 1) x = c' q x) ∧
        ((snocRun r l (c' q)).Z x ∈ D → c' (q + 1) x ≠ .seed ∧
          (c' (q + 1) x).pointsSeen d.b.U (d.z (l x)) (r.γ x (l x)) ⊆
            (· + d.z (l x)) '' closure (points (W q (l x)))) ∧
        (r.Z x ∈ G q (l x) → x ∈ within r (W q) l c → ∀ q' > q, c' q' x = c x)

/-- **Energy across an annulus** between two values. -/
def CircleBound : Prop :=
  ∀ (U : Set ℂ) (g : ℂ → ℝ) (x : ℂ) (ε R α β : ℝ), IsOpen U → smooth g → HasCompactSupport g →
    0 < ε → ε < R → Metric.ball x R ⊆ U →
    (∀ ρ ∈ Ioo ε R, ∃ y ∈ Metric.sphere x ρ, g y = α) →
    (∀ ρ ∈ Ioo ε R, ∃ y ∈ Metric.sphere x ρ, g y = β) →
    (α - β) ^ 2 * Real.log (R / ε) / (4 * π ^ 2) ≤ energy U g

/-- The observed pieces of `r'` with the labels of the active requests of `r`. -/
def plt {m' : ℕ} (r : SurveyRun d m Ω) (r' : SurveyRun d m' Ω) (x : Ω) : Plates m := fun i =>
  if r.active x i then ⋃ l, ⋃ (_ : (r'.s x l).label = (r.s x i).label), r'.pieces x l else ∅

/-- **Contact in the limit is read from the records.** -/
def JoinedKnown : Prop :=
  ∀ {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} (P : Measure Ω) (r : SurveyRun d m Ω)
    (N : ℕ → ℕ) (r' : ∀ t, SurveyRun d (N t) Ω), d.samples P r.h r.γ →
    (∀ t, (r' t).h = r.h ∧ (r' t).γ = r.γ ∧ (r' t).geometric P ∧ (r' t).compact P) →
    (∀ᵐ x ∂P, (List.ofFn (r.s x)).IsPrefix (List.ofFn ((r' 0).s x))) →
    ∀ i j : Fin m, ∃ D : Set (ℕ → Reports n), MeasurableSet D ∧ ∀ᵐ x ∂P,
      ((fun t => (r' t).Z x) ∈ D ↔ r.active x i ∧ r.active x j ∧
        ((points d.b.U ∩ closure (⋃ t, plt r (r' t) x i)) ∩ closure (⋃ t, plt r (r' t) x j)).Nonempty)

end IGBlueprint.Lib.N30_3Fin
