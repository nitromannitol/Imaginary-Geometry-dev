import IGBlueprint.Lib.N27_3ReportActual
import IGBlueprint.Lib.N27_3ReportChart
import IGBlueprint.Lib.N27_3StartFlank
import IGBlueprint.Lib.N27_3GateData
import IGBlueprint.Lib.N27_3StartMobius

/-!
The data shared by the parts of the panel cover: a disk chart of a report domain with its two start
points, the half-plane chart obtained from it, the arm tracks, and the launch data at a start.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_6 (exteriorPhase)

/-- The real start of arm `i`: `0` or `1`, swapped by `sw`. -/
def spot (sw : Bool) (i : Fin 2) : ℝ := bif (sw == decide (i = 0)) then 1 else 0

theorem gateOf_spot (k : ℝ) (sw : Bool) (α β : ℝ) :
    (gateOf k sw α β).x = spot sw 0 ∧ (gateOf k sw α β).y = spot sw 1 := by
  cases sw <;> simp [gateOf, spot]

variable {U : Window}

/-- A disk chart of the report domain, with the two points of the circle that are sent to the two
tips. -/
structure DiskSheet (z : Fin 2 → ℂ) (c : CutCode) (V : Window) (a : ℂ) (ρ : ℝ) where
  F : Store U → ℂ → ℂ
  x : Fin 2 → Store U → ℂ
  measF : Measurable fun p : Store U × ℂ => F p.1 p.2
  measx : ∀ i, Measurable (x i)
  chart : ∀ r, DifferentiableOn ℂ (F r) D ∧ BijOn (F r) D (reportDomain z c V a ρ r)
  ends : ∀ r ∈ TipReports z c V a,
    ContinuousOn (extendFrom D (F r)) (closedBall 0 1) ∧
    EqOn (extendFrom D (F r)) (F r) D ∧
    MapsTo (extendFrom D (F r)) (sphere 0 1) (frontier (reportDomain z c V a ρ r)) ∧
    extendFrom D (F r) '' closedBall 0 1 = closure (reportDomain z c V a ρ r) ∧
    x 0 r ≠ x 1 r ∧ ∀ i, x i r ∈ sphere (0 : ℂ) 1 ∧
      extendFrom D (F r) (x i r) = tip z c i r

theorem nonempty_diskSheet (hc : ChartCodes) {z : Fin 2 → ℂ} {c : CutCode} {V : Window} {a : ℂ}
    {ρ : ℝ} (hV : ConformalDisk V) (hρ : 0 < ρ) (ha : ball a ρ ⊆ points V) :
    Nonempty (DiskSheet (U := U) z c V a ρ) := by
  obtain ⟨F, x, hF, hx, hchart, hends⟩ := exists_reportStarts (U := U) z c V a hc hV hρ ha
  exact ⟨⟨F, x, hF, hx, hchart, hends⟩⟩

variable {z : Fin 2 → ℂ} {c : CutCode} {V : Window} {a : ℂ} {ρ : ℝ}

/-- The third parameter of the Möbius map that sends `0` and `1` to the two starts. -/
def DiskSheet.tau (S : DiskSheet (U := U) z c V a ρ) (sw : Bool) (pole : ℂ) (r : Store U) : ℂ :=
  startTau (S.x (bif sw then 1 else 0) r) (S.x (bif sw then 0 else 1) r) pole

/-- The cyclic order of the two starts seen from the pole that makes `tau` a point of the upper
half plane. -/
def DiskSheet.Ordered (S : DiskSheet (U := U) z c V a ρ) (sw : Bool) (pole : ℂ)
    (r : Store U) : Prop :=
  circleCot (S.x (bif sw then 0 else 1) r / pole) < circleCot (S.x (bif sw then 1 else 0) r / pole)

/-- The half-plane chart of a disk sheet with its pole, together with its derivative and secant
arguments. -/
structure HalfSheet (S : DiskSheet (U := U) z c V a ρ) (sw : Bool) (pole : ℂ) where
  m : Store U × ℂ → ℂ
  arg : Store U × ℂ → ℝ
  turn : Store U × ℂ × ℂ → ℝ
  measm : Measurable m
  measa : Measurable arg
  meast : Measurable turn
  eq : ∀ r w, m (r, w) = S.F r (startMob pole (S.tau sw pole r) w)
  chart : ∀ r, DifferentiableOn ℂ (fun w => m (r, w)) H ∧
    BijOn (fun w => m (r, w)) H (reportDomain z c V a ρ r) ∧
    Lift H (fun w => m (r, w)) (fun w => arg (r, w)) ∧
    PairLift H (fun w => m (r, w)) (fun w w' => turn (r, w, w')) ∧
    ∀ w ∈ H, Tendsto (fun w' => turn (r, w, w')) (𝓝[≠] w) (𝓝 (arg (r, w)))

theorem nonempty_halfSheet (S : DiskSheet (U := U) z c V a ρ) (sw : Bool) {pole : ℂ}
    (hp : ‖pole‖ = 1) (hV : ConformalDisk V) (hρ : 0 < ρ) (ha : ball a ρ ⊆ points V) :
    Nonempty (HalfSheet S sw pole) := by
  obtain ⟨m, arg, turn, hm, harg, hturn, heq, hch⟩ :=
    exists_halfChart z c V a S.F (S.x (bif sw then 1 else 0)) (S.x (bif sw then 0 else 1))
      S.measF (S.measx _) (S.measx _) hp ρ S.chart hV hρ ha
  exact ⟨⟨m, arg, turn, hm, harg, hturn, heq, hch⟩⟩

/-- The gate chart on a window inside the half plane. -/
def HalfSheet.gate {S : DiskSheet (U := U) z c V a ρ} {sw : Bool} {pole : ℂ}
    (K : HalfSheet S sw pole) (W : Window) (r : Store U) : GateChart :=
  ⟨W, fun w => K.m (r, w), fun w w' => K.turn (r, w, w'), fun w => K.arg (r, w)⟩

/-- An arm read in a chart: a simple curve from the real start `x` whose image is the passage on
`(u, r]`, with secant arguments principal from the start. -/
def PreTrack (W : Set ℂ) (f : ℂ → ℂ) (x : ℝ) (a : Passage) (u r : ℝ) (p : ℝ → ℂ) : Prop :=
  u < r ∧ ContinuousOn p (Icc u r) ∧ InjOn p (Icc u r) ∧ p u = (x : ℂ) ∧
    Icc u r ⊆ a.I ∧ MapsTo p (Ioc u r) W ∧ (∀ i ∈ Ioc u r, f (p i) = a.pos i) ∧
    ∃ L : ℝ → ℝ → ℝ, liftedSecants (Icc u r) p L ∧ ∀ i ∈ Ioc u r, L u i = (p i - p u).arg

/-- The launch data of the ray `b` at its tip at time `s`, read through the chart `f` of the
exterior with derivative argument `g`, which differs from the calibrated phase by `j` turns, with
boundary limits on the interval of radius `ρ`. -/
def LaunchFlank (b : PlaneRay) (s k : ℝ) (f : ℂ → ℂ) (g : ℂ → ℝ) (j : ℤ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ ≤ 1 / 4 ∧ DifferentiableOn ℂ f H ∧ InjOn f H ∧ MapsTo f H (b.exterior s) ∧
  (∀ t ∈ Ioo (-ρ) ρ, ∃ p ∈ b.trace s, Tendsto f (𝓝[H] (t : ℂ)) (𝓝 p)) ∧
  ∃ o : Opening, o.a = b.lifted (Seed.flow k 0 0).ρ s ∧ o.valid ∧ o.unforced ∧
    reciprocalDisk (b.trace s) s (b.inv s) ∧
    Tendsto (b.jCoord s ∘ f) (𝓝[H] (0 : ℂ)) (𝓝 (cis o.a.w)) ∧
    ∃ δ θ : ℂ → ℝ, ContinuousOn δ H ∧
      (∀ w ∈ H, ArgOf (δ w) (b.jCoord s (f w))) ∧
      Tendsto δ (𝓝[H] (0 : ℂ)) (𝓝 (-(b.U s))) ∧
      Tendsto θ (𝓝[H] (0 : ℂ)) (𝓝 (-(b.U s) + π / 2)) ∧
      Lift H f (fun w => exteriorPhase b s (f w) - 2 * δ w + θ w) ∧
      (∀ w ∈ H, g w = exteriorPhase b s (f w) - 2 * δ w + θ w - fullTurn * j) ∧
      ∀ t ∈ Ioo (-ρ) ρ, t ≠ 0 →
        Tendsto (fun w => b.mean (Seed.flow k 0 0) s (f w) -
            chi k * (exteriorPhase b s (f w) - 2 * δ w + θ w))
          (𝓝[H] (t : ℂ)) (𝓝 (if t < 0 then -lam k else lam k))

/-- The boundary values of `f` near the start stay off the set `E`. -/
def ClearNear (f : ℂ → ℂ) (E : Set ℂ) (ρ : ℝ) : Prop :=
  ∀ t ∈ Ioo (-ρ) ρ, ∀ p, Tendsto f (𝓝[H] (t : ℂ)) (𝓝 p) → p ∉ E

/-- The window meets the real line only near the two starts. -/
def NearSpots (W : Window) (sw : Bool) (ρ : Fin 2 → ℝ) : Prop :=
  ∀ t : ℝ, (t : ℂ) ∈ closure (points W) → ∃ i, |t - spot sw i| < ρ i

/-- The gate pair of a panel: the two ray angles, shifted by the turn counts of the chart. -/
def armGate (k : ℝ) (sw : Bool) (θ : Fin 2 → ℝ) (j : Fin 2 → ℤ) : GatePair :=
  gateOf k sw (θ 0 - fullTurn * j 0) (θ 1 - fullTurn * j 1)

theorem armGate_valid (k : ℝ) (sw : Bool) (θ : Fin 2 → ℝ) (j : Fin 2 → ℤ) :
    (armGate k sw θ j).valid k :=
  gateOf_valid _ _ _ _

end IGBlueprint.Lib.N27_3
