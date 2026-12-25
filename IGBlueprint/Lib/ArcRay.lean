import IGBlueprint.Marks
import IGBlueprint.Seeds
import IGBlueprint.RegularStarts
import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.N24_3FinGeoB
import IGBlueprint.Lib.N24_3FinOld
import IGBlueprint.Lib.N24_3FinMean

/-! # A simple arc from 0 is the prefix of a canonical ray

The statements of the theorem `S6b`, of its form for a piece of a line `S6bLine` and of the pieces, and the proof
that the pieces give the theorem (`S6b_of_pieces`); the pieces are proved in the files up to `ArcRayAll`. Everything is deterministic; no measurability is claimed.

`α` is the arc, with parameter in `[0,1]`; its values outside `[0,1]` play no part. For `0 < u ≤ 1` the
hull is `Kp α u = α '' [0,u]`. `F K` is the normalized exterior chart of `K`, from the punctured disk to the
complement of `K`, and `capOf K` the log capacity, both from `N24_3FinHull`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.ArcRay
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (Hull capOf ext Trans DiskStep Fam)

/-- A simple arc from 0. -/
structure Arc (α : ℝ → ℂ) : Prop where
  cont : ContinuousOn α (Icc 0 1)
  inj : InjOn α (Icc 0 1)
  zero : α 0 = 0

/-- The arc up to the parameter `u`. -/
def Kp (α : ℝ → ℂ) (u : ℝ) : Set ℂ := α '' Icc 0 u

/-! ## The theorem -/

/-- Every simple arc from 0 is the prefix of a canonical ray, and the ray has the bank values of the
flow line seed for every `k > 0`. -/
def S6b : Prop :=
  ∀ α : ℝ → ℂ, Arc α → ∃ (E : PlaneRay) (T : ℝ),
    E.canonicalTo T ∧ (∀ k : ℝ, 0 < k → E.hasBanks (Seed.flow k 0 0) T) ∧
      E.prefixTo T = Curve.ofFun fun x => pt (α x)

/-- The form which `offLine` and `offRead` use. -/
def S6bLine : Prop :=
  ∀ (a : OffRay) (s r : ℝ), s < r → ContinuousOn a.pos (Icc s r) → InjOn a.pos (Icc s r) →
    ∃ (E : PlaneRay) (T : ℝ),
      E.canonicalTo T ∧ (∀ k : ℝ, 0 < k → E.hasBanks (Seed.flow k 0 0) T) ∧
        E.prefixTo T = (a.piece s r).map (translate (-a.pos s))

/-! ## The data -/

/-- `x u` is the only point of the circle over the tip `α u`, `y u` the only one over the start 0. -/
structure Access (α : ℝ → ℂ) (x y : ℝ → ℂ) : Prop where
  tip_norm : ∀ u ∈ Ioc (0 : ℝ) 1, ‖x u‖ = 1
  tip : ∀ u ∈ Ioc (0 : ℝ) 1, N24_3Fin.F (Kp α u) (x u) = α u
  tip_only : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → N24_3Fin.F (Kp α u) z = α u → z = x u
  root_norm : ∀ u ∈ Ioc (0 : ℝ) 1, ‖y u‖ = 1
  root : ∀ u ∈ Ioc (0 : ℝ) 1, N24_3Fin.F (Kp α u) (y u) = 0
  root_only : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → N24_3Fin.F (Kp α u) z = 0 → z = y u

/-- `P u v` is the exterior chart of the longer arc read in the chart of the shorter one, on the closed
disk. The points of the circle which it sends inside are those over the new part of the arc. -/
structure Steps (α : ℝ → ℂ) (P : ℝ → ℝ → ℂ → ℂ) : Prop where
  trans : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 → Trans (Kp α u) (Kp α v) (P u v)
  inj : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 → InjOn (P u v) (ball 0 1)
  opened : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 → ∀ z : ℂ, ‖z‖ = 1 →
    (‖P u v z‖ < 1 ↔ N24_3Fin.F (Kp α v) z ∈ α '' Ioc u v)

/-- `u` is the parameter of the arc as a function of the log capacity, which ends at `T`. -/
structure Clock (α : ℝ → ℂ) (T : ℝ) (u : ℝ → ℝ) : Prop where
  mem : ∀ s ≤ T, u s ∈ Ioc (0 : ℝ) 1
  last : u T = 1
  cont : ContinuousOn u (Iic T)
  strict : StrictMonoOn u (Iic T)
  bot : Tendsto u atBot (𝓝 0)
  cap : ∀ s ≤ T, capOf (Kp α (u s)) = s

/-- `W` is a continuous angle of the tip. -/
structure Driver (T : ℝ) (u : ℝ → ℝ) (x : ℝ → ℂ) (W : ℝ → ℝ) : Prop where
  cont : ContinuousOn W (Iic T)
  tip : ∀ s ≤ T, cis (W s) = x (u s)

/-- From every start `s` the steps are a family driven by `W`, in the sense of `N24_3FinFam`. -/
def Driven (P : ℝ → ℝ → ℂ → ℂ) (T : ℝ) (u W : ℝ → ℝ) : Prop :=
  ∀ s ≤ T, Fam (T - s) (fun a b => P (u (s + a)) (u (s + b))) (fun a => W (s + a))

/-- The ray of the arc. In `PlaneRay` the driver stands with the opposite sign. -/
def rayOf (α : ℝ → ℂ) (u W X : ℝ → ℝ) : PlaneRay := ⟨fun s => -W s, X, fun s => α (u s)⟩

/-! ## The pieces -/

/-- Piece 1. -/
def Hulls : Prop :=
  ∀ α : ℝ → ℂ, Arc α → ∀ u ∈ Ioc (0 : ℝ) 1, Hull (Kp α u) ∧ ext (Kp α u) = (Kp α u)ᶜ

/-- Piece 2. -/
def Accesses : Prop := ∀ α : ℝ → ℂ, Arc α → ∃ x y : ℝ → ℂ, Access α x y

/-- Piece 3. The circle over the new part of the arc is one open arc, with both ends over `α u`. -/
def OpenedArc : Prop :=
  ∀ α : ℝ → ℂ, Arc α → ∀ u v : ℝ, 0 < u → u < v → v ≤ 1 →
    ∃ a b : ℝ, a < b ∧ b < a + 2 * π ∧
      N24_3Fin.F (Kp α v) (cis a) = α u ∧ N24_3Fin.F (Kp α v) (cis b) = α u ∧
      ∀ θ ∈ Icc a (a + 2 * π), (N24_3Fin.F (Kp α v) (cis θ) ∈ α '' Ioc u v ↔ θ ∈ Ioo a b)

/-- Piece 4. -/
def Transitions : Prop :=
  ∀ (α : ℝ → ℂ) (x y : ℝ → ℂ), Arc α → Access α x y → ∃ P : ℝ → ℝ → ℂ → ℂ, Steps α P

/-- Piece 5. -/
def Clocks : Prop :=
  ∀ (α : ℝ → ℂ) (P : ℝ → ℝ → ℂ → ℂ), Arc α → Steps α P → ∃ (T : ℝ) (u : ℝ → ℝ), Clock α T u

/-- Piece 6. The start grows to a fixed end: the opened points come close to the tip. -/
def SmallLeft : Prop :=
  ∀ (α : ℝ → ℂ) (x y : ℝ → ℂ) (P : ℝ → ℝ → ℂ → ℂ), Arc α → Access α x y → Steps α P →
    ∀ v ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∃ δ > 0, ∀ u : ℝ, 0 < u → u ≤ v → v - u < δ →
      ∀ z : ℂ, ‖z‖ = 1 → ‖P u v z‖ < 1 → ‖z - x v‖ < ε

/-- Piece 7. The end falls to a fixed start: the opened points come close to one another. -/
def SmallRight : Prop :=
  ∀ (α : ℝ → ℂ) (x y : ℝ → ℂ) (P : ℝ → ℝ → ℂ → ℂ), Arc α → Access α x y → Steps α P →
    ∀ u ∈ Ioo (0 : ℝ) 1, ∀ ε > 0, ∃ δ > 0, ∀ v : ℝ, u ≤ v → v ≤ 1 → v - u < δ →
      ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ‖P u v z‖ < 1 → ‖P u v w‖ < 1 → ‖z - w‖ < ε

/-- Piece 8. An injective step with small capacity which opens only points near `x₀` is near the identity
on the whole closed disk. -/
def NearId : Prop :=
  ∀ (P : ℂ → ℂ) (d ε : ℝ) (x₀ : ℂ), DiskStep P d → InjOn P (ball 0 1) → ‖x₀‖ = 1 →
    0 < ε → ε ≤ 1 / 100 → d ≤ ε ^ 2 → (∀ z : ℂ, ‖z‖ = 1 → ‖P z‖ < 1 → ‖z - x₀‖ < ε) →
    ∀ z : ℂ, ‖z‖ ≤ 1 → ‖P z - z‖ ≤ 12 * ε

/-- Piece 9. -/
def Drive : Prop :=
  ∀ (α : ℝ → ℂ) (x y : ℝ → ℂ) (P : ℝ → ℝ → ℂ → ℂ) (T : ℝ) (u : ℝ → ℝ),
    Arc α → Access α x y → Steps α P → Clock α T u → ∃ W : ℝ → ℝ, Driver T u x W ∧ Driven P T u W

/-- Piece 10. The separator `X` plays no part. -/
def Geometric : Prop :=
  ∀ (α : ℝ → ℂ) (x y : ℝ → ℂ) (P : ℝ → ℝ → ℂ → ℂ) (T : ℝ) (u W X : ℝ → ℝ),
    Arc α → Access α x y → Steps α P → Clock α T u → Driver T u x W → Driven P T u W →
    (∀ s, X s ∈ Icc 0 fullTurn) → (rayOf α u W X).geometricTo T

/-- Piece 11. The separator is the angle of the start 0 of the arc. -/
def Passive : Prop :=
  ∀ (α : ℝ → ℂ) (x y : ℝ → ℂ) (P : ℝ → ℝ → ℂ → ℂ) (T : ℝ) (u W : ℝ → ℝ),
    Arc α → Access α x y → Steps α P → Clock α T u → Driver T u x W → Driven P T u W →
    ∃ X : ℝ → ℝ, (∀ s, X s ∈ Icc 0 fullTurn) ∧ (rayOf α u W X).passiveTo T

/-- Piece 12. For any geometric ray whose trace does not separate the plane. -/
def Banks : Prop :=
  ∀ (e : PlaneRay) (T : ℝ), e.geometricTo T → ext (e.trace T) = (e.trace T)ᶜ →
    ∀ k : ℝ, 0 < k → e.hasBanks (Seed.flow k 0 0) T

/-- Piece 13. -/
def Reading : Prop :=
  ∀ (α : ℝ → ℂ) (T : ℝ) (u W X : ℝ → ℝ), Arc α → Clock α T u →
    (∀ s ≤ T, (rayOf α u W X).trace s = Kp α (u s)) ∧
      (rayOf α u W X).prefixTo T = Curve.ofFun fun x => pt (α x)

/-- Piece 14. -/
def LineForm : Prop := S6b → S6bLine

/-! ## The pieces give the theorem -/

theorem S6b_of_pieces (h1 : Hulls) (h2 : Accesses) (h3 : OpenedArc) (h4 : Transitions) (h5 : Clocks)
    (h6 : SmallLeft) (h7 : SmallRight) (h8 : NearId)
    (h9 : OpenedArc → SmallLeft → SmallRight → NearId → Drive)
    (h10 : Geometric) (h11 : Passive) (h12 : Banks) (h13 : Reading) : S6b := by
  intro α hα
  obtain ⟨x, y, ha⟩ := h2 α hα
  obtain ⟨P, hP⟩ := h4 α x y hα ha
  obtain ⟨T, u, hu⟩ := h5 α P hα hP
  obtain ⟨W, hW, hF⟩ := h9 h3 h6 h7 h8 α x y P T u hα ha hP hu
  obtain ⟨X, hX, hp⟩ := h11 α x y P T u W hα ha hP hu hW hF
  have hg := h10 α x y P T u W X hα ha hP hu hW hF hX
  obtain ⟨ht, hpre⟩ := h13 α T u W X hα hu
  refine ⟨rayOf α u W X, T, ⟨hg, hp⟩, fun k hk => h12 _ T hg ?_ k hk, hpre⟩
  rw [ht T le_rfl]
  exact (h1 α hα _ (hu.mem T le_rfl)).2

theorem S6bLine_of_pieces (h : S6b) (h14 : LineForm) : S6bLine := h14 h

end IGBlueprint.Lib.ArcRay
