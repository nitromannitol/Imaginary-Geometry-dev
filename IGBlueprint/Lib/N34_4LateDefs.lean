import IGBlueprint.Lib.N34_4Accum44
import IGBlueprint.Lib.N34_4Reader44

/-! Definitions for `landing_late44` (node 34.4): obstacles of the half-plane, the boundary
extension of the inverse mapping-out function, and the data chosen at a contact. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4
open IGBlueprint.Lib.SphereRiemann
open QuantumZipper (H Hbar)

/-- An obstacle in the half-plane: it hangs on the real line, and its filling is the filling of
a locally connected continuum which meets the line. -/
def Obstacle44 (B : Set ℂ) : Prop :=
  Bornology.IsBounded B ∧ IsPreconnected (B ∪ Restart.lowerHalf) ∧
  ∃ A : Set ℂ, IsCompact A ∧ IsConnected A ∧ LocConn A ∧ (∀ z ∈ A, 0 ≤ z.im) ∧
    (∃ a ∈ A, a.im = 0) ∧ InteractingSLE.fillH A = InteractingSLE.fillH B

/-- The boundary extension of the inverse mapping-out function of the filling of `B`
(the conclusion of `exists_bdry_ext`). -/
structure Ext44 (B : Set ℂ) (h : ℂ → ℂ) : Prop where
  cont : ContinuousOn h Hbar
  eqOn : EqOn h (Function.invFunOn (ConformalImage.mapOut (InteractingSLE.fillH B))
    (H \ InteractingSLE.fillH B)) H
  holo : DifferentiableOn ℂ h H
  inj : InjOn h H
  image : h '' H = H \ InteractingSLE.fillH B
  line : ∀ x : ℝ, h x ∉ H \ InteractingSLE.fillH B
  proper : Tendsto h (cocompact ℂ ⊓ 𝓟 H) (cocompact ℂ)

/-- A small change of the obstacle near one boundary point changes the boundary extension
little, away from that point. -/
def HullCompare44 : Prop :=
  ∀ (B : Set ℂ) (h : ℂ → ℂ) (y : ℂ) (x : ℝ), Obstacle44 B → Ext44 B h → InjOn h Hbar →
    y ∈ H → h x = y →
  ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (B₁ : Set ℂ) (h₁ : ℂ → ℂ), Obstacle44 B₁ → Ext44 B₁ h₁ → InjOn h₁ Hbar →
    B₁ ⊆ B → InteractingSLE.fillH B ⊆ InteractingSLE.fillH B₁ ∪ Metric.closedBall y ρ →
    (∀ ζ ∈ Hbar, ‖h₁ ζ - y‖ ≤ ρ → ‖ζ - x‖ ≤ ε) ∧
    (∀ ζ ∈ Hbar, ‖h₁ ζ - y‖ ≤ ε ∨ ∃ ω ∈ Hbar, ‖ω - ζ‖ ≤ ε ∧ h ω = h₁ ζ) ∧
    (∀ ω ∈ Hbar, ∃ ζ ∈ Hbar, ‖ζ - ω‖ ≤ ε ∧ h₁ ζ = h ω)

/-- The half-plane obstacle of the code `c` at the time `τ` of the second line. -/
def obs44 (c : Code44) (C : GateChart) (M P : Set ℂ) (a b : Passage) (u τ : ℝ) : Set ℂ :=
  pre44 c (C.map '' (M ∩ (a.pos '' Icc 0 u ∪ b.pos '' Icc 0 τ)) ∩ P)

/-- The open set of the chart plane in which the final chart takes its values. -/
def tube44 (c : Code44) (P : Set ℂ) : Set ℂ :=
  interior P ∩ (fun z => z + (c.n : ℂ) * I) ⁻¹' interior (rotCompactBase c.D.1 (pythUnit c.u))

/-- From the half-plane back to the chart plane (before `C.map⁻¹`). -/
def back44 (c : Code44) (ζ : ℂ) : ℂ :=
  rotMobiusHToDisk c.D.1 (pythUnit c.u) ζ - (c.n : ℂ) * I

/-- What is chosen at the contact `(s, t)`. -/
structure LateData44 where
  M : Set ℂ
  P : Set ℂ
  i : ℕ
  h : ℂ → ℂ
  x : ℝ
  ωa : ℝ
  ωb : ℝ
  ω : ℂ
  sm : ℝ
  xa : ℝ
  xb : ℝ
  w : ℝ

namespace LateData44

def c (g : LateData44) : Code44 := code44 g.i

def q (g : LateData44) : ℝ := ((g.c.q.1 : ℚ) : ℝ)

end LateData44

/-- The geometry at the contact `(s, t)`. -/
structure LateGeom44 (C : GateChart) (e : Side) (a b : Passage) (s t u v r : ℝ)
    (g : LateData44) : Prop where
  boxM : Box44 g.M
  Mcap : g.M ⊆ points C.cap
  Mball : g.M ⊆ Metric.ball (a.pos s) r
  boxP : Box44 g.P
  PM : g.P ⊆ C.map '' interior g.M
  sm_mem : g.sm ∈ Ioo 0 s
  xa_mem : g.xa ∈ Ioo s u
  xb_mem : g.xb ∈ Ioo 0 t
  w_mem : g.w ∈ Ioo t v
  aM : a.pos '' Icc g.sm g.xa ⊆ interior g.M
  bM : b.pos '' Icc g.xb g.w ⊆ interior g.M
  aP : C.map '' (a.pos '' Icc g.sm g.xa) ⊆ tube44 g.c g.P
  bP : C.map '' (b.pos '' Icc g.xb g.w) ⊆ tube44 g.c g.P
  obs : Obstacle44 (obs44 g.c C g.M g.P a b u t)
  ext : Ext44 (obs44 g.c C g.M g.P a b u t) g.h
  inj : InjOn g.h Hbar
  tip : tipH44 g.c (C.map (a.pos s)) ∈ H
  hx : g.h g.x = tipH44 g.c (C.map (a.pos s))
  chart : ∀ z ∈ closure (halfDisk 4),
    g.h (g.x + g.q * z) ∈ H ∧ back44 g.c (g.h (g.x + g.q * z)) ∈ tube44 g.c g.P
  ha : g.h g.ωa = tipH44 g.c (C.map (a.pos g.xa))
  hb : g.h g.ωb = tipH44 g.c (C.map (b.pos g.xb))
  hω : g.ω ∈ Hbar ∧ g.h g.ω = tipH44 g.c (C.map (b.pos g.w))
  side_a : g.ωa - g.x ∈ e.opp.ray ∧ 5 * g.q < |g.ωa - g.x|
  side_b : g.ωb - g.x ∈ e.ray ∧ 5 * g.q < |g.ωb - g.x|
  far : 2 * g.q < ‖g.ω - g.x‖
  /-- The hull of a late contact differs from the hull at `t` only near the tip. -/
  near : ∀ ρ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ s₀ t₁ : ℝ, (s₀, t₁) ∈ a.gateContacts b →
    t₁ ∈ Ioc (t - δ) t → s₀ ≤ s → Isolated44 a b u t₁ →
    InteractingSLE.fillH (obs44 g.c C g.M g.P a b u t) ⊆
      InteractingSLE.fillH (obs44 g.c C g.M g.P a b u t₁) ∪
        Metric.closedBall (tipH44 g.c (C.map (a.pos s))) ρ
  /-- At a late contact the hull is again good, and the two arms and the continuation of the
  second line are on its boundary or inside. -/
  late : ∃ δ > (0 : ℝ), ∀ s₀ t₁ : ℝ, (s₀, t₁) ∈ a.gateContacts b →
    t₁ ∈ Ioc (t - δ) t → s₀ ≤ s → Isolated44 a b u t₁ →
    Obstacle44 (obs44 g.c C g.M g.P a b u t₁) ∧
    ∀ h₁, Ext44 (obs44 g.c C g.M g.P a b u t₁) h₁ → InjOn h₁ Hbar ∧
      (fun z => tipH44 g.c (C.map z)) '' (a.pos '' Icc s₀ g.xa ∪ b.pos '' Icc g.xb g.w) ⊆
        h₁ '' Hbar

end IGBlueprint.Lib.N34_4
