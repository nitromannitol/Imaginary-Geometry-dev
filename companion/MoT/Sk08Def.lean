import MoT.Anc8Def
import MoT.Anc_6_2Def
import MoT.Anc6EDef

/-!
# Section 8, words for the pieces

* `Run D Ω`: the data of a reverse exploration in the frame `D` (half-plane or disk): the geometric information, the
  separation of the two marks, the block ends, the marks, the transition maps between the current frames, the strip chart of the
  current component, the position of the cut, and the field in the current frame. `Run.strip` is the field in the moving strip.
* `Run.Geom`, `Run.Law`: the hypotheses of piece 8h  on the geometry and on the field. They are asked for EVERY `ω`: the
  constructions 8i, 8j put the bad null set into the information and freeze the exploration there (separation zero, maps the identity,
  field zero).
* `Run.record`, `Run.obs`: the observations of text §8.3 ("At a zero keep the entire current field. In an open gap keep its restriction
  to the open exterior of the closed right half-strip").
* `chordTip`, `chordForce`, `chordInfo`, `chordChart`: the reverse block of the chord, read from the time `T` backwards.
* `RayGap.IsStrip`: the field of a component of the ray on the strip; `RayGap.IsField` is this one, read on `ℍ`.
* `aheadH`, `aheadD`: the marked driver after the inward (forward) time `v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk08

open Anc6 Anc8

/-! ## A reverse exploration -/

/-- The data of a reverse exploration in the frame `D`, at the reverse times `t ≥ 0`. -/
structure Run (D : Anc6.Frame) (Ω : Type) [mΩ : MeasurableSpace Ω] where
  /-- the geometric information `𝒢_t`: the marked driver through the reverse time `t` -/
  info : Filtration ℝ≥0 mΩ
  /-- the separation of the two marks -/
  sep : ℝ≥0 → Ω → ℝ
  /-- the initial zero and the block ends -/
  stop : ℕ → Ω → ℝ≥0
  /-- the driving point `U_t` and the force point `V_t` -/
  tip : ℝ≥0 → Ω → ℂ
  force : ℝ≥0 → Ω → ℂ
  /-- the transition `g_{s,t}` from the frame at time `s` into the frame at the later time `t` -/
  map : ℝ≥0 → ℝ≥0 → Ω → ℂ → ℂ
  /-- the chart `F_t` of the current component, from the strip into the current frame, with the cut at zero -/
  chart : ℝ≥0 → Ω → ℂ → ℂ
  /-- the position of the cut in a fixed chart of the component -/
  pos : ℝ≥0 → Ω → ℝ
  /-- the field in the current frame, with its additive constant -/
  field : ℝ≥0 → Ω → Fld D.win

namespace Run

variable {D : Anc6.Frame} {Ω : Type} [mΩ : MeasurableSpace Ω] (R : Run D Ω)

/-- The time `t` is after the initial zero and in an open gap. -/
def Active (t : ℝ≥0) (ω : Ω) : Prop := R.stop 0 ω ≤ t ∧ 0 < R.sep t ω

/-- The field in the moving strip. -/
def strip (γ : ℝ) (t : ℝ≥0) (ω : Ω) : Fld quantumStrip := chg γ quantumStrip (R.chart t ω) (R.field t ω)

/-- **The geometry of a reverse exploration** (text §8.3, first part of the hypotheses). -/
structure Geom : Prop where
  adapted : ∀ t, Measurable[R.info t] (R.sep t)
  cont : ∀ ω, Continuous fun t => R.sep t ω
  nonneg : ∀ t ω, 0 ≤ R.sep t ω
  stopping : ∀ j, IsStoppingTime R.info fun ω => (R.stop j ω : WithTop ℝ≥0)
  mono : ∀ ω, Monotone fun j => R.stop j ω
  zero : ∀ j ω, R.sep (R.stop j ω) ω = 0
  exhaust : ∀ ω t, ∃ j, t ≤ R.stop j ω
  meas_tip : ∀ t, Measurable[R.info t] (R.tip t)
  meas_force : ∀ t, Measurable[R.info t] (R.force t)
  /-- the transitions are conformal and compose -/
  conf : ∀ ω s t, s ≤ t → Conf (R.map s t ω) D.win D.win
  map_self : ∀ ω t, ∀ z ∈ points D.win, R.map t t ω z = z
  map_map : ∀ ω s t u, s ≤ t → t ≤ u → ∀ z ∈ points D.win, R.map t u ω (R.map s t ω z) = R.map s u ω z
  /-- the transitions between two earlier times are Borel in the two times and in the information -/
  meas_map : ∀ z ∈ points D.win, Prog₂ R.info fun s t ω => if s ≤ t then R.map s t ω z else 0
  /-- the current component has the geometry of Lemma 6.2 -/
  free : ∀ ω t, R.Active t ω → FreeEnd D (R.chart t ω) (R.tip t ω) (R.force t ω)
  /-- its chart is Borel in the time and in the information -/
  meas_chart : ∀ z ∈ points quantumStrip, Prog R.info fun t ω => if R.Active t ω then R.chart t ω z else 0
  /-- in one gap the charts are those of one component, up to the displacement of the cut -/
  move : ∀ ω s t, s ≤ t → Together R.sep R.stop ω s t → ∀ z ∈ points quantumStrip,
    R.chart t ω z = R.map s t ω (R.chart s ω (z + ((R.pos t ω - R.pos s ω : ℝ) : ℂ)))
  /-- the cut runs through the whole strip, from `-∞` to `+∞` -/
  cut : ∀ ω, ∀ g : Gap R.sep R.stop ω, ContinuousOn (fun t => R.pos t ω) (Ioo g.1.1 g.1.2) ∧
    StrictMonoOn (fun t => R.pos t ω) (Ioo g.1.1 g.1.2) ∧ (fun t => R.pos t ω) '' Ioo g.1.1 g.1.2 = univ
  /-- displacements in one gap are known by the later time -/
  shift : Prog₂ R.info fun s t ω => if Together R.sep R.stop ω s t then some (R.pos t ω - R.pos s ω) else none
  /-- "If a zero intervenes, the earlier open domain ... misses [the present component]" -/
  apart : ∀ ω s r t, s ≤ r → r ≤ t → R.sep r ω = 0 → R.Active t ω →
    Disjoint (R.map s t ω '' points D.win) (R.chart t ω '' points quantumStrip)

/-- **The field of a reverse exploration** (text §8.3, second part of the hypotheses): one field read in all frames,
with the constant fixed by the density `ρ` in the frame at time zero; at each deterministic time in an open gap it is, given the geometric
information, the free field plus the mean `eq:kernelmean` with `r = w + 2`, modulo constants. -/
structure Law (γ w : ℝ) (P : Measure Ω) (ρ : Test D.win) : Prop where
  meas : ∀ t, Measurable (R.field t)
  move : ∀ ω s t, s ≤ t → R.field s ω = chg γ D.win (R.map s t ω) (R.field t ω)
  mass : ∫ z, ρ z = 1
  pin : ∀ ω, R.field 0 ω ρ = 0
  law : ∀ t, FreeGivenOn (R.info t) P {ω | R.Active t ω} D.win D.ker
    (fun ω => D.mean γ (w + 2) (R.tip t ω) (R.force t ω)) (R.field t)

/-- **The record at the time `s`**: nothing before the initial zero; in an open gap the field on the open exterior of the closed right
half-strip; at a zero the whole field. -/
def record (s : ℝ≥0) (ω : Ω) : Option Patch :=
  if R.stop 0 ω ≤ s then
    some (if 0 < R.sep s ω then seenPatch D (R.chart s) (R.field s) ω else ⟨D.win, R.field s ω⟩)
  else none

/-- **The observations through the time `t`**: the geometric information, the field in the frame at time zero, and all records. -/
@[instance_reducible] def obs (t : ℝ≥0) : MeasurableSpace Ω :=
  R.info t ⊔ MeasurableSpace.comap (R.field 0) inferInstance ⊔
    ⨆ s : Iic t, MeasurableSpace.comap (R.record s) inferInstance

end Run

/-! ## The reverse block of the chord -/

/-- The driving point and the force point of the chord at the reverse time `t` of the block which ends at the forward time `T`, in the
terminal frame. (Subtraction in `ℝ≥0`: after the reverse time `T` everything is frozen.) -/
def chordTip (a : Stage) (T t : ℝ≥0) : ℝ := a.W (T - t) - a.W T
def chordForce (a : Stage) (T t : ℝ≥0) : ℝ := a.V .right 0 (T - t) - a.W T

/-- The gap of the reverse block. -/
def chordGap (a : Stage) (T t : ℝ≥0) : ℝ := a.V .right 0 (T - t) - a.W (T - t)

/-- The marked reverse driver through the reverse time `t`, for a block end `τ` chosen from the chord. -/
@[instance_reducible] def chordInfo {Ω : Type} (a : Ω → Stage) (τ : Stage → ℝ≥0) (t : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => fun s : Iic t => (chordTip (a ω) (τ (a ω)) s, chordForce (a ω) (τ (a ω)) s)) inferInstance

/-- The chart from the frame at the reverse time `t` into the physical half-plane. -/
def chordChart (a : Stage) (T t : ℝ≥0) : ℂ → ℂ := QuantumZipper.fwdMapInv a.realDriver (T - t)

/-! ## The driver ahead -/

/-- The marked driver of the chord after the forward time `v`, centered at `v`: driving point and force point. -/
def aheadH (a : Stage) (v s : ℝ≥0) : ℝ × ℝ := (a.W (v + s) - a.W v, a.V .right 0 (v + s) - a.W v)

/-- The marked driver of the ray after the inward time `v`: driving point on the circle and angular gap. -/
def aheadD (a : PlaneRay) (v : ℝ) (s : ℝ≥0) : ℂ × ℝ := (cis (a.w (v + s)), a.X (v + s))

/-! ## The components of the ray -/

/-- `H` is the field `h` in a strip chart of the component of the gap `g`. -/
def RayGap.IsStrip (γ : ℝ) {a : PlaneRay} (h : PlaneField) (g : RayGap a) (H : Fld quantumStrip) : Prop :=
  ∃ l : ℝ → ℂ, Continuous l ∧ Function.Injective l ∧ (∀ t, Complex.exp (l t) = a.η t) ∧
    ∃ s₀ u₀ s₁ u₁, Consecutive l s₀ u₀ s₁ u₁ ∧ max s₀ u₀ = g.1.1 ∧ max s₁ u₁ = g.1.2 ∧
      ∃ Ψ x₁ x₂, LensChart l s₀ u₀ s₁ u₁ Ψ x₁ x₂ ∧ H = chg γ quantumStrip (fun z => Complex.exp (Ψ z)) h

theorem RayGap.isField_iff (γ : ℝ) {a : PlaneRay} (h : PlaneField) (g : RayGap a) (f : HField) :
    g.IsField γ h f ↔ ∃ H, RayGap.IsStrip γ h g H ∧ f = ofStrip γ H := by
  constructor
  · rintro ⟨l, h1, h2, h3, s₀, u₀, s₁, u₁, h4, h5, h6, Ψ, x₁, x₂, h7, h8⟩
    exact ⟨_, ⟨l, h1, h2, h3, s₀, u₀, s₁, u₁, h4, h5, h6, Ψ, x₁, x₂, h7, rfl⟩, h8⟩
  · rintro ⟨_, ⟨l, h1, h2, h3, s₀, u₀, s₁, u₁, h4, h5, h6, Ψ, x₁, x₂, h7, rfl⟩, h8⟩
    exact ⟨l, h1, h2, h3, s₀, u₀, s₁, u₁, h4, h5, h6, Ψ, x₁, x₂, h7, h8⟩

/-- The trace of the inward ray `1 / a.η`, without its ends. -/
def inTrace (a : PlaneRay) : Set ℂ := range fun t => (a.η t)⁻¹

end MoT.Sk08
