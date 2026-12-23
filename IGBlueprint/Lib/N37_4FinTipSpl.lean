import IGBlueprint.Lib.N37_4FinTipFam
import IGBlueprint.Lib.N37_4FinTipJnt
import IGBlueprint.Lib.N28_2P3Goal
import IGBlueprint.SlitViews

/-!
# Node 37.4: the geometric step of `TipTrace`

A ray `e` is seen from a time `s` before the stop `T` in the half plane: the exterior chart `phys` of its past at the opening `opn`, composed with a
chart `m` of the countable family `ChFam`. The indices `Chx` are the countably many choices. `N₀` is the nest in which the ray after `s` is read,
`N₁` the nest in which it is read after `T`, once the piece between `s` and `T` is unzipped.

`GeoStep` (deterministic): for a view `v` at the tip of `e` at the time `T`, a valid nest `N` of the view and a compact connected set `Q` in the
closed inner cap of `N` which meets the real line only at `0`, there is an index `i`, with `s` as late as we want, such that
* the chart fits (`Fit`), and its values are values of the view or points of the ray between `s` and `T`,
* the ray between `s` and `T` runs in the inner cap of `N₁`,
* after unzipping this piece the change of coordinates from the chart to the view is an inlay `τ` of `N₁`, which covers `Q`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (kcap karc capW capW_valid capW_within kcap_region kcap_mono CapChart hat phys Clear)
open IGBlueprint.Lib.N24_3Fin (ext)
open IGBlueprint.Lib.N28_2P2 (Inlay)
open IGBlueprint.Lib.N28_2P3 (opn seat)

/-- The countable family of charts. -/
def ChFam : Set ((ℂ → ℂ) × (ℂ → ℂ)) := Classical.choose exists_fam

theorem chFam_spec : ChFam.Countable ∧ (∀ c ∈ ChFam, CapChart c.1 1 c.2) ∧
    ∀ g k δ, CapChart g δ k → 1 < δ → ∀ b ∈ Ioo 1 δ, ∀ Q, IsCompact Q → Q ⊆ Hi → ∃ c ∈ ChFam, ∃ h a : ℚ, 0 < h ∧ 0 < a ∧ a < 1 ∧
      hat g k '' Q ⊆ hat c.1 c.2 '' (closure (kcap h a) \ N27_3Fin.edgeS h a) ∧
      ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ z ∈ Hi, hat c.1 c.2 z ∈ hat g k '' closure (kcap h₁ b) := Classical.choose_spec exists_fam

/-- The circle cap of height `h` over `(-a, a)`. -/
def kc (h a : ℝ) : Cap := capW (-a) a (karc h a) (kcap h a)

/-- A nest of circle caps. -/
def kn (h a b c : ℝ) : Nest := ⟨kc h a, kc h b, kc h c⟩

theorem kc_within {h a b : ℝ} (hh : 0 < h) (ha : 0 < a) (hab : a < b) : (kc h a).within (kc h b) :=
  capW_within (kcap_region hh ha) (kcap_region hh (ha.trans hab)) (by linarith) hab (kcap_mono hh le_rfl ha hab)

theorem kn_valid {h a b c : ℝ} (hh : 0 < h) (ha : 0 < a) (hab : a < b) (hbc : b < c) : (kn h a b c).valid :=
  ⟨capW_valid (kcap_region hh ha), capW_valid (kcap_region hh (ha.trans hab)), capW_valid (kcap_region hh ((ha.trans hab).trans hbc)),
    kc_within hh ha hab, kc_within hh (ha.trans hab) hbc⟩

/-- **An index**: the time, the position of the pole, the side of the test point of the opening, the chart with its real part, and the caps. -/
structure Chx where
  s : ℚ
  r : ℚ
  E : Side
  m : ℂ → ℂ
  k : ℂ → ℂ
  h : ℚ
  a₁ : ℚ
  a₂ : ℚ
  a₃ : ℚ
  a₄ : ℚ

namespace Chx

variable (i : Chx)

structure Ok : Prop where
  mem : (i.m, i.k) ∈ ChFam
  pole : (i.r : ℝ) ∈ Ioo 0 fullTurn
  hh : 0 < (i.h : ℝ)
  h₁ : 0 < (i.a₁ : ℝ)
  h₂ : (i.a₁ : ℝ) < i.a₂
  h₃ : (i.a₂ : ℝ) < i.a₃
  h₄ : (i.a₃ : ℝ) < i.a₄
  h₅ : (i.a₄ : ℝ) < 1

/-- The nest in which the ray after `s` is read. -/
def N₀ : Nest := kn i.h i.a₂ i.a₃ i.a₄

/-- The nest in which the ray after `T` is read. -/
def N₁ : Nest := kn i.h i.a₁ i.a₂ i.a₃

/-- The opening at the time `s`. -/
def o (ρ : ℝ) (e : PlaneRay) : Opening := opn ρ i.r i.E e i.s

/-- The chart with its real values. -/
def g : ℂ → ℂ := hat i.m i.k

/-- **The chart of the ray at the time `s`.** -/
def χ (ρ : ℝ) (e : PlaneRay) (z : ℂ) : ℂ := phys (e.trace i.s) (i.o ρ e) (i.g z)

variable {i}

theorem Ok.valid₀ (h : i.Ok) : i.N₀.valid := kn_valid h.hh (h.h₁.trans h.h₂) h.h₃ h.h₄
theorem Ok.valid₁ (h : i.Ok) : i.N₁.valid := kn_valid h.hh h.h₁ h.h₂ h.h₃
theorem Ok.chart (h : i.Ok) : CapChart i.m 1 i.k := chFam_spec.2.1 _ h.mem

end Chx

/-- **The chart fits to the ray at the time `s`**: the opening is legal, the force is off the base of the chart, and the closed chart is off the pole
and has its values in `V`. -/
structure Fit (ρ : ℝ) (e : PlaneRay) (V : Set ℂ) (i : Chx) : Prop where
  val : (i.o ρ e).valid
  unf : (i.o ρ e).unforced
  clr : ∃ c > 0, Clear (i.o ρ e).word c ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖i.k z‖ < c
  pole : ∀ z ∈ Hi, i.g z ≠ seat i.r
  maps : ∀ z ∈ Hi, i.χ ρ e z ∈ V

/-- The chord `a` up to the time `t` runs, in the chart, through the ray between `s` and `T`, in the inner cap of `N₁`. -/
structure Goes (ρ : ℝ) (e : PlaneRay) (T : ℝ) (i : Chx) (a : Stage) (t : ℝ≥0) : Prop where
  pos : 0 < t
  live : (t : ℝ≥0∞) < a.life
  clock : ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc i.s T) ∧ StrictMonoOn σ (Icc i.s T) ∧ σ i.s = 0 ∧ σ T = t ∧
    ∀ y ∈ Ioc (i.s : ℝ) T, a.η (σ y).toNNReal ∈ kcap i.h i.a₁ ∧ e.η y = i.χ ρ e (a.η (σ y).toNNReal)

/-- **The view `v` at the tip of the ray `e` at the time `T`.** -/
structure AtRay (v : SlitView) (C : Window) (e : PlaneRay) (T S : ℝ) : Prop where
  lt : T < S
  geo : e.geometricTo S
  ord : e.ordinaryTo S
  cont : Continuous e.X
  force : e.X T ∈ Ioo 0 fullTurn
  free : ∀ u < T, e.η u ≠ e.η T
  valid : v.valid C
  off : MapsTo (localCoord v.f) H (ext (e.trace T))
  tip : v.f (pt 0) = pt (e.η T)
  bank : ∃ δ > 0, ∀ x : ℝ, |x| < δ → ∃ z ∈ e.trace T, v.f (realPt x) = pt z
  inj : ∀ x ∈ v.I, v.f (realPt x) = v.f (pt 0) → x = 0

/-- **The geometric step.** -/
def GeoStep : Prop := ∀ (q ρ : ℝ) (v : SlitView) (C : Window) (e : PlaneRay) (T S s₁ : ℝ) (V Q : Set ℂ) (N : Nest),
  flowing q → -2 < ρ → AtRay v C e T S → N.valid → N.outer.flat ⊆ v.I → s₁ < T → IsOpen V → e.trace T ⊆ V →
  MapsTo (localCoord v.f) (points N.middle.inside) V →
  IsCompact Q → IsPreconnected Q → (0 : ℂ) ∈ Q → Q ⊆ insert 0 H → Q ⊆ closure (points N.inner.inside) →
  ∃ i : Chx, i.Ok ∧ s₁ < i.s ∧ (i.s : ℝ) < T ∧ Fit ρ e V i ∧
    MapsTo (i.χ ρ e) H (localCoord v.f '' points N.middle.inside ∪ e.η '' Ioc (i.s : ℝ) T) ∧
    (∀ y ∈ Ioc (i.s : ℝ) T, ∃ u ∈ kcap i.h i.a₁, e.η y = i.χ ρ e u) ∧
    ∀ (a : Stage) (t : ℝ≥0), Rgl q a → Goes ρ e T i a t → ∃ (τ : ℂ → ℂ) (β : ℂ → ℝ), Inlay i.N₁ (τ '' H) (τ Complex.I) τ β ∧
      MapsTo τ H (points N.middle.inside) ∧ (∀ z ∈ H, localCoord v.f (τ z) = i.χ ρ e (a.unzip t z)) ∧
      Q ⊆ τ '' (kcap i.h i.a₁ ∪ Complex.ofReal '' Ioo (-(i.a₁ : ℝ)) i.a₁) ∧
      (∀ z ∈ closure (kcap i.h i.a₁) ∩ H, a.unzip t z ∈ kcap i.h i.a₂) ∧ ∀ z ∈ kcap i.h i.a₂, a.unzip t z ∈ kcap i.h i.a₃

end IGBlueprint.Lib.N37_4Fin
