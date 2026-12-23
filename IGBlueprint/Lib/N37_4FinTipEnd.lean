import IGBlueprint.Lib.N37_4FinTipOwC
import IGBlueprint.Lib.N37_4FinTipGau

/-!
# Node 37.4: the partner chord of the ray, and the last steps of `TipTrace`

`IdxAt`: the index `i` is good for the ray up to its stop `T`. `Ptn`: a chord `a` with field `k`, which in the chart of `i` runs through the ray from the
time of `i` to a time after `T`, and which starts afresh at its time `t` of the stop.

* `RefStep`: almost surely each index which is good has a partner.
* `EndPath` (deterministic, no field): the ray after `T` runs through the image of the chord `b` in the view, if the fresh part of the partner is `b`
  in the chart `τ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (kcap)
open IGBlueprint.Lib.N28_2P2 (Inlay launchOf)

/-- A graph of the chord without forces, defined for all fields. -/
structure Grd (q : ℝ) (G : HField → Curve) : Prop where
  meas : Measurable G
  half : ∀ k, (G k).trace ⊆ closure half
  read : ∀ᵐ x ∂paired q Word.bare, G x.2 = x.1

/-- The fields whose chord is simple and is read in all nests of the indices. -/
def Vt (q : ℝ) (G : HField → Curve) : Set HField := {k | (G k).Simple ∧ halfChord (G k) ∧ ∀ i : Chx, i.Ok →
  restrictField i.N₁.middle.inside k ∈ Vn q i.N₁.middle.inside ∧
    rdr q i.N₁ (restrictField i.N₁.middle.inside k) = (G k).through i.N₁.inner.edge.trace}

/-- The clock of a chord `a` which runs, in the chart of `i`, through the ray `e` from the time of `i` to `T'`. -/
structure PClk (ρ : ℝ) (e : PlaneRay) (i : Chx) (T T' : ℝ) (a : Stage) (t : ℝ≥0) (σ : ℝ → ℝ) : Prop where
  lt : T < T'
  cont : ContinuousOn σ (Icc i.s T')
  mono : StrictMonoOn σ (Icc i.s T')
  zero : σ i.s = 0
  stop : σ T = t
  live : ENNReal.ofReal (σ T') < a.life
  ride : ∀ y ∈ Ioc (i.s : ℝ) T', a.η (σ y).toNNReal ∈ closure (kcap i.h i.a₂) ∩ H ∧ e.η y = i.χ ρ e (a.η (σ y).toNNReal)
  first : ∀ y ∈ Ioc (i.s : ℝ) T, a.η (σ y).toNNReal ∈ kcap i.h i.a₁
  last : pt (a.η (σ T').toNNReal) ∈ i.N₀.inner.edge.trace

/-- **The partner chord.** -/
structure Ptn (p : Seed) (G : HField → Curve) (i : Chx) {U : Window} (e : PlaneRay) (h : Fld U) (T S : ℝ) (a : Stage) (k : HField) (t : ℝ≥0) : Prop where
  rgl : Rgl p.q a
  read : ∀ Λ α, Brs (i.χ p.ρ e) Λ α → restrictField i.N₀.middle.inside k = fldIn p i.N₀ (i.χ p.ρ e) Λ α h
  clock : ∃ T' ≤ S, ∃ σ, PClk p.ρ e i T T' a t σ
  path : a.path = (a.segment t).join ((G (a.active p.q k t)).map (a.zipChart t))
  fresh : a.active p.q k t ∈ Vt p.q G

/-- The index `i` is good for the stage `n` of the ray `q` up to the time `T`. -/
structure IdxAt (p : Seed) (U C : Window) (a q : Ray) (n : ℕ) (T : ℝ) (i : Chx) : Prop where
  ok : i.Ok
  lt : (i.s : ℝ) < T
  face : (i.s : ℝ) ∈ Ray.inFace U q C
  fit : Fit p.ρ (q n) (points (exhauster U n)) i
  off : MapsTo (i.χ p.ρ (q n)) H (points (Wn U a q i.s))
  ride : ∀ u ∈ Ioc (i.s : ℝ) T, ∃ w ∈ kcap i.h i.a₁, (q n).η u = i.χ p.ρ (q n) w

/-- **The partner exists**, almost surely. -/
def RefStep : Prop := ∀ (p : Seed) (U : Window) (θ : Fin 2 → ℝ) (m : ℂ → ℝ) (Q : Measure (Spc U)), (can U p θ).valid Q m →
  ∀ K : Ray → Measure (MaxPair U), Given Q Prod.fst Prod.snd K → ∀ᵐ z ∂Q, ∀ (C : Window) (S : PrefixStop), Face U z.1 C → S.Valid →
    ∀ G, Grd p.q G → ∀ᵐ y ∂K z.1, Ev U C S y.1 → ∀ (n : ℕ) (i : Chx), Tt U C S y.1 < Ray.endTime U y.1 n →
      IdxAt p U C z.1 y.1 n (Tt U C S y.1) i → ∃ a k t, Ptn p G i (y.1 n) y.2 (Tt U C S y.1) (Ray.endTime U y.1 n) a k t

/-- **The path after the stop.** The fresh part `d` of the chord `a` and the chord `b` have the same image, up to the edge of the inner cap of `N₁`, under
the chart `τ`. Then the ray `e` after `T` runs through the image of `b` in the view, up to the edge of the inner cap of `N`. -/
def EndPath : Prop := ∀ (q ρ : ℝ) (v : SlitView) (C : Window) (N : Nest) (i : Chx) (e : PlaneRay) (T T' : ℝ) (a : Stage) (t : ℝ≥0) (σ : ℝ → ℝ)
  (b d : Curve) (τ : ℂ → ℂ) (β : ℂ → ℝ), v.valid C → N.valid → N.outer.flat ⊆ v.I → i.Ok → (i.s : ℝ) < T → Rgl q a →
  PClk ρ e i T T' a t σ → InjOn (i.χ ρ e) H →
  ContinuousOn e.η (Iic T') → v.f (pt 0) = pt (e.η T) → (∀ x ∈ v.I, v.f (realPt x) = v.f (pt 0) → x = 0) →
  b.Simple → halfChord b → d.Simple → halfChord d → a.path = (a.segment t).join (d.map (a.zipChart t)) →
  Inlay i.N₁ (τ '' H) (τ Complex.I) τ β → MapsTo τ H (points N.middle.inside) → (∀ z ∈ H, localCoord v.f (τ z) = i.χ ρ e (a.unzip t z)) →
  value '' (b.through N.inner.edge.trace).trace ⊆ τ '' (kcap i.h i.a₁ ∪ Complex.ofReal '' Ioo (-(i.a₁ : ℝ)) i.a₁) →
  (∀ z ∈ closure (kcap i.h i.a₁) ∩ H, a.unzip t z ∈ kcap i.h i.a₂) →
  d.through i.N₁.inner.edge.trace = (launchOf .bare τ β).segment i.N₁ b →
  ∃ T'' ∈ Ioc T T', (b.through N.inner.edge.trace).map v.f = Curve.ofFun fun x => pt (e.η (T + (T'' - T) * x))

end IGBlueprint.Lib.N37_4Fin
