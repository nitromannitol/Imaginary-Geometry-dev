import IGBlueprint.Lib.N30_4FinCurDefs

/-!
# Node 30.4: the three parts of `OwnStops`

`OwnRight`: the own past of a ray is continuous from the right. `OwnReads`: at an own stop, the absolute field in the chart of a
small cap has the heights of the ray on its banks. `OwnGraph`: at an own stop, the ray goes on as the cap graph of any field
which agrees with the field of the chart modulo the period and has these heights. `ownStops_of`: these three give `OwnStops`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint

variable {n : ℕ}

/-- The stored past of the ray `i` up to the time `t`. -/
def ownPast (d : Survey n) {Ω : Type} (γ : Ω → Fin n → Ray) (i : Fin n) (t : ℝ) (x : Ω) : Reports n :=
  Request.report d.b.U d.z (γ x) [⟨i, .cut t, true⟩] .all

/-- An own stop of the ray `i`. -/
def OwnStop (d : Survey n) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (γ : Ω → Fin n → Ray) (i : Fin n) (T : Ω → ℝ) :
    Prop :=
  AEMeasurable T P ∧ ∀ t : ℝ, Known P (observed (ownPast d γ i t)) {x | T x ≤ t}

/-- **The own past is continuous from the right.** -/
def OwnRight (d : Survey n) : Prop :=
  d.ordinary → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray), d.samples P h γ →
    ∀ (i : Fin n) (T : Ω → ℝ), AEMeasurable T P → (∀ t : ℝ, Known P (observed (ownPast d γ i t)) {x | T x < t}) →
    OwnStop d P γ i T

/-- **The heights on the banks at an own stop.** The field is the absolute one; no period is subtracted. -/
def OwnReads (d : Survey n) : Prop :=
  d.ordinary → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray), d.samples P h γ →
    ∀ (i : Fin n) (T : Ω → ℝ), OwnStop d P γ i T → ∀ᵐ x ∂P, Ray.live (around d.b.U (d.z i)) (γ x i) (T x) → ∀ j : ℕ,
      let e := Ray.atClock (around d.b.U (d.z i)) (γ x i) (T x)
      let R := (1/2 : ℝ)^j
      let o := e.tipChart d.p (T x) R
      o.valid → o.unforced →
      (∀ w ∈ halfDisk (2*R), e.capMap d.p (T x) R w + d.z i ∈ points d.b.U ∧ e.capMap d.p (T x) R w ∉ e.trace (T x)) →
      o.reads d.p.q (e.capField d.p (T x) R (d.z i) (d.θ i) (h x))

/-- The clauses of `Starts`, with every field `k` which agrees with the field of the chart modulo the period and has the right
heights in place of the field of the chart. -/
def StartsMod (p : Seed) (U : Window) (z : ℂ) (θ : ℝ) (γ : Ray) (h : Fld U) (s : ℝ) : Prop :=
  let V := around U z
  let e := Ray.atClock V γ s
  ∀ ε > 0, ∀ᶠ j : ℕ in atTop,
    let R := (1/2 : ℝ)^j
    let o := e.tipChart p s R
    let a := e.capField p s R z θ h
    o.valid ∧ o.unforced ∧ o.calibration p.q p.b p.C = 0 ∧
    (∀ w ∈ halfDisk (2*R), e.capMap p s R w + z ∈ points U ∧ e.capMap p s R w ∉ e.trace s ∧
      ‖e.capMap p s R w - e.η s‖ < ε) ∧
    ∃ t > s, Ray.live V γ t ∧ (∀ v ∈ Icc s t, ‖(Ray.atClock V γ v).η v - e.η s‖ < ε) ∧
      let b := (Ray.atClock V γ t).inward s
      o.time b = (t-s).toNNReal ∧ ∀ k : Fld (hCap (2*R)), reduceField p.r k = reduceField p.r a → o.reads p.q k →
        o.cut b = capGraph p.q (o.word,R,⟨hCap (2*R),k⟩)

/-- **The ray after an own stop is a cap graph modulo the period.** -/
def OwnGraph (d : Survey n) : Prop :=
  CapVersion d.p.q (capGraph d.p.q) → d.ordinary → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld d.b.U)
    (γ : Ω → Fin n → Ray), d.samples P h γ → ∀ (i : Fin n) (T : Ω → ℝ), OwnStop d P γ i T →
    ∀ᵐ x ∂P, Ray.live (around d.b.U (d.z i)) (γ x i) (T x) →
      StartsMod d.p d.b.U (d.z i) (d.θ i) (γ x i) (h x) (T x)

/-- **`OwnStops` from its three parts.** -/
theorem ownStops_of {d : Survey n} (h1 : OwnRight d) (h2 : OwnReads d) (h3 : OwnGraph d) : OwnStops d := by
  intro hC ho Ω _ P h γ hs i T hT hk
  have hS := h1 ho P h γ hs i T hT hk
  filter_upwards [h2 ho P h γ hs i T hS, h3 hC ho P h γ hs i T hS] with x hx1 hx2 hl ε hε
  filter_upwards [hx2 hl ε hε] with j hj
  obtain ⟨a1, a2, a3, a4, t, ht, a5, a6, a7, a8⟩ := hj
  exact ⟨a1, a2, a3, a4, t, ht, a5, a6, a7, a8 _ rfl (hx1 hl j a1 a2 fun w hw => ⟨(a4 w hw).1, (a4 w hw).2.1⟩)⟩

end IGBlueprint.Lib.N30_4Fin
