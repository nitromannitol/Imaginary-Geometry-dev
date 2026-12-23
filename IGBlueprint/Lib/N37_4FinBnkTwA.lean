import IGBlueprint.Lib.N37_4FinBnkC
import IGBlueprint.Lib.N37_4FinTipOwn
import IGBlueprint.Lib.N37_4FinLawMeaH
import IGBlueprint.Lib.N37_4FinPsI

/-!
# Node 37.4, `TwinRead`: the canonical charts at the opening, and the statements of the steps

`Cix`: an index, that is a rational time `t`, a chart of the countable family `ChFam` and rational caps. `Cix.phi i e`: the chart of the
exterior of the past of `e` at the time `t` which sends `0` to the force point. `Fits`: the ray after `t` stays off the region of the chart.
`Meets`: the curve which is read from the field in the chart, inside of the half-plane, is on the second ray.

The steps:
* `PlaneMeet`: in the plane `Meets` holds almost surely, for all indices which fit.
* `LensFit`: the nest of an index which fits is in a lens of the ray, and the entry of the lens is the opening.
* `IndexStep`: each nest of a view is covered by the chart of some index.
* `FreeStep`: from the tip one can go to infinity off the past and off the outer cap.
* `FairStep`: properties of the opening curve. `EndStep`: from `Meets` for one twin to the response.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_8Prop (Twin)
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N29_7Fin (Fine)
open IGBlueprint.Lib.N28_4Fin (Pr cw)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N27_1Fin (hat)

/-- **An index**: the time, the chart with its real part, and the caps. -/
structure Cix where
  t : ℚ
  m : ℂ → ℂ
  k : ℂ → ℂ
  h : ℚ
  a₁ : ℚ
  a₂ : ℚ
  a₃ : ℚ

/-- The place of the force point in the cover of the circle. -/
def frc (e : PlaneRay) (t : ℝ) : ℝ := -e.X t - e.U t

namespace Cix
variable (i : Cix)

structure Ok : Prop where
  mem : (i.m, i.k) ∈ ChFam
  hh : 0 < (i.h : ℝ)
  h₁ : 0 < (i.a₁ : ℝ)
  h₂ : (i.a₁ : ℝ) < i.a₂
  h₃ : (i.a₂ : ℝ) < i.a₃
  h₄ : (i.a₃ : ℝ) < 1
  turn : InjOn (fun z => Complex.exp (Complex.I * hat i.m i.k z)) Hi

/-- The nest of the caps. -/
def N : Nest := kn i.h i.a₁ i.a₂ i.a₃

/-- The place in the cover of the circle. -/
def plc (e : PlaneRay) (z : ℂ) : ℂ := (frc e i.t : ℂ) + hat i.m i.k z

/-- **The chart at the opening.** -/
def phi (e : PlaneRay) (z : ℂ) : ℂ := epsi e i.t (i.plc e z)

/-- The chart as a slit view, with its values on the base. -/
def view (e : PlaneRay) : SlitView :=
  ⟨win (i.phi e '' H), Ioo (-1) 1, fun x => e.inv i.t (pt (Complex.exp (Complex.I * i.plc e (value x))))⟩

/-- The region of the chart in the plane. -/
def cap (e : PlaneRay) : Set ℂ := i.phi e '' H

/-- The closed region. Points of its base may also be points of the ray after the time `t`. -/
def core (e : PlaneRay) : Set ℂ := closure (i.cap e)

/-- **The index fits to the ray**: the tip at the time `t` is new, the tip is not on the base of the chart, and from `t` on the ray stays off the
region of the chart. -/
structure Fits (e : PlaneRay) : Prop where
  fresh : ∀ u < (i.t : ℝ), e.η u ≠ e.η i.t
  pos : ∀ x ∈ Ioo (-1 : ℝ) 1, (hat i.m i.k (x : ℂ)).re ∈ Ioo (e.X i.t - 2 * π) (e.X i.t)
  tail : ∀ u ≥ (i.t : ℝ), e.η u ∉ i.cap e

end Cix

/-- The difference of the means of two adjacent forces and of no force. -/
def adjD (q l r : ℝ) (z : ℂ) : ℝ := (Word.adjacent l r).mean q z - Word.bare.mean q z

/-- **The field with its additive constant**, for two adjacent forces. -/
def pinA (q l r : ℝ) (A : Window) (η : Fld A) : Fld A := pin q A (η - regular A (adjD q l r)) + regular A (adjD q l r)

/-- The field in the chart of the index. -/
def chF (p : Seed) (l r : ℝ) (i : Cix) (e : PlaneRay) (L : ℂ → ℂ) (α : ℂ → ℝ) {U : Window} (g : Fld U) : Fld i.N.middle.inside :=
  pinA p.q l r i.N.middle.inside (pullAdd i.N.middle.inside (i.phi e) (brn p L α) g)

/-- **The curve of the field in the chart is on the second ray**, inside of the half-plane. -/
def Meets (p : Seed) (θ : Fin 2 → ℝ) (i : Cix) (G : Fld i.N.middle.inside → Curve) (e : PlaneRay) (B : Ray) (g : PlaneField) : Prop :=
  ∀ L α, Brs (i.phi e) L α → ∀ s : ℚ, (s : ℝ) ∈ Icc (0 : ℝ) 1 → ∀ z ∈ H, (G (chF p (wl p θ) (wr p θ) i e L α g)).run s = pt z →
    i.phi e z ∈ closure (range fun u => Complex.exp ((sheets p (θ 1) B 0).pos u))

/-- The two weights of a pair of angles are legal. -/
def Wts (p : Seed) (θ : Fin 2 → ℝ) : Prop := p.good ∧ flowing p.q ∧ p.q < 4 ∧ θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)

/-- A choice of the opening graph for each index. -/
def Graphs (p : Seed) (θ : Fin 2 → ℝ) (G : (i : Cix) → Fld i.N.middle.inside → Curve) : Prop :=
  ∀ i : Cix, i.Ok → atOpening i.N p.q (Word.adjacent (wl p θ) (wr p θ)) (G i)

/-! ### The steps -/

/-- **The step in the plane.** -/
def PlaneMeet : Prop := ∀ {p : Seed} {θ : Fin 2 → ℝ}, Wts p θ → ∀ {G : (i : Cix) → Fld i.N.middle.inside → Curve}, Graphs p θ G →
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray), conicPair p P θ h γ →
    ∀ᵐ x ∂P, ∀ e : PlaneRay, Fine e → (γ x 0).ground = e.sequence → ∀ i : Cix, i.Ok → i.Fits e →
      Meets p θ i (G i) e ((γ x 0).companion (γ x 1)) ((γ x 0).groundField p (h x))

/-- The outer cap of the index is in the lens `l`; `χ` is the transition map. -/
def InLens (i : Cix) (e : PlaneRay) (l : Lens) (N' : Nest) (χ : SphereMap) (β : ℂ → ℝ) (w₁ w₂ : ℝ) : Prop :=
  N'.valid ∧ Launch.valid i.N ⟨Word.adjacent w₁ w₂, χ, β⟩ ∧
    (∀ x ∈ Ioo i.N.outer.l i.N.outer.r, Tendsto β (𝓝[points i.N.outer.inside] (x : ℂ)) (𝓝 0)) ∧
    MapsTo χ (closure (onSphere i.N.outer.inside)) (onSphere N'.inner.inside ∪ realPt '' Ioo N'.inner.l N'.inner.r) ∧
    ∀ z ∈ points i.N.outer.inside, l.project (localCoord χ z) = i.phi e z

/-- **The lens which contains the outer cap.** -/
def LensFit : Prop := ∀ {e : PlaneRay}, Ln e → ∀ {p : Seed} {θ : ℝ} {b : Passage},
  logPartition (sheets p θ e.sequence 0) b (sheets p θ e.sequence 1) → ∀ {i : Cix}, i.Ok → i.Fits e → ∀ {w₁ w₂ : ℝ},
    (Word.adjacent w₁ w₂).ready → ∀ {s₀ t₀ : ℝ}, Lst e i.t s₀ t₀ →
      ∃ (l : Lens) (N' : Nest) (χ : SphereMap) (β : ℂ → ℝ), l.based p θ e.sequence ∧ l.scaled ∧ l.entry = pt (lineArc e.tipLog s₀) ∧
        InLens i e l N' χ β w₁ w₂

/-- What the index has to do for a nest of a view. `pos`: the tip is not on the base of the chart. `big`: the region of the chart is in a closed cap of a view. -/
structure Serves {U : Window} {a : Ray} (d : SlitFace) (v : SlitView) (N : Nest) (w₁ w₂ : ℝ) (i : Cix) (e : PlaneRay) (s₀ t₀ : ℝ) : Prop where
  ok : i.Ok
  stg : Stg U a (points d.C) e i.t s₀ t₀
  opens : d.opens = opn s₀ t₀
  valid : (i.view e).valid d.C
  cov : covers (i.view e) i.N v N w₁ w₂
  pos : ∀ x ∈ Ioo (-1 : ℝ) 1, (hat i.m i.k (x : ℂ)).re ∈ Ioo (e.X i.t - 2 * π) (e.X i.t)
  base : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ w ∈ e.trace i.t, (i.view e).f (realPt x) = pt w
  big : ∃ (c : SlitView) (h b : ℝ), c.valid d.C ∧ 0 < h ∧ 0 < b ∧ (kc h b).flat ⊆ c.I ∧
    (∀ x ∈ (kc h b).flat, ∃ w ∈ e.trace i.t, c.f (realPt x) = pt w) ∧ pt '' i.cap e ⊆ c.f '' closure (onSphere (kc h b).inside)

/-- **Each nest of a view is covered by the chart of an index.** The heights go to the chart. -/
def IndexStep : Prop := ∀ {U : Window} {a : Ray}, Rays U a → ∀ {p : Seed} {d : SlitFace}, d.valid p U a → ∀ {v : SlitView},
  v.followsBanks d U a → ∀ {N : Nest}, N.valid → N.outer.flat ⊆ v.I → ∀ {w₁ w₂ : ℝ}, (Word.adjacent w₁ w₂).ready →
    ∃ (i : Cix) (e : PlaneRay) (s₀ t₀ : ℝ), Serves (U := U) (a := a) d v N w₁ w₂ i e s₀ t₀ ∧
      ∀ {φ : ℝ} {L : ℂ → ℂ} {α : ℂ → ℝ} {M : Fld d.C}, HarmonicDist M (points d.C) → bankHeights v p φ w₁ w₂ L α M →
        ∃ L' α', bankHeights (i.view e) p φ w₁ w₂ L' α' M

/-- **A way from the tip to infinity**, off the past and off a cap of a view whose base is on the past. -/
def FreeStep : Prop := ∀ {U : Window} {a : Ray}, Rays U a → ∀ {p : Seed} {d : SlitFace}, d.valid p U a → ∀ {T : ℝ} {e : PlaneRay},
  Mate U a T e → ∀ {c : SlitView}, c.valid d.C → ∀ {h b : ℝ}, 0 < h → 0 < b → (kc h b).flat ⊆ c.I →
    (∀ x ∈ (kc h b).flat, ∃ w ∈ e.trace T, c.f (realPt x) = pt w) → pt (e.η T) ∉ c.f '' closure (onSphere (kc h b).inside) →
      ∃ γ : ℝ → ℂ, Continuous γ ∧ γ 0 = e.η T ∧ Tendsto γ atTop (Bornology.cobounded ℂ) ∧
        ∀ s > 0, γ s ∈ e.exterior T ∧ pt (γ s) ∉ c.f '' closure (onSphere (kc h b).inside)

/-- **The second ray before the opening of a face** is not in the exterior of the past. -/
def PastStep : Prop := ∀ {U : Window} {a q : Ray}, Two U a q → ∀ {T : ℝ} {e : PlaneRay}, Mate U a T e → ∀ {u : ℝ × ℝ}, pinchAt U a u →
  u.1 ≤ T → u.2 ≤ T → ∀ {σ : ℝ}, Hit U a q u σ → ∀ τ ≤ σ, posAt U q τ ∉ e.exterior T

/-- A field whose opening curve is a simple curve from the origin in the closed cap, not on the line during an interval. -/
structure Fair (q l r : ℝ) (N : Nest) (G : Fld N.middle.inside → Curve) (κ : Fld N.middle.inside) : Prop where
  flat : κ - regular N.middle.inside (adjD q l r) ∈ Vn q N.middle.inside
  start : (G κ).start = pt 0
  sub : (G κ).trace ⊆ closure (onSphere N.inner.inside)
  inj : InjOn (G κ).run (Icc 0 1)
  dense : Icc (0 : ℝ) 1 ⊆ closure {s | s ∈ Icc (0 : ℝ) 1 ∧ (∃ x : ℚ, (x : ℝ) = s) ∧ (G κ).run s ∈ half}

/-- **Almost surely the field is fair.** -/
def FairStep : Prop := ∀ {q l r : ℝ}, flowing q → q < 4 → (Word.adjacent l r).ready → ∀ {N : Nest}, N.valid →
  ∀ {G : Fld N.middle.inside → Curve}, atOpening N q (Word.adjacent l r) G →
    ∀ᵐ κ ∂(paired q (Word.adjacent l r)).map (fun x => restrictField N.middle.inside x.2), Fair q l r N G κ

/-- **The end**: for one twin, `Meets` gives the initial part of the response. -/
def EndStep : Prop := ∀ {p : Seed} {θ : Fin 2 → ℝ}, Wts p θ → ∀ {U : Window} {a q : Ray} {h : Fld U}, Two U a q → ∀ {d : SlitFace},
  d.valid p U a → Enters U q d.C → ∀ {v : SlitView} {N : Nest} {w₁ w₂ : ℝ} {i : Cix} {e₀ : PlaneRay} {s₀ t₀ : ℝ},
    Serves (U := U) (a := a) d v N w₁ w₂ i e₀ s₀ t₀ → ∀ {V : Window} {e : PlaneRay} {B : Ray} {g : PlaneField} {M : ℤ},
      Twin p (θ 0) (θ 1) h a q V e B g M → Apart p (θ 0) (θ 1) e.sequence B → insideCompactly V U →
        (∀ u ≤ (i.t : ℝ), posAt U a u ∈ points V) → i.core e₀ ⊆ points V →
          (∀ u, d.opens = some u → ∃ σ, Hit U a q u σ ∧ ∀ τ ≤ σ, posAt U q τ ∈ points V) → (∀ u ≥ (i.t : ℝ), e.η u ∉ i.cap e₀) →
            ∀ {G : Fld i.N.middle.inside → Curve}, Meets p θ i G e B g → ∀ {L : ℂ → ℂ} {α : ℂ → ℝ}, (i.view e₀).lifts L α →
              Fair p.q (wl p θ) (wr p θ) i.N G
                (restrictField i.N.middle.inside ((i.view e₀).field p (θ 1) L α (restrictField d.C h))) →
                (Curve.const ((i.view e₀).f (pt 0))).join ((G (restrictField i.N.middle.inside
                  ((i.view e₀).field p (θ 1) L α (restrictField d.C h)))).map (i.view e₀).f) ∈ (resp U q d.C).initial

end IGBlueprint.Lib.N37_4Fin
