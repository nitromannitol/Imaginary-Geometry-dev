import IGBlueprint.QScratch.PiecesGlue
import IGBlueprint.QScratch.EdgeExt

/-!
# The held mean: the mean of the field given one of the two paths (words for means_exist, w3, for s1)

In a chamber of the held path the field is that of the chamber word in the chamber chart `g : H → D.U` (strip
coordinates), moved to the strip by the imaginary-geometry rule: `u = v.mean ∘ g⁻¹ + χ arg g'` (minus the angle
`d` when the moving path is the second one). The word fixes everything but the branch of `arg g'`, i.e. the winding
of the held path. The branch: cut the strip along the ONE lift `E` of the held path which bounds the chamber on the
positive side of its chart. In the component `Ω` which contains the chamber, take a chart `Φ : H → Ω` which keeps
the infinite end at infinity; its argument `α` is normalised to `π/2` on the straight outer edge (this does not
depend on `Φ`). Across `E` the two charts differ by a map `Φ⁻¹ ∘ g` which is real with positive derivative on an
interval of the positive half line, so `arg g'` is the branch with `arg g' - α ∘ Φ⁻¹ ∘ g → 0` there. No tangent of
the path and no Loewner chain is used. In a terminal chamber this gives the directions `π/2` and `-3π/2` of
`terminalWord` on the two parts of the outer edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- `Φ` maps `H` onto the component at `w₀` of the strip cut along `E`, keeping infinity; `α` is the argument of
`Φ'` which is `π/2` on the outer edge off `E`. -/
def SideChart (I : AnnularCut) (E : Curve) (w₀ : ℂ) (Φ : ℂ → ℂ) (α : ℂ → ℝ) : Prop :=
  QuantumZipper.K3.IsConformalOnto Φ QuantumZipper.H
      (connectedComponentIn (I.openStrip \ pt ⁻¹' E.trace) w₀) ∧
    Tendsto Φ (cocompact ℂ ⊓ 𝓟 QuantumZipper.H) (cocompact ℂ) ∧
    Lift QuantumZipper.H Φ α ∧
    (∃ ξ y : ℝ, pt ((I.modulus : ℂ) + y * Complex.I) ∉ E.trace ∧
      Tendsto Φ (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝 ((I.modulus : ℂ) + y * Complex.I))) ∧
    ∀ ξ y : ℝ, pt ((I.modulus : ℂ) + y * Complex.I) ∉ E.trace →
      Tendsto Φ (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝 ((I.modulus : ℂ) + y * Complex.I)) →
        Tendsto α (𝓝[QuantumZipper.H] (ξ : ℂ)) (𝓝 (π / 2))

/-- `τ` is the argument of the derivative of the chart of the chamber `D`, on the branch given by the winding of the
lift (`B` or `C`) which carries the positive boundary: read on EVERY arc of the positive half line which lies on it.
That all these readings agree is a planar fact about the order of the two charts along the lift (Penn on P61); it is
part of the existence of `τ`, so that uniqueness needs no order. -/
def ChartTurn (I : AnnularCut) (B C : Curve) (D : Chamber) (τ : ℂ → ℝ) : Prop :=
  Lift QuantumZipper.H (localCoord D.chart) τ ∧
    ∃ E : Curve, (E = B ∨ E = C) ∧ (∃ x : ℝ, 0 < x ∧ ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ E.trace) ∧
      ∃ (Φ : ℂ → ℂ) (α : ℂ → ℝ), SideChart I E (localCoord D.chart Complex.I) Φ α ∧
        ∀ x : ℝ, 0 < x → (∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ E.trace) →
          Tendsto (fun ζ => τ ζ - α (invFunOn Φ QuantumZipper.H (localCoord D.chart ζ)))
            (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0)

/-! ### The pockets under the second crossing

When the first path moves, the second path `A` touches the bank between the driver and the force point for
`d < lam * q / 2` (the other bank for `r - d`), and the parts of the strip which it cuts off there are no chambers of
`disks`: they are listed here. -/

/-- A pocket between a lift of the held path and the left bank: a component of the strip off that lift which lies in
the gap and does not reach the outer edge, entered and left at two points of the bank. `right` says that the pocket is
on the right of the held path `A`; otherwise it is on the left of `A` moved down by one turn. One side of the chart
goes to the bank only and the other to the path only (s1: a contact of the pocket arc with the other bank cannot end
a pocket, the word would change sign there). The bank side is off both lifts, on its whole length: a held path may run
along the bank, and the region between it and such a stretch is a chamber of `disks`, where the mean is that of the
chamber word; without the clause it would be a pocket too, with another value (group L). -/
def Pocket (I : AnnularCut) (A : Curve) (right : Bool) (D : Chamber) : Prop :=
  let E := if right then A else AnnularCut.liftShift A (-1)
  IsComp (I.strip \ E.trace) D.U ∧ D.marked ∧ D.U ⊆ pt '' I.gap A false ∧
    Disjoint (closure D.U) I.oneEdge ∧ D.enter ∈ E.trace ∩ I.base ∧ D.leave ∈ E.trace ∩ I.base ∧
    E.firstTime {D.enter} < E.firstTime {D.leave} ∧
    ∀ ξ : ℝ, 0 < ξ →
      D.chart (realPt (if right then ξ else -ξ)) ∈ I.base \ (A.trace ∪ (AnnularCut.liftShift A (-1)).trace) ∧
        D.chart (realPt (if right then -ξ else ξ)) ∈ E.trace

/-- One side of a pocket is the held path, the other the bank. -/
def pocketWord (p : PairParameters) (right : Bool) : Word :=
  if right then Word.adjacent (-2) p.right else Word.adjacent p.left (-2)

/-- The constant taken off the mean of the word: `d`, and one turn less for the pocket moved down. -/
def pocketShift (p : PairParameters) (right : Bool) : ℝ := if right then p.d else p.d - p.r

/-- The argument of the derivative of the chart of a pocket: it is `-π/2` on the straight segment of the bank. -/
def PocketTurn (I : AnnularCut) (D : Chamber) (τ : ℂ → ℝ) : Prop :=
  Lift QuantumZipper.H (localCoord D.chart) τ ∧
    (∃ x : ℝ, x ≠ 0 ∧ ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ I.base) ∧
      ∀ x : ℝ, x ≠ 0 → (∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ I.base) →
        Tendsto τ (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (-(π / 2)))

/-- The component of the strip off `B` or `C` at the chamber reaches the outer edge off it, where the positive half
line of the chart has an arc on that path. Every side chart does; a bubble cut off against the bank does not. Unlike
the existence of a chart turn this is a Borel condition (no chart is quantified). -/
def SideReached (I : AnnularCut) (B C : Curve) (D : Chamber) : Prop :=
  ∃ E : Curve, (E = B ∨ E = C) ∧ (∃ x : ℝ, 0 < x ∧ ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ E.trace) ∧
    ∃ y : ℝ, pt ((I.modulus : ℂ) + y * Complex.I) ∉ E.trace ∧
      (I.modulus : ℂ) + y * Complex.I ∈
        closure (connectedComponentIn (I.openStrip \ pt ⁻¹' E.trace) (localCoord D.chart Complex.I))

theorem ChartTurn.sideReached {I : AnnularCut} {B C : Curve} {D : Chamber} {τ : ℂ → ℝ} (h : ChartTurn I B C D τ) :
    SideReached I B C D := by
  obtain ⟨-, E, hE, harc, Φ, α, ⟨hconf, -, -, ⟨ξ, y, hy, hlim⟩, -⟩, -⟩ := h
  refine ⟨E, hE, harc, y, hy, ?_⟩
  have : (𝓝[QuantumZipper.H] (ξ : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have : closure QuantumZipper.H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
    rw [this]
    simp
  refine mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ζ hζ => ?_)
  exact hconf.image_eq ▸ mem_image_of_mem Φ hζ

/-- The turn of a chamber of `disks`. The first path, held, may touch the bank above the force point (a self-touching
path, `r < lam * κ / 2`), and the second path then passes through that point (Penn on P62). The part of the strip cut
off there is a chamber which does not reach the outer edge and has no side chart: there the turn is read on the bank,
as in a pocket. -/
def HeldTurn (I : AnnularCut) (B C : Curve) (D : Chamber) (τ : ℂ → ℝ) : Prop :=
  ChartTurn I B C D τ ∨ (¬ SideReached I B C D ∧ PocketTurn I D τ)

/-- `m` is the held mean of the path `A` in the cut `I`; `second` says that the moving path is the second one. -/
def IsHeldMean (p : PairParameters) (I : AnnularCut) (A : Curve) (second : Bool) (m : ℂ → ℝ) : Prop :=
  (∀ D ∈ I.disks A second, ∀ v : Word,
    ((Disjoint (closure D.U) I.oneEdge ∧ v = I.word p second A D) ∨
      ((closure D.U ∩ I.oneEdge).Nonempty ∧ I.terminalWord p second A D v ∧ TightWord v)) →
    ∀ τ : ℂ → ℝ, HeldTurn I (I.pieces A second).1 (I.pieces A second).2 D τ →
      ∀ ζ ∈ QuantumZipper.H, ∀ w : ℂ, pt w = D.chart (pt ζ) →
        m (value (I.logPoint w)) = v.mean p.q ζ + chi p.q * τ ζ - (if second then p.d else 0) +
          AnnularCut.γ p * I.edgeExt w) ∧
  (second = false → ∀ right : Bool, ∀ D : Chamber, Pocket I A right D → ∀ τ : ℂ → ℝ, PocketTurn I D τ →
    ∀ ζ ∈ QuantumZipper.H, ∀ w : ℂ, pt w = D.chart (pt ζ) →
      m (value (I.logPoint w)) = (pocketWord p right).mean p.q ζ + chi p.q * τ ζ - pocketShift p right +
        AnnularCut.γ p * I.edgeExt w)

/-- `A` is the held member of an ordered crossing pair. Ordering of the lifts of `A` alone, or `A` being a simple
crossing, is not enough: a bubble of a lift against the base can then be a chamber with no outer edge (s1). -/
def HeldPath (I : AnnularCut) (A : Curve) (second : Bool) : Prop :=
  ∃ A' : Curve, I.ordered (if second then (A, A') else (A', A))

/-- A chamber at the outer edge has its turn from the side chart. -/
theorem chartTurn_terminal (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second)
    (D : Chamber) (hD : D ∈ I.disks A second) (hE : (closure D.U ∩ I.oneEdge).Nonempty) :
    ∃ τ, ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ := by
  sorry

theorem pocketTurn_exists (I : AnnularCut) (hI : I.marked) (A : Curve) (hA : HeldPath I A false)
    (right : Bool) (D : Chamber) (hD : Pocket I A right D) : ∃ τ, PocketTurn I D τ := by
  sorry

end IGBlueprint.E3
