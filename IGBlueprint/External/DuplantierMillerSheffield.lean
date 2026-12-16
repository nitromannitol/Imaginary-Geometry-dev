import IGBlueprint.S76Welding

/-!
# External results: Duplantier, Miller, Sheffield, *Liouville quantum gravity as a mating of trees*

Source: arXiv:1409.7055 (Astérisque 427, 2021), file `.runner/ref/papers/1409.7055.pdf`.

Correspondence of objects with the package (`IGBlueprint`):
* `γ ∈ (0, 2)`, `κ = γ²`, `Q = 2/γ + γ/2` is `quantumQ γ`.
* A quantum cone of weight `W` (Def. 4.10, p. 84, circle average embedding; `α = Q − W/(2γ)` by
  (1.5)) is a law `P` with `thinCone γ W P`. The cylinder `ℝ × [0, 2π]` is mapped to the plane by
  `cylinderChart z = exp(−re z + i im z)`, so the cone point is `0` and the far end is `∞` (`pole`).
  The axis process is `B_x − m x` for `x ≥ 0` and the drifted Brownian motion conditioned positive,
  `m = W/(2γ) = Q − α`, for `x < 0`, and the lateral part is independent.
* A whole-plane `SLE_κ(ρ)` from `0` to `∞`, with `ρ = W − 2` and the driving pair of (3.22), p. 59,
  is `Qη.map PlaneRay.path`, where `PlaneLaw (γ^2) (W-2) 0 Qη` (zero drift).
* A thin quantum wedge of weight `W ∈ (0, γ²/2)` (Def. 4.15, p. 82; Section 1.1.2) is the law
  `quantumWedge γ W` on `BeadSequence`. It is a Poisson point process of pairs (position, bead) with
  intensity `Leb|(0,∞) ⊗ N`. The positions order the beads from the first marked point. Each bead is
  embedded in the strip `stripArea = ℝ × (0, π)` with its marked points at `−∞` (entry) and `+∞`
  (exit). The additive coordinate is fixed by `smoothedMedian`, as in `diskHeightLaw`.
* "The quantum surface `(U, h|_U)` of a component `U`", embedded in the strip, is written out
  inline below. The strip map is a conformal bijection onto `U` that is continuous up to the two
  boundary lines. The field is `h ∘ φ + Q log |φ'|` on the strip, in the median normalization.
  `QuantumBead.resolve` is not used, for two reasons. Its `Extended … (pt '' stripArea) …` asks for
  continuity at `pole` within the closure, which joins the two ends. Its shore clause has both
  shores increasing in the curve time.
* The two boundary arcs of a bead are the lower line `ℝ` and the upper line `ℝ + πi`. Boundary
  length on the lower line is `B.length γ .left` with `B.upper .left` not set. On the upper line it
  is `B.length γ .right` with `B.upper .right` set, measured in the rotated coordinate
  `y ↦ πi − y`, so `Ici (−v)` is the part of the upper line from the entry up to `v + πi`.
* Conformal welding according to boundary length (§3.5, p. 64): the point of one boundary of `W` at
  quantum length `ℓ` from the first marked point and the point of the other boundary at length `ℓ`
  are the same point of the plane.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.External.DuplantierMillerSheffield

open IGBlueprint

/-- **DMS Proposition 7.15** (§7.4 "Zipping up a thin wedge"; txt line 7640; it restates part of
Theorem 6.16),
with the welding clause of **DMS Theorem 1.5** (p. 19, txt line 926) in the same range
`W ∈ (0, γ²/2)`.

Prop. 7.15: "Fix `W ∈ (0, γ²/2)`, suppose that `C = (C, h, 0, ∞)` is a quantum cone of weight `W`.
Suppose that `η` is a whole-plane `SLE_κ(W − 2)` process independent of `C` starting from `0`. Then
the beaded surface `(C \ η, h, 0, ∞)` is a quantum wedge of weight `W`."
Thm 1.5 (welding clause): "Moreover, the pair consisting of `C` and `η` … can be obtained by
conformally welding the left boundary of `W` with its right boundary according to `γ`-LQG boundary
length."

Correspondence (see the module docstring):
* `R = law(η) ⊗ law(C)`: independence. A sample is `x = (η, (axis, h))`.
* `D x` is the bead sequence of `C \ η`. Its law is `quantumWedge γ W` ("is a quantum wedge of
  weight `W`"). The beads are exactly the components of `Sph \ η`, each embedded as above.
* The positions in `D x` are the Poisson positions of the wedge. They are a measurable function of
  the ordered beads (counting beads of size at least `ε`, by the law of large numbers), so asking
  for them adds nothing to the paper's statement.
* The last clause is the welding by boundary length. Lengths are counted from the first marked
  point: all beads at earlier positions, then the part of this bead's arc from its entry.
* Not restated: "the pair is a.s. determined by `W`" (not used); the thick case `W ≥ γ²/2`
  (Prop. 7.7), since the package has no thick wedge in this form.
-/
theorem thin_cone_cut_welding (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ ^ 2 / 2))
    (Qη : Measure PlaneRay) (hQ : PlaneLaw (γ ^ 2) (W - 2) 0 Qη)
    (P : Measure ((ℝ → ℝ) × PlaneField)) (hP : thinCone γ W P) :
    let R := (Qη.map PlaneRay.path).prod P
    ∃ D : (Curve × (ℝ → ℝ) × PlaneField) → BeadSequence,
      AEMeasurable D R ∧ quantumWedge γ W (R.map D) ∧
      ∀ᵐ x ∂R,
        Function.Injective (fun n => (D x n).2.openDisk) ∧
        range (fun n => (D x n).2.openDisk) = componentsOf (univ \ x.1.trace) ∧
        (∀ n, IsUniformization (D x n).2.strip (pt '' stripArea) (D x n).2.openDisk ∧
          ContinuousOn (fun z => (D x n).2.strip (pt z)) (closure stripArea) ∧
          restrictField quantumStrip (D x n).2.field =
            pullAdd quantumStrip (localCoord (D x n).2.strip)
              (fun z => quantumQ γ * Real.log ‖deriv (localCoord (D x n).2.strip) z‖) x.2.2 ∧
          smoothedMedian (areaLimit γ (restrictField quantumStrip (D x n).2.field)) ∧
          ¬ (D x n).2.upper .left ∧ (D x n).2.upper .right ∧
          ∀ s, (D x n).2.interval s = univ) ∧
        ∀ (n k : ℕ) (u v : ℝ),
          (∑' m, if (D x m).1 < (D x n).1 then ((D x m).2.length γ .left) univ else 0) +
              ((D x n).2.length γ .left) (Iic u) =
            (∑' m, if (D x m).1 < (D x k).1 then ((D x m).2.length γ .right) univ else 0) +
              ((D x k).2.length γ .right) (Ici (-v)) →
          (D x n).2.strip (pt u) = (D x k).2.strip (pt (v + π * Complex.I)) := by
  sorry

end IGBlueprint.External.DuplantierMillerSheffield
