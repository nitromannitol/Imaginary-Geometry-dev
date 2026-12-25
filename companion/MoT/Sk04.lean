import MoT.S04L4

/-!
# The of Section 4, part 1: levels, tails, insertions, Bessel facts (rows 4.L4, 4.L5, 4.L6, 4.B2, 4.B3, 4.B4)

Statements only. `type_of% @Anc.x` means: word for word the statement of the numbered statement `x`; then the join is immediate. Rows which are proved
(4.L1, 4.L2, 4.L3, 4.L5a, 4.B1, 4.C0, 4.S5) are not repeated. The join is `Sk04Join.lean`, the table.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk04

/-! ## 4.L4: charts of wedge and cone -/

/-- **4.L4a, any level.** Text 06-levels 104-122 L4 (a). The first-hit chart, seen from its first hit of any real level `a`, with `a`
subtracted, has the same law, together with the lateral field. -/
theorem n4_L4a : ∀ {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : MoT.Anc.Lat U G v) {d : ℝ} (hd : 0 ≤ d) (a : ℝ),
    (∀ᵐ p ∂fieldSample U G, {x | firstHit v d p.1 x = a}.Nonempty ∧ BddBelow {x | firstHit v d p.1 x = a}) ∧
    HasLawOn (fieldSample U G) (fun p => MoT.Anc.seenFrom (firstHit v d p.1) p.2 (MoT.Anc.firstTime (firstHit v d p.1) a) a)
      ((fieldSample U G).map fun p => (MoT.Anc.toR (firstHit v d p.1), p.2)) := @S04L4.level

/-- **4.L4b, the last-zero chart**, `d > 0`. Text 06-levels 124-137 L4 (b). -/
theorem n4_L4b : ∀ {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : MoT.Anc.Lat U G v) {d : ℝ} (hd : 0 < d),
    (∀ᵐ p ∂fieldSample U G, {x | firstHit v d p.1 x = 0}.Nonempty ∧ BddAbove {x | firstHit v d p.1 x = 0}) ∧
    HasLawOn (fieldSample U G) (fun p => MoT.Anc.seenFrom (firstHit v d p.1) p.2 (MoT.Anc.lastTime (firstHit v d p.1) 0) 0)
      ((fieldSample U G).map fun p => (MoT.Anc.toR (MoT.Anc.lastZero v d p.1), p.2)) := @S04L4.last_zero

/-- **4.L4c, the last-zero chart as a pinned free field with an insertion.** Text 06-levels 128-137 and 23-clock (`eq:gammaambient`)
L4 (c), (d) and L6, last clause. -/
theorem n4_L4c : ∀ (γ : ℝ) {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : MoT.Anc.Lat U G v) {K : ℂ → ℂ → ℝ} {σ : Measure ℂ}
    (hK : (U = ⊤ ∧ K = S03F1.kerC ∧ σ = S03F1.circ) ∨ (U = hWin ∧ K = S03F1.kerH ∧ σ = S03F1.semi)) {α : ℝ} (hα : α < Q γ),
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (H : Ω → Fld U) (F : Ω → ℂ → ℝ),
      HasLawOn P H (gaussField U (S03F1.pinKer K σ)) ∧
      (∀ ω, Continuous (F ω) ∧ (∀ z, F ω z = F ω ‖z‖) ∧ ∀ z, ‖z‖ ≤ 1 → F ω z = 0) ∧
      HasLawOn P (fun ω => H ω + regular U fun z => -α * Real.log ‖z‖ + F ω z)
        ((fieldSample U G).map fun p => radField γ (MoT.Anc.lastZero v (Q γ - α) p.1) p.2) := @S04L4.ambient

/-- **4.L4d, the change of chart written out** (a missing piece, used by the glue 4.S2, by 5.M4, 9b2 and 17.N17.5). Almost surely, for ALL `T`, `a` at once: the
field with radial process `X` and lateral part `Y`, less the constant `a`, in the chart `z ↦ e^T z` is the field with radial process `X(T + ·) - a` and
lateral part `Y(e^T ·)`. The second part is the measurability of `(X, Y) ↦ radField γ X Y` for the law of the first-hit chart; without it
`HasLawOn` cannot be carried from the pair to the field. In the plane both parts need that `X` grows at most linearly at `-∞`, so that the radial
function is locally integrable at `0`. -/
theorem n4_L4d (γ : ℝ) {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : Anc.Lat U G v) {d : ℝ} (hd : 0 ≤ d) :
    (∀ᵐ p ∂fieldSample U G, Continuous (firstHit v d p.1) ∧ ∀ T a : ℝ,
      chg γ U (mulChart (Real.exp T)) (shift (radField γ (firstHit v d p.1) p.2) (-a)) =
        radField γ (Anc.seenFrom (firstHit v d p.1) p.2 T a).1 (Anc.seenFrom (firstHit v d p.1) p.2 T a).2) ∧
    AEMeasurable (fun q : C(ℝ, ℝ) × Fld U => radField γ q.1 q.2)
      ((fieldSample U G).map fun p => (Anc.toR (firstHit v d p.1), p.2)) :=
  ⟨S04L4.chart γ hv hd, S04L4.aemeasurable_radField γ hv hd⟩

end MoT.Sk04
