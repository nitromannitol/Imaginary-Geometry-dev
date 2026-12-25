import MoT.S04L4H
import MoT.S04L4J

/-!
# Node L4: the charts of wedge and cone (text §4.1, 06-levels lines 96 to 137)

The radial path in the first-hit chart is `firstHit v d` (text `eq:firstgauge`), in the last-zero chart `Anc.lastZero v d`; `v = 2` for the
half-plane, `v = 1` for the plane. `level`, `last_zero`, `ambient` are word for word the numbered statements `anc_4_text_level`, `anc_4_text_lastZero`,
`anc_4_text_ambient`. The table (4.4) of the weights is `Anc.wedgeDrift_alpha`, `Anc.coneDrift_alpha`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04L4

open Anc

variable {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ}

/-- **L4 (a), any level**, `d ≥ 0`: the first-hit chart, seen from its first hit of the real level `a`, with `a` subtracted, has the same law,
together with the lateral field. -/
theorem level (hv : Lat U G v) {d : ℝ} (hd : 0 ≤ d) (a : ℝ) :
    (∀ᵐ p ∂fieldSample U G, {x | firstHit v d p.1 x = a}.Nonempty ∧ BddBelow {x | firstHit v d p.1 x = a}) ∧
    HasLawOn (fieldSample U G) (fun p => seenFrom (firstHit v d p.1) p.2 (firstTime (firstHit v d p.1) a) a)
      ((fieldSample U G).map fun p => (toR (firstHit v d p.1), p.2)) :=
  level_aux hv hd a

/-- **L4 (b), the last-zero chart**, `d > 0`: it is the first-hit chart seen from its last zero. -/
theorem last_zero (hv : Lat U G v) {d : ℝ} (hd : 0 < d) :
    (∀ᵐ p ∂fieldSample U G, {x | firstHit v d p.1 x = 0}.Nonempty ∧ BddAbove {x | firstHit v d p.1 x = 0}) ∧
    HasLawOn (fieldSample U G) (fun p => seenFrom (firstHit v d p.1) p.2 (lastTime (firstHit v d p.1) 0) 0)
      ((fieldSample U G).map fun p => (toR (Anc.lastZero v d p.1), p.2)) :=
  last_zero_aux hv hd

/-- **L4 (c), the last-zero chart as a pinned free field with an insertion**, `d = Q - α > 0`. -/
theorem ambient (γ : ℝ) {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : Lat U G v) {K : ℂ → ℂ → ℝ} {σ : Measure ℂ}
    (hK : (U = ⊤ ∧ K = S03F1.kerC ∧ σ = S03F1.circ) ∨ (U = hWin ∧ K = S03F1.kerH ∧ σ = S03F1.semi)) {α : ℝ} (hα : α < Q γ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (H : Ω → Fld U) (F : Ω → ℂ → ℝ),
      HasLawOn P H (gaussField U (S03F1.pinKer K σ)) ∧
      (∀ ω, Continuous (F ω) ∧ (∀ z, F ω z = F ω ‖z‖) ∧ ∀ z, ‖z‖ ≤ 1 → F ω z = 0) ∧
      HasLawOn P (fun ω => H ω + regular U fun z => -α * Real.log ‖z‖ + F ω z)
        ((fieldSample U G).map fun p => radField γ (Anc.lastZero v (Q γ - α) p.1) p.2) :=
  ambient_full γ hv hK α

/-- **The change of chart written out.** Almost surely, for all `T`, `a` at once: the field with radial process `X` and lateral part `Y`, less
the constant `a`, in the chart `z ↦ e^T z`, is the field with radial process `X(T + ·) - a` and lateral part `Y(e^T ·)`. -/
theorem chart (γ : ℝ) {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : Lat U G v) {d : ℝ} (hd : 0 ≤ d) :
    ∀ᵐ p ∂fieldSample U G, Continuous (firstHit v d p.1) ∧ ∀ T a : ℝ,
      chg γ U (mulChart (Real.exp T)) (shift (radField γ (firstHit v d p.1) p.2) (-a)) =
        radField γ (seenFrom (firstHit v d p.1) p.2 T a).1 (seenFrom (firstHit v d p.1) p.2 T a).2 :=
  chart_aux γ hv d

/-- The field is a measurable function of its radial and lateral part, for the law of the first-hit chart. -/
theorem aemeasurable_radField (γ : ℝ) {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : Lat U G v) {d : ℝ} (hd : 0 ≤ d) :
    AEMeasurable (fun q : C(ℝ, ℝ) × Fld U => radField γ q.1 q.2)
      ((fieldSample U G).map fun p => (toR (firstHit v d p.1), p.2)) :=
  aemeasurable_radField_aux γ hv d

/-! ## The surfaces -/

/-- **Adding a constant to the field keeps the law of the thick wedge**, critical weight included. -/
theorem thick_shift {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W) (c : ℝ) :
    HasLawOn (thickField γ W) (fun h => Bead.of γ (shift h c)) ((thickField γ W).map (Bead.of γ)) :=
  thick_shift_aux hγ hW c

/-- **Adding a constant to the field keeps the law of the cone** (`GEN.cone_shift` of `SrfOpen`). -/
theorem cone_shift {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (c : ℝ) :
    HasLawOn (coneField γ W) (fun h => DSphere.mk γ (shift h c, (Fin.elim0 : Fin 0 → Curve))) (cone γ W) :=
  cone_shift_aux hγ hW c

/-- **The two charts of a thick wedge**, `W > k/2`, are the same surface in law. -/
theorem thick_lastZero {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 < W) :
    HasLawOn (fieldSample hWin latH) (fun p => Bead.of γ (radField γ (Anc.lastZero 2 (wedgeDrift γ W) p.1) p.2))
      ((thickField γ W).map (Bead.of γ)) :=
  thick_lastZero_aux hγ hW

/-- **The two charts of a cone** are the same surface in law. -/
theorem cone_lastZero {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    HasLawOn (fieldSample ⊤ latC)
      (fun p => DSphere.mk γ (radField γ (Anc.lastZero 1 (coneDrift γ W) p.1) p.2, (Fin.elim0 : Fin 0 → Curve))) (cone γ W) :=
  cone_lastZero_aux hγ hW

end MoT.S04L4
