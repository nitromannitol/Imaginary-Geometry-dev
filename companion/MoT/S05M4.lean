import MoT.S05M4D
import MoT.S05M4E
import MoT.S04L5
import MoT.S04C1
import MoT.Anc5Def

/-!
# 5.M4.

* `thick_gauge` (5.M4a): thick wedge, length of a bank or area one.
* `bead_gauge` (5.M4b): finite bead, half the area.
* `cone_gauge` (5.M4c): cone, area one; rotations stay.
* `soft_gauge` (5.M4d, in `S05M4B.lean`).

Statements of other prefixes used: 4.L5 (`S04L5.two_ends`), 4.C1b (`S04C1.tails`), 3.A5 (`S03A5.diffuse_support`), 3.A8 (`S03A8.sections_null`),
3.A4 (`S03A4.area_chart`, `edge_chart`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S05M4

open Anc

variable {γ : ℝ}

/-- The chart at the place `x`, reached through the chart `z ↦ s z`. -/
theorem half_two {s x : ℝ} (hs : 0 < s) (hx : 0 < x) (h : HField) :
    rescale γ (x / s) 0 (chg γ hWin (mulChart s) h) = rescale γ x 0 h := by
  rw [rescale_eq, rescale_eq, chg_mul_mul γ (conf_mul_half hs) (conf_mul_half (div_pos hx hs)), ← Complex.ofReal_mul,
    mul_div_cancel₀ x hs.ne']

/-- **5.M4a, thick wedge** (07-charts 112 to 116): each size (length on either bank, or area) is attained at exactly one distance from the opening;
the chart with size one is Borel and the same for all charts. -/
theorem thick_gauge {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (W : ℝ) (g : Anc.Gauge) (hW : γ ^ 2 / 2 ≤ W) :
    AEMeasurable (unitChart γ g) (thickField γ W) ∧ ∀ᵐ h ∂thickField γ W,
      (∀ m : ℝ, 0 < m → ∃! a : ℝ, 0 < a ∧ g.size γ univ h a = ENNReal.ofReal m) ∧
      ∀ s : ℝ, 0 < s → unitChart γ g (chg γ hWin (mulChart s) h) = unitChart γ g h := by
  have hr : ∀ᵐ h ∂thickField γ W, ∀ m : ℝ≥0∞, 0 < m → m < ⊤ → ∃ x, IsRoot (g.size γ univ h) m x := by
    filter_upwards [(S04L5.two_ends hγ).1 W hW] with h hh m h0 h1
    cases g with
    | area => simpa only [← size_area] using root_grows hh.1 h0 h1
    | len s => simpa only [← size_len] using root_grows (hh.2 s) h0 h1
  have h1 : ∀ᵐ h ∂thickField γ W, IsRoot (g.size γ univ h) 1 (scaleOf (g.size γ univ h) ⊤ 1) :=
    hr.mono fun h hh => isRoot_scaleOf (hh 1 one_pos ENNReal.one_lt_top)
  have hx := aemeasurable_root (fun a _ => measurable_size γ g a) measurable_const h1
  refine ⟨aemeasurable_dil γ (fun s hs => conf_mul_half hs) hx (h1.mono fun h hh => hh.pos), ?_⟩
  obtain ⟨c1, c2⟩ := (S03S2.fields hγ).2.2.2.2.2.1 W hW
  filter_upwards [hr, h1, ae_area hγ c1, ae_edge hγ c2] with h h2 h3 h4 h5
  refine ⟨fun m hm => ?_, fun s hs => ?_⟩
  · obtain ⟨x, hx⟩ := h2 (ENNReal.ofReal m) (ENNReal.ofReal_pos.2 hm) ENNReal.ofReal_lt_top
    exact hx.existsUnique
  · unfold unitChart
    rw [scaleOf_eq (h3.dil hs fun a _ => size_dil hγ h4 h5 g hs a), half_two hs h3.pos]

/-- **5.M4b, finite bead** (07-charts 116 to 120): half the area is attained at exactly one distance from the opening; the chart in which the half-disk
of radius one has half the area is Borel and the same for all charts. -/
theorem bead_gauge {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (c : ℝ) (hc : 0 < c) :
    AEMeasurable (halfChart γ) (beadMeasure γ c) ∧ ∀ᵐ h ∂beadMeasure γ c,
      (∃! a : ℝ, 0 < a ∧ Anc.Gauge.area.size γ univ h a = qArea γ h univ / 2) ∧ Gauged γ (halfChart γ h) ∧
      ∀ s : ℝ, 0 < s → halfChart γ (chg γ hWin (mulChart s) h) = halfChart γ h := by
  have hL := ((S03S2.fields hγ).2.2.2.2.2.2.1 c hc).1
  have hfin := ((S04C1.tails hγ).2.1 c hc).1
  have hG := ae_area hγ hL
  have h1 : ∀ᵐ h ∂beadMeasure γ c, IsRoot (Anc.Gauge.area.size γ univ h) (qArea γ h univ / 2) (halfScale γ h) := by
    filter_upwards [hG, hfin, (S03A5.diffuse_support hγ).1 hWin _ hL, (S03A8.sections_null hγ hWin _ hL).2 0] with h h2 h3 h4 h5
    refine isRoot_scaleOf ?_
    have := root_half h2.lim.1 h3.1 h3.2.1 h5 h4.2
    simpa only [← size_area] using this
  have hx := aemeasurable_root (fun a _ => measurable_size γ .area a) ((measurable_area γ hWin MeasurableSet.univ).div_const 2) h1
  refine ⟨aemeasurable_dil γ (fun s hs => conf_mul_half hs) hx (h1.mono fun h hh => hh.pos), ?_⟩
  filter_upwards [h1, hG, hfin] with h h3 h4 h5
  refine ⟨h3.existsUnique, ?_, fun s hs => ?_⟩
  · obtain ⟨e1, e2⟩ := half_dil hγ h4 h3.pos
    unfold Gauged halfChart
    rw [rescale_eq, e2, ite_eq_left h5.2.1, e1, mul_one, ← size_area]
    exact h3.eq
  · have e : halfScale γ (chg γ hWin (mulChart s) h) = halfScale γ h / s := by
      unfold halfScale
      rw [(half_dil hγ h4 hs).2]
      refine scaleOf_eq (h3.dil hs fun a _ => ?_)
      rw [size_area, size_area, (half_dil hγ h4 hs).1]
    unfold halfChart
    rw [e, half_two hs h3.pos]

/-- **5.M4c, cone** (07-charts 128 to 136): each area is attained at exactly one radius; the chart in which the unit disk has area one is Borel, the same
for all dilations, and a rotation of the field rotates it. -/
theorem cone_gauge {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (W : ℝ) (hW : 0 < W) :
    AEMeasurable (unitChartC γ) (coneField γ W) ∧ ∀ᵐ h ∂coneField γ W,
      (∀ m : ℝ, 0 < m → ∃! a : ℝ, 0 < a ∧ discSize γ univ h a = ENNReal.ofReal m) ∧
      ∀ s : ℂ, s ≠ 0 → unitChartC γ (chg γ ⊤ (mulChart s) h) = chg γ ⊤ (mulChart (s / ‖s‖)) (unitChartC γ h) := by
  have hr : ∀ᵐ h ∂coneField γ W, ∀ m : ℝ≥0∞, 0 < m → m < ⊤ → ∃ x, IsRoot (discSize γ univ h) m x := by
    filter_upwards [(S04L5.two_ends hγ).2 W hW] with h hh m h0 h1
    simpa only [← size_disc] using root_grows hh h0 h1
  have h1 : ∀ᵐ h ∂coneField γ W, IsRoot (discSize γ univ h) 1 (scaleOf (discSize γ univ h) ⊤ 1) :=
    hr.mono fun h hh => isRoot_scaleOf (hh 1 one_pos ENNReal.one_lt_top)
  have hx := aemeasurable_root (fun a _ => measurable_disc γ a) measurable_const h1
  have hc : ∀ {s : ℝ}, 0 < s → Conf (mulChart s) ⊤ ⊤ := fun hs => conf_mul_plane (Complex.ofReal_ne_zero.2 hs.ne')
  refine ⟨aemeasurable_dil γ (fun s hs => hc hs) hx (h1.mono fun h hh => hh.pos), ?_⟩
  filter_upwards [hr, h1, ae_cone hγ hW] with h h2 h3 h4
  refine ⟨fun m hm => ?_, fun s hs => ?_⟩
  · obtain ⟨x, hx⟩ := h2 (ENNReal.ofReal m) (ENNReal.ofReal_pos.2 hm) ENNReal.ofReal_lt_top
    exact hx.existsUnique
  · have hn : 0 < ‖s‖ := norm_pos_iff.2 hs
    have hn' : (‖s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
    unfold unitChartC
    rw [scaleOf_eq (h3.dil hn fun a _ => disc_dil hγ h4 hs a), rescale_eq, rescale_eq,
      chg_mul_mul γ (conf_mul_plane hs) (hc (div_pos h3.pos hn)), chg_mul_mul γ (hc h3.pos) (conf_mul_plane (div_ne_zero hs hn'))]
    congr 2
    push_cast
    ring

end MoT.S05M4
