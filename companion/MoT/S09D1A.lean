import MoT.S09D2J
import MoT.S05M4C
import MoT.S05M4D

/-!
# Piece 9d1, part A: the area-one chart of the slit plane for one sample

`Core γ a f`: the plane field `f` obeys the rules of the area off `0`; its area is finite on balls, infinite in total, positive on open sets, zero on the
inward ray and on the vertical sections of one strip chart of the slit plane.
* `core_shift`: then the same holds for `f + t`, each constant `t`.
* `chart_dl`: two strip charts of the slit plane, read on `ℍ`, differ by a dilation.
* `core_root`: in each chart the area of the half-disk takes the value one at exactly one radius; `core_unit`: the area-one chart does not depend on
  the strip chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09D1

open Anc Anc6 Anc7 Anc8 Sk09 S08G S09D2 S05M4

variable {γ : ℝ}

/-- What the reading of the slit plane of the ray `a` needs of the plane field `f`. -/
structure Core (γ : ℝ) (a : PlaneRay) (f : PlaneField) : Prop where
  good : Sk03.AreaGood γ (restrictField deletedPlane f)
  fin : ∀ r : ℝ, planeArea γ f (Metric.ball 0 r) < ⊤
  top : planeArea γ f univ = ⊤
  trace : planeArea γ f (Sk08.inTrace a) = 0
  pos : ∀ B ⊆ points deletedPlane, IsOpen B → B.Nonempty → 0 < planeArea γ f B
  thin : Thin γ f a

/-- What the reading needs of the ray: no collisions, and the strip charts are bounded on the left parts. -/
def Tame (a : PlaneRay) : Prop :=
  Free a ∧ ∀ ψ, SlitChart a ψ → ∀ x : ℝ, Bornology.IsBounded (ψ '' {z ∈ S | z.re ≤ x})

theorem core_shift (hγ : γ ∈ Ioo 0 2) {a : PlaneRay} {f : PlaneField} (C : Core γ a f) (t : ℝ) : Core γ a (shift f t) := by
  obtain ⟨h1, h2⟩ := good_const hγ C.good t
  have h0 : ENNReal.ofReal (Real.exp (γ * t)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  refine ⟨h1, fun r => ?_, ?_, ?_, fun B hB ho hne => ?_, ?_⟩
  · rw [h2]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (C.fin r)
  · rw [h2, C.top, ENNReal.mul_top h0]
  · rw [h2, C.trace, mul_zero]
  · rw [h2]; exact ENNReal.mul_pos h0 (C.pos B hB ho hne).ne'
  · obtain ⟨ψ, c, h⟩ := C.thin
    exact ⟨ψ, c, fun x => by rw [h2, h x, mul_zero]⟩

/-- The field of the slit plane in the strip chart `ψ`, read on `ℍ`. -/
abbrev readIn (γ : ℝ) (ψ : ℂ → ℂ) (f : PlaneField) : HField := ofStrip γ (chg γ quantumStrip ψ f)

/-- **Two strip charts differ by a dilation** of the half-plane. -/
theorem chart_dl {a : PlaneRay} (h : Free a) {ψ ψ' : ℂ → ℂ} (c : SlitChart a ψ) (c' : SlitChart a ψ') :
    ∃ s : ℝ, 0 < s ∧ ∀ f : PlaneField, readIn γ ψ' f = dl γ s (readIn γ ψ f) := by
  obtain ⟨d, hd⟩ := chart_unique h c c'
  have hs := Real.exp_pos d
  refine ⟨Real.exp d, hs, fun f => ?_⟩
  have ht : Conf (onHalf ψ) hWin ⊤ := ⟨(conf_half c).diff, (conf_half c).inj, fun _ _ => trivial⟩
  unfold readIn dl
  rw [field_half c, field_half c', chg_comp γ ht (conf_mul_half hs)]
  refine S03S2.chg_congr' γ (fun z hz => ?_) f
  show ψ' (Complex.log z) = ψ (Complex.log (((Real.exp d : ℝ) : ℂ) * z))
  rw [hd _ (Sk08.conf_log.maps hz), Complex.log_ofReal_mul hs (S03S2.half_nz hz), Real.log_exp, add_comm]

/-- The area of the half-disk of radius `x` in the chart `ψ`. -/
theorem read_good (hγ : γ ∈ Ioo 0 2) {a : PlaneRay} {f : PlaneField} (C : Core γ a f) {ψ : ℂ → ℂ} (c : SlitChart a ψ) :
    Sk03.AreaGood γ (readIn γ ψ f) := by
  have h := (S03A4.area_chart hγ C.good (conf_half c)).1
  rw [S03S2.chg_rest γ (conf_half c) le_top] at h
  unfold readIn
  rw [field_half c]; exact h

/-- **The area-one radius exists and is unique**, in each chart. -/
theorem core_root (hγ : γ ∈ Ioo 0 2) {a : PlaneRay} (T : Tame a) {f : PlaneField} (C : Core γ a f) {ψ : ℂ → ℂ} (c : SlitChart a ψ) :
    ∃ x, IsRoot (Gauge.area.size γ univ (readIn γ ψ f)) 1 x := by
  obtain ⟨ψ₀, c₀, h0⟩ := C.thin
  have G := (grows_slit hγ C.good c₀ (T.2 _ c₀) C.fin C.top C.trace C.pos h0).grows_ball
  obtain ⟨x, hx⟩ := root_grows G one_pos ENNReal.one_lt_top
  obtain ⟨s, hs, e⟩ := chart_dl (γ := γ) T.1 c₀ c
  refine ⟨x / s, ?_⟩
  rw [e f]
  refine hx.dil hs fun r _ => ?_
  rw [size_area]
  exact ((half_dil hγ (read_good hγ C c₀) hs).1 r).trans (by unfold readIn; rw [field_half c₀])

/-- The area-one chart is the chart at the radius. -/
theorem unit_dl {h : HField} {x : ℝ} (hx : IsRoot (Gauge.area.size γ univ h) 1 x) : unitChart γ .area h = dl γ x h := by
  unfold unitChart
  rw [scaleOf_eq hx, rescale_eq]; rfl

/-- **The area-one chart does not depend on the strip chart.** -/
theorem core_unit (hγ : γ ∈ Ioo 0 2) {a : PlaneRay} (T : Tame a) {f : PlaneField} (C : Core γ a f) {ψ ψ' : ℂ → ℂ} (c : SlitChart a ψ)
    (c' : SlitChart a ψ') : unitChart γ .area (readIn γ ψ' f) = unitChart γ .area (readIn γ ψ f) := by
  obtain ⟨x, hx⟩ := core_root hγ T C c
  obtain ⟨s, hs, e⟩ := chart_dl (γ := γ) T.1 c c'
  have hx' : IsRoot (Gauge.area.size γ univ (dl γ s (readIn γ ψ f))) 1 (x / s) := hx.dil hs fun r _ => by
    rw [size_area, size_area]; exact (half_dil hγ (read_good hγ C c) hs).1 r
  rw [e f, unit_dl hx', unit_dl hx, dl_dl (div_pos hx.pos hs) hs, mul_div_cancel₀ x hs.ne']

/-- The area-one chart is a chart of the same bead. -/
theorem core_bead (hγ : γ ∈ Ioo 0 2) {a : PlaneRay} (T : Tame a) {f : PlaneField} (C : Core γ a f) {ψ : ℂ → ℂ} (c : SlitChart a ψ) :
    Bead.of γ (unitChart γ .area (readIn γ ψ f)) = Bead.of γ (readIn γ ψ f) := by
  obtain ⟨x, hx⟩ := core_root hγ T C c
  exact ((of_eq_iff _ _).2 ⟨x, hx.pos, unit_dl hx⟩).symm

end MoT.S09D1
