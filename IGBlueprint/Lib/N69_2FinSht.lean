import IGBlueprint.Lib.N69_2FinCal

/-!
# Node 69.2: the step of the sheets

`sheet_good`: the geometry, the word, the field and the calibration of each copy, for any arrival with a regular slit whose heights are in the window.
`sheetStep : SheetStep` is the case of the lower arrival.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib

variable {a : Arrival} {i : ℕ} {Ψ : SphereMap} {u : ℂ} {S : Curve} {l : ℝ} {K : ℝ} {g : HField}

/-- **One copy.** -/
theorem sheet_good (hK : narrow K) (hk : a.k = dual K) (hθ : a.θ = Side.right.θ) (hh : a.h = centeredOut (dual K) g) (hb : a.b.valid)
    (hc : ∀ y ∉ a.b.changes, a.b.value y + a.θ * chi a.k ∈ Ioo (-lam a.k - period a.k / 2) (lam a.k)) (hS : StemGood u a S l)
    (hU : Unfold u a S l Ψ) (hi : i ≤ a.index.natAbs) :
    SheetGood K u g a (lapV a l i) (cpy K a l Ψ (argV a i) i) ∧ (cpy K a l Ψ (argV a i) i).field K u g = fldV a i := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hz := hS.slit
  have hg : gapV a i ≠ 0 := gap_ne hz.mid
  exact ⟨⟨cht_strip hg hU, region_sub hU, region_inj hz hU, argV_lift hz hg hU, region_laps hU, wrd_legal hK hk hθ hz hb hi hg hc,
    cpy_cal hK0 hk hh hz hb hS.lap hi hg hU⟩, fld_eq hK0 hk hh hz hg hU⟩

/-- **The geometry, the word, the field and the calibration of each copy.** -/
theorem sheetStep : SheetStep := fun K w u g S l Ψ hK hw _ hS hU i hi =>
  ⟨_, sheet_good hK rfl (by show Side.right.θ + π - π = _; ring) rfl (N47_2Fin.outerSteps_valid K w) (fun y hy => by
    have h := gen_br hK hw hy
    have e : (low K w u g).θ = Side.right.θ := by show Side.right.θ + π - π = _; ring
    rw [e]; exact h) hS hU hi⟩

end IGBlueprint.Lib.N69_2Fin
