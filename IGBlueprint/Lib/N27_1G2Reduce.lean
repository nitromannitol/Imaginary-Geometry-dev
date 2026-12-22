import IGBlueprint.Lib.N27_1CommonGraph
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N29_1PullScale

/-! Node 27.1 (board draft, igc-c2): **(G2-id) reduced to a chart identity and a term identity.**

(G2-id) asks that, at matching stops, the chordal restart input `restrictField N.middle
(a.active k h t)` equal the ray cap input `pullAdd N.middle (capChart …) (capTerm …) h_ray`.
Suppose the chordal field is the coordinate change of the ray field, `h = pullAdd hWin C B h_ray`
(the 24.3 coupling). Then the two inputs agree once two deterministic identities hold on
`N.middle`:

* the chart identity `C ∘ unzip t = capChart`;
* the term identity `B ∘ unzip t + χ Im logDerivFwd = capTerm`.

`input_eq_of_charts` proves this for abstract charts. It composes Lib
`N21_2.restrictField_pullAdd` and `N4_6FieldCompose.pullAdd_comp` and finishes with Lib
`N29_1.pullAdd_eqOn`. `active_input_eq` specialises it to `Stage.active`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace G2Reduce

/-- **Two pullbacks, restricted, are one pullback**, once the composed chart and the composed
term agree on the window with a given chart and term. -/
theorem input_eq_of_charts {U V : Window} (hVH : V ≤ hWin) {u C cap : ℂ → ℂ} {A B T : ℂ → ℝ}
    (hud : DifferentiableOn ℂ u (points hWin)) (hui : InjOn u (points hWin))
    (hum : MapsTo u (points hWin) (points hWin)) (hA : ContinuousOn A (points hWin))
    (hCd : DifferentiableOn ℂ C (points hWin)) (hCi : InjOn C (points hWin))
    (hCm : MapsTo C (points hWin) (points U)) (hB : ContinuousOn B (points hWin))
    (hchart : EqOn (C ∘ u) cap (points V)) (hterm : EqOn (fun z => B (u z) + A z) T (points V))
    (h : Fld U) :
    restrictField V (pullAdd hWin u A (pullAdd hWin C B h)) = pullAdd V cap T h := by
  have hV : points V ⊆ points hWin := SetLike.coe_subset_coe.2 hVH
  rw [N21_2.restrictField_pullAdd hVH hud hui hum hA,
    N4_6FieldCompose.pullAdd_comp hCd hCi hCm hB (hud.mono hV) (hui.mono hV)
      (fun z hz => hum (hV hz)) (hA.mono hV) h]
  exact N29_1.pullAdd_eqOn hchart hterm h

/-- **(G2-id) for the chordal restart field.** If the chordal field is the coordinate change
`pullAdd hWin C B h_ray` of the ray field, and the stage chart and term compose to the cap chart
and the cap term on `V`, then the restart input equals the cap input. -/
theorem active_input_eq {U V : Window} (hVH : V ≤ hWin) (a : Stage) (k : ℝ) (t : ℝ≥0)
    {C cap : ℂ → ℂ} {B T : ℂ → ℝ}
    (hud : DifferentiableOn ℂ (a.unzip t) (points hWin)) (hui : InjOn (a.unzip t) (points hWin))
    (hum : MapsTo (a.unzip t) (points hWin) (points hWin))
    (hA : ContinuousOn (fun z => chi k *
      (QuantumZipper.logDerivFwd a.toDrive.realDriver t (a.unzip t z)).im) (points hWin))
    (hCd : DifferentiableOn ℂ C (points hWin)) (hCi : InjOn C (points hWin))
    (hCm : MapsTo C (points hWin) (points U)) (hB : ContinuousOn B (points hWin))
    (hchart : EqOn (C ∘ a.unzip t) cap (points V))
    (hterm : EqOn (fun z => B (a.unzip t z) + chi k *
      (QuantumZipper.logDerivFwd a.toDrive.realDriver t (a.unzip t z)).im) T (points V))
    (hr : Fld U) :
    restrictField V (a.active k (pullAdd hWin C B hr) t) = pullAdd V cap T hr :=
  input_eq_of_charts hVH hud hui hum hA hCd hCi hCm hB hchart hterm hr

/-- **(G2-id) in the form of the 24.3 coupling.** 24.3 `pair` couples the fields by
`x.2.2 = c.write k x.1.2 = coordField c.V c.g c.a (chi k) x.1.2`. With the chordal window
`c.V = hWin`, the restart input of the written field is the cap input of the ray field, given the
chart and term identities on `V`. -/
theorem active_coord_input_eq {U V : Window} (hVH : V ≤ hWin) (a : Stage) (k σ : ℝ) (t : ℝ≥0)
    {g cap : ℂ → ℂ} {ar T : ℂ → ℝ}
    (hud : DifferentiableOn ℂ (a.unzip t) (points hWin)) (hui : InjOn (a.unzip t) (points hWin))
    (hum : MapsTo (a.unzip t) (points hWin) (points hWin))
    (hA : ContinuousOn (fun z => chi k *
      (QuantumZipper.logDerivFwd a.toDrive.realDriver t (a.unzip t z)).im) (points hWin))
    (hgd : DifferentiableOn ℂ g (points hWin)) (hgi : InjOn g (points hWin))
    (hgm : MapsTo g (points hWin) (points U)) (har : ContinuousOn ar (points hWin))
    (hchart : EqOn (g ∘ a.unzip t) cap (points V))
    (hterm : EqOn (fun z => -σ * ar (a.unzip t z) + chi k *
      (QuantumZipper.logDerivFwd a.toDrive.realDriver t (a.unzip t z)).im) T (points V))
    (hr : Fld U) :
    restrictField V (a.active k (coordField hWin g ar σ hr) t) = pullAdd V cap T hr :=
  active_input_eq hVH a k t (B := fun z => -σ * ar z) hud hui hum hA hgd hgi hgm
    (continuousOn_const.mul har) hchart hterm hr

end G2Reduce

end IGBlueprint.Lib.N27_1
