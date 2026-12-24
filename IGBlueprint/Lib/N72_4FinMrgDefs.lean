import IGBlueprint.Lib.N72_4FinTp2
import IGBlueprint.Lib.N6_3Nest

/-!
# Node 72.4: the statement `Merge`

`Merge` replaces the open steps `LandEnd`, `GateEndStep`, `GateAeStep`, `TrapStep`. A list `z` of points of the real line and a full set `T` of samples are fixed
first. Then almost surely: at each contact `x` of a wall `A` with a positive gap, all probes from points `z i` which are right of `x`, near `x` and off the wall
meet the wall for the first time before the contact, off the real line, and then run along the wall until after the contact, all in a small disc at `x`.

A probe is a sample `(C, G)` of the flat word `adjacent h (-2-h)`, `h = gap/λ - 2`, whose field in the half disc of radius `rad (z i)` is the field `dfl` of the
collision disk near `z i`; the chart is the translation by `z i`. The field is moved by `period`, one full turn (12-23): the boundary height of `dfl` near `x` is
`lam - gap - period` (`dfl_height`, `hgt_gap`), and the height of the flat word is `lam - gap`. `rg_turn` (`N72_4FinMrgTur`) leads back to `dfl`.

What follows (`n72_4_of_merge`; none of the three needs 27.4 or `SeenStep`):
* `LandEnd`: take the rationals for `z` and for `T` the samples of flat words with no landing in one of the null sets `N - z i`. If `(a, t)` is an excursion of the
  wall, the points right of `x` and near `x` are off the wall (`anti`), so one probe is on the wall at the time `t` and lands at `x - z i`.
* `OrdStep`: the same probe, and in `T`: for each rational time `q` in an excursion of `C` the restart at `q` and the restart at the next landing are in `T₀`.
  The chart is the inverse of the map of the past of the probe, moved by `z i`.
* `ProbeStep`: an excursion `(a, b)` of the wall near `t`; each `z i` below it is off the wall, so its probe meets the wall first at a time `v` in `(a, b)` (the probe
  before `v` stays below the arc). The graph from `b` is the restart of the probe at the landing `b`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Rec)

/-- Half the distance to the next integer: the wall sees no change of the boundary values in the half disc of this radius. -/
def rad (z : ℝ) : ℝ := min (Int.fract z) (1 - Int.fract z) / 2

/-- **A probe from the real point `z`**: a sample of the flat word with the field `f` near `z`, in the chart `y ↦ y + z`. -/
structure Probe (k h : ℝ) (T : TestFamily) (z R : ℝ) (f : Fld (hb z R)) (C : Curve) (G : HField) : Prop where
  ready : (Word.adjacent h (-2-h)).ready
  mem : (Word.adjacent h (-2-h), C, G) ∈ T
  graph : C = jointGraph ((k, Word.adjacent h (-2-h)), G)
  field : restrictField (N6_3Nest.semiCap R).inside G = coordField (N6_3Nest.semiCap R).inside (fun y => y + (z : ℂ)) (fun _ => 0) (chi k) f

/-- **The curve `D` meets `A` for the first time before `t`, off the real line, and runs along `A` until after `t`**, in the disc of radius `ε` at `x`. -/
def Joins (D A : Curve) (x ε t : ℝ) : Prop :=
  ∃ σ ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo 0 t, ∃ σ' ∈ Ioo σ 1, ∃ b ∈ Ioo t 1, D.run σ = A.run v ∧ D.run σ ∈ half ∧ (∀ r ∈ Ico 0 σ, D.run r ∉ A.trace) ∧
    D.part σ σ' = A.part v b ∧ (D.part 0 σ').trace ⊆ pt '' Metric.ball (x : ℂ) ε

/-- **The probes near a contact join the wall.** -/
def Merge : Prop := ∀ p, Fit p → ∀ w, ∀ z : ℕ → ℝ, ∀ T, Full (dual p.K) T → ∀ᵐ u ∂one p w, ∀ d, Fut p u d →
  ∀ s j t, 1 ≤ j → 0 < gap p s j → t ∈ d.trueVisits s j → ∀ ε > 0, ∃ δ > 0, ∀ i, z i ∈ Ioo (d.reading s t) (d.reading s t + δ) →
    realPt (z i) ∉ (d.walls s).trace → ∃ C G,
      Probe (dual p.K) (gap p s j / lam (dual p.K) - 2) T (z i) (rad (z i)) (shift (dfl p (u.1.W 0) u.2 s _) (period (dual p.K))) C G ∧
        Joins (C.map (translate (z i))) (d.walls s) (d.reading s t) ε t

/-- **72.4 from `Merge`** and the inputs of 72.3, if the three steps follow from `Merge`. -/
theorem n72_4_of_merge (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
    (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
    (u1 : Merge → LandEnd) (u2 : Merge → GeoStep → OrdStep) (u3 : Merge → GeoStep → ProbeStep) (hM : Merge) : Statement := by
  have h72 := N72_2Fin.n72_2_of h42
  have hu := N72_3Fin.used_of h72
  have hold := N72_3Fin.oldStep_of (N72_3Fin.soundStep_of hu) (N72_3Fin.denseStep_of h72 hu) (N72_3Fin.bandStep_of hu N72_3Fin.lapStep) N72_3Fin.nullStep
  have hG := geoStep_of (gapUp (N72_3Fin.Roo.stripLaw_of (N72_3Fin.Roo.highLaw_of hs h2 h25 h35 h42 h46) (N72_3Fin.Roo.lowLaw_of hs h2 h3 h4 h35)))
  exact statement_of_steps (N72_3Fin.Rec4.rooted hu hold (N72_3Fin.Roo.rootStep_of hs h2 h3 h4 h25 h35 h42 h46 N72_3Fin.Cfg.cfgStep)) (fibStep hu) hG
    (landStep_of (u1 hM)) (u2 hM hG) (u3 hM hG)

end IGBlueprint.Lib.N72_4Fin
