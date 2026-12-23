import IGBlueprint.Lib.N46_1CodesMove
import IGBlueprint.Lib.N46_1DiskCodes
import IGBlueprint.Lib.N46_1PlaneArm
import IGBlueprint.Lib.N46_1SideExit
import IGBlueprint.Lib.N46_1CarriedFit

/-!
# 46.1, the piece `arms_carried`

The two regular arms from `e^u` are carried to the chart, where they are the two arms of a Jordan disk about the
chart point. The transport is read on line codes (`codes_move`, `plane_codes_arm`, `disk_codes`, `side_exit`).
`chart_arms_carried` has the words of `chart_arms`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint
open IGBlueprint.Lib.N43_1Fin (codeO Pair Basis)

/-- The two arms from `e^u`, carried to the chart, from the countable windows. -/
theorem arms_carried_of (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (W U : ℕ → Window × Window) (hW : Basis univ W) (hU : ∀ j, Pair H (U j) ∧ Complex.I ∈ points (U j).1)
    (hshape : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep))
    (hfit : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep → ∀ m,
      let l := stripLens p x.rep
      let z := chartPoint l u
      Pair (l.project '' H) (W m) → Complex.exp u ∈ points (W m).1 →
        ∃ j, closure (points (W m).2) ⊆ (lensMap l ∘ affH z) '' points (U j).1)
    (h19 : type_of% @IGBlueprint.n19_2) (h29 : type_of% @IGBlueprint.n29_12)
    (h27 : type_of% @IGBlueprint.n27_3) (h275 : type_of% @IGBlueprint.n27_5)
    (h432 : type_of% @IGBlueprint.n43_2) (h434 : type_of% @IGBlueprint.n43_4)
    (h44 : type_of% @IGBlueprint.n44_3)
    (h40 : type_of% @IGBlueprint.n40_4)
    (hc2 : Conditional (wpField p.r) (sectorWalls p ∘ sectorField p) (sectorField p) (highChordKernel K p)) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (chartChord K p x.rep).trace = closure half ∧ DiskArms K p u x.rep := by
  filter_upwards [disk_codes K p hK hp u U hU @chart_codes_arm h19 h29 h27 h275 h432 h434 h44 h40 hc2,
    plane_codes_arm K p hK hp u W hshape, codes_move K p hK hp u W U hU h40 hc2, hfit,
    side_exit_of K p hK hp u W hW hshape h29] with x hd h2 h1 hf hs hin
  obtain ⟨htr, hd⟩ := hd hin
  refine ⟨htr, fun z hz hzu => ?_⟩
  obtain ⟨rfl, L, R, hpic, hcode⟩ := hd z hz hzu
  have side : ∀ s : Side, ∃ T : ℝ, ChartSide ((stripLens p x.rep).chart ∘ exchange) p (sectorWalls p x.rep)
      (s.select (regularArms p x.rep u).1 (regularArms p x.rep u).2)
      (s.select (wallLines p (sectorWalls p x.rep)).1 (wallLines p (sectorWalls p x.rep)).2)
      (s.select L R) T := by
    intro s
    refine hs hin _ hz hzu L R hpic s fun m hm hw => ?_
    obtain ⟨T, hT, hin', hfr, hsub⟩ := h2 hin m hm hw s
    obtain ⟨j, hj⟩ := hf hin m hm hw
    refine ⟨T, hT, hin', hfr, hsub.trans <| (h1 hin m j hm hw hj s).trans (image_mono ?_)⟩
    cases s
    · exact (hcode j).1
    · exact (hcode j).2
  exact ⟨L, R, hpic, by simpa [Side.select] using side .left, by simpa [Side.select] using side .right⟩

/-- The two arms from the chart point bound a Jordan disk, and each is carried to its wall. -/
theorem chart_arms_carried (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) (u : ℂ)
    (hshape : ∀ᵐ x ∂wpField p.r, sectorShape K p (sectorWalls p x.rep))
    (h19 : type_of% @IGBlueprint.n19_2) (h29 : type_of% @IGBlueprint.n29_12)
    (h27 : type_of% @IGBlueprint.n27_3) (h275 : type_of% @IGBlueprint.n27_5)
    (h432 : type_of% @IGBlueprint.n43_2) (h434 : type_of% @IGBlueprint.n43_4)
    (h44 : type_of% @IGBlueprint.n44_3)
    (h40 : type_of% @IGBlueprint.n40_4)
    (hc2 : Conditional (wpField p.r) (sectorWalls p ∘ sectorField p) (sectorField p) (highChordKernel K p)) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (chartChord K p x.rep).trace = closure half ∧
      ∀ z ∈ H, ((stripLens p x.rep).chart ∘ exchange) (pt z) = packed u →
        ∃ L R : Curve, ∃ A : Region, ∃ T₁ T₂ : ℝ,
          L.start = pt z ∧ R.start = pt z ∧
          L.finish ∈ Side.left.physicalRay ∧ R.finish ∈ Side.right.physicalRay ∧
          L.trace ∩ R.trace = {pt z} ∧
          JordanDisk A ∧ A ⊆ half ∧
          frontier A = (linePiece (value L.finish).re (value R.finish).re).trace ∪ L.trace ∪ R.trace ∧
          ((chartChord K p x.rep).through {pt z}).trace = closure A ∧
          (∃! t, t ∈ (chartChord K p x.rep).times (pt z)) ∧
          ChartSide ((stripLens p x.rep).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 L T₁ ∧
          ChartSide ((stripLens p x.rep).chart ∘ exchange) p (sectorWalls p x.rep)
            (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2 R T₂ := by
  obtain ⟨W, U, hW, hU, hfit⟩ := families K p hK u hshape
  filter_upwards [arms_carried_of K p hK hp u W U hW hU hshape hfit h19 h29 h27 h275 h432 h434 h44 h40 hc2]
    with x hx hin
  obtain ⟨htr, hd⟩ := hx hin
  refine ⟨htr, fun z hz hF => ?_⟩
  obtain ⟨L, R, hP, ⟨T₁, h1⟩, ⟨T₂, h2⟩⟩ := hd z hz hF
  obtain ⟨A, s1, s2, f1, f2, -, -, hm, -, hJ, hsub, hfr, hth, ht⟩ := hP
  exact ⟨L, R, A, T₁, T₂, s1, s2, f1, f2, hm, hJ, hsub, hfr, hth, ht, h1, h2⟩

end IGBlueprint.Lib.N46_1
