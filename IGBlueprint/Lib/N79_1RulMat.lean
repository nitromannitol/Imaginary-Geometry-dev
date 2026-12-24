import IGBlueprint.Lib.N79_1RulCht
import IGBlueprint.Lib.N78_EdgeAngle
import IGBlueprint.Lib.N79_1PosTubEdg
import IGBlueprint.Lib.N79_1CrossMeas
import IGBlueprint.Lib.N53_2FinTra
import IGBlueprint.Lib.N63_6FinPre

/-!
# Node 79.1, step 1b: `ReceiveStep` and `MatchStep`

The receivers are cut out of the edge by open sets. A pair which crosses and whose moving line stays in the last disk from its entrance
on has its first match there: near its end the line is off the held pieces, hence inside the open disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul

open IGBlueprint

theorem isClosed_pole : IsClosed ({pole} : Set Sph) := isClosed_singleton

/-- The receivers are Borel sets. -/
theorem receiveStep : ReceiveStep := fun I hI s => by
  obtain ⟨O, hO, h⟩ := AnnularCut.receive_relOpen I hI s
  have h1 : I.oneEdge = edge' I \ {pole} := by
    ext z
    refine ⟨fun hz => ⟨mem_insert_of_mem _ hz, ?_⟩, fun hz => hz.1.resolve_left hz.2⟩
    rintro rfl
    obtain ⟨w, -, hw⟩ := hz
    exact OnePoint.coe_ne_infty w hw
  rw [h, h1]
  exact hO.measurableSet.inter ((isClosed_edge' I).measurableSet.diff isClosed_pole.measurableSet)

/-- A line piece on the left edge does not meet the outer edge. -/
theorem left_off_edge {I : AnnularCut} (hm : 0 < I.modulus) (x : ℝ) : pt (x * Complex.I) ∉ I.oneEdge := by
  rintro ⟨w, hw, h⟩
  have h1 : w = x * Complex.I := OnePoint.coe_injective h
  have h2 : w.re = I.modulus := hw
  rw [h1] at h2
  simp at h2
  exact hm.ne h2

/-- A point of an open set which is in the closure of a component of it is in the component. -/
theorem mem_comp {O U : Set Sph} (hU : IsComp O U) {x : Sph} (hx : x ∈ O) (hc : x ∈ closure U) : x ∈ U := by
  obtain ⟨z, hz, rfl⟩ := hU
  have h1 : IsPreconnected (insert x (connectedComponentIn O z)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hc subset_closure)
  exact h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hz))
    (insert_subset hx (connectedComponentIn_subset _ _)) (mem_insert _ _)

/-! ### The traces of the held pieces -/

theorem cont_atInf (g : ℂ ≃ₜ ℂ) : Continuous (atInfinity g) := g.onePointCongr.continuous

/-- Multiplication by `I`. -/
def timesI : ℂ ≃ₜ ℂ := Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero

theorem cont_timesI : Continuous (atInfinity fun z => z * Complex.I) := cont_atInf timesI

theorem cont_deck (j : ℤ) : Continuous (atInfinity (deck j)) := cont_atInf (Homeomorph.addRight (fullTurn * j * Complex.I))

theorem line_spec (x y : ℝ) : ((linePiece x y).map (atInfinity fun z => z * Complex.I)).start = pt (x * Complex.I) ∧
    ((linePiece x y).map (atInfinity fun z => z * Complex.I)).finish = pt (y * Complex.I) ∧
    ((linePiece x y).map (atInfinity fun z => z * Complex.I)).trace ⊆ range fun t : ℝ => pt (t * Complex.I) := by
  have hc : ContinuousOn (fun t : ℝ => realPt (x + t * (y - x))) (Icc 0 1) := by
    have : Continuous fun t : ℝ => realPt (x + t * (y - x)) :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
    exact this.continuousOn
  obtain ⟨φ, h⟩ := N62_7Fin.exists_clocked hc
  have hg : ContinuousOn (atInfinity fun z => z * Complex.I) (linePiece x y).trace := cont_timesI.continuousOn
  have h1 : (linePiece x y).start = realPt x := by
    refine h.start.trans ?_
    show realPt (x + 0 * (y - x)) = _; rw [zero_mul, add_zero]
  have h2 : (linePiece x y).finish = realPt y := by
    refine h.finish.trans ?_
    show realPt (x + 1 * (y - x)) = _; rw [one_mul, add_sub_cancel]
  refine ⟨?_, ?_, ?_⟩
  · rw [N53_2Fin.start_map_on hg, h1]; rfl
  · rw [N63_6Fin.finish_mapK hg, h2]; rfl
  · rw [N61_3Fin.map_trace hg]
    rintro _ ⟨z, hz, rfl⟩
    rw [show (linePiece x y).trace = _ from h.trace] at hz
    obtain ⟨t, -, rfl⟩ := hz
    exact ⟨_, rfl⟩

theorem shift_trace (A : Curve) (j : ℤ) : (AnnularCut.liftShift A j).trace = atInfinity (deck j) '' A.trace :=
  N61_3Fin.map_trace (cont_deck j).continuousOn

end IGBlueprint.Lib.N79_1Rul
