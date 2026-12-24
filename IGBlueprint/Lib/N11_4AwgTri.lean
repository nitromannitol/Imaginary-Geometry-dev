import IGBlueprint.Lib.N11_4AwgDef
import IGBlueprint.Lib.N11_4AwgCor
import IGBlueprint.Lib.N11_4RflPath
import IGBlueprint.Lib.N11_4AvgTgt
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N60_1FinScrDet

/-!
# Node 11.4, the arrival gates: the fixed sets of the picture

`slits J`: all points of the central arcs from the box; closed. `tri_exists`: up to the level `12L` no small disc of the picture (read towards the
end) meets both `slits J` and `P`, except over `offB J Z`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Awg

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
  IGBlueprint.Lib.N11_4Arw IGBlueprint.Lib.N11_4Awt IGBlueprint.Lib.N11_4Arb
open IGBlueprint.Lib.N11_4Wlk (Fit)
open IGBlueprint.Lib.N11_4Avg (turn_near turn_half)

variable {J : Junction} {P Z : Set Sph}

/-- The points of the central arcs which start at the box. -/
def slits (J : Junction) : Set Sph := {q | ∃ c ∈ {c ∈ J.midK J.i | c.start ∈ (J.A.mid J.i).B.v}, q ∈ c.trace}

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem slits_closed (hJ : Fit J) (hA : Arcs J) : IsClosed (slits J) := by
  have hv : IsClosed (J.A.mid J.i).B.v := N11_3Fin.v_closed hJ.vband.1
  have h1 : MeasurableSet {c : Curve | c.start ∈ (J.A.mid J.i).B.v} := (hv.preimage N4_3Start.continuous_start).measurableSet
  refine N11_4Rfl.isClosed_traces ⟨hA.compact.1.inter h1, fun f hf => ?_⟩
  obtain ⟨c, hc, u, hu, hl⟩ := hA.compact.2 f fun n => (hf n).1
  exact ⟨c, ⟨hc, hv.mem_of_tendsto ((N4_3Start.continuous_start.tendsto c).comp ((CurveMeas.directedLimit_iff _ _).1 hl))
    (Eventually.of_forall fun n => (hf (u n)).2)⟩, u, hu, hl⟩

end

/-- The set `A` of the picture, read towards the end. -/
def rd (J : Junction) (A : Set Sph) : Set Sph := {p | J.e.turn p ∈ A}

theorem turn_turn (e : End) (p : Sph) : e.turn (e.turn p) = p := (turnHomeo e).symm_apply_apply p

theorem mem_rd {A : Set Sph} {p : Sph} : J.e.turn p ∈ rd J A ↔ p ∈ A := by
  show J.e.turn (J.e.turn p) ∈ A ↔ p ∈ A
  rw [turn_turn]

theorem rd_closed {A : Set Sph} (h : IsClosed A) : IsClosed (rd J A) := h.preimage (turnHomeo J.e).continuous

theorem turn_cl {z : ℂ} (hz : 0 ≤ z.im) : J.e.turn (pt z) ∈ closure half :=
  map_mem_closure (turnHomeo J.e).continuous (N6_1.pt_mem_closure_half' hz) fun q hq => (turn_mem_half J.e q).2 hq

theorem tri_exists (hJ : Fit J) (hA : Arcs J) (hP : SeatA J P Z) : ∃ η > (0 : ℝ), ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ Real.exp (12 * J.L) →
    Tri (rd J (slits J)) (rd J P) (rd J (offB J Z)) η w := by
  have hL := hJ.pos
  set G : Fin 3 → Set ℂ := ![interior {z | 0 ≤ z.im → pt z ∈ rd J (offB J Z)}, {z | pt z ∉ rd J (slits J)}, {z | pt z ∉ rd J P}] with hG
  have hGo : ∀ i, IsOpen (G i) := fun i => by
    fin_cases i
    · exact isOpen_interior
    · exact (rd_closed (slits_closed hJ hA)).isOpen_compl.preimage OnePoint.continuous_coe
    · exact (rd_closed hP.closed).isOpen_compl.preimage OnePoint.continuous_coe
  have hK : IsCompact ({w : ℂ | 0 ≤ w.im} ∩ closedBall 0 (Real.exp (12 * J.L))) :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_im)
  obtain ⟨ρ, hρ, htouch⟩ := hP.touch
  obtain ⟨η, hη, h⟩ := lebesgue_number_lemma_of_metric hK hGo fun w hw => by
    by_cases h1 : pt w ∈ rd J (slits J)
    · by_cases h2 : pt w ∈ rd J P
      · refine mem_iUnion.2 ⟨0, ?_⟩
        obtain ⟨c, ⟨hc, hcv⟩, hq⟩ := h1
        have h3 : J.e.turn (pt w) ∉ half := hP.slits c hc hcv ⟨⟨hq, h2⟩, turn_near.2
          ((mem_closedBall_zero_iff.1 hw.2).trans_lt (Real.exp_lt_exp.2 (by linarith)))⟩
        have h4 := htouch c hc hcv _ hq (turn_cl hw.1) h3
        refine mem_interior_iff_mem_nhds.2 ?_
        have h5 : {z : ℂ | J.e.turn (pt z) ∈ sBall (J.e.turn (pt w)) ρ} ∈ 𝓝 w :=
          (N11_4Avg.turn_cont J.e).continuousAt.preimage_mem_nhds (N60_1Fin.sBall_nhds hρ)
        filter_upwards [h5] with z hz hzi
        exact Or.inl (h4 ⟨hz, turn_cl hzi⟩)
      · exact mem_iUnion.2 ⟨2, h2⟩
    · exact mem_iUnion.2 ⟨1, h1⟩
  refine ⟨η, hη, fun w hw hwn => ?_⟩
  obtain ⟨i, hi⟩ := h w ⟨hw, mem_closedBall_zero_iff.2 hwn⟩
  have hb : ∀ z : ℂ, ‖z - w‖ < η → z ∈ G i := fun z hz => hi (mem_ball_iff_norm.2 hz)
  fin_cases i
  · exact Or.inl fun z hz => interior_subset (hb z hz)
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr hb)

end IGBlueprint.Lib.N11_4Awg
