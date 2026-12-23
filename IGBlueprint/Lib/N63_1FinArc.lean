import IGBlueprint.Lib.N63_1FinLau
import IGBlueprint.Lib.N63_1FinJon
import IGBlueprint.Lib.N47_2FinPieRay
import IGBlueprint.Lib.N17_3FinGen
import IGBlueprint.Lib.N59_2MapSimple
import IGBlueprint.Lib.N27_3FinLine

/-!
# Node 63.1: the two walks of the outward field are the two boundary paths

`side_walk`: a simple chord with the finite points of the boundary walk of the side `s` is the old shore followed by the arc.
`bands_ae`: the frontier order of the closing chord with the two boundary paths, and the facts of the arcs, for the outward field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_1Cor (outS outS_valid)
open IGBlueprint.Lib.N17_1Fin (Frame crit_gt crit_lt)
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint (jointGraph)
open InteractingSLE

variable {K : ℝ} {e : Side → ℝ}

/-- The arc as a function of the outward field. -/
def arcO (K : ℝ) (e : Side → ℝ) (h : HField) (s : Side) : Curve :=
  if ft e s ≠ pole then
    (jointGraph ((dual K, lau K e s), moveField hWin (pos e s) 0 (shift h (s.θ*chi (dual K))))).map (translate (pos e s))
  else Curve.const pole

/-- The facts of the arc before the translation. -/
structure ArcOK (e : Side → ℝ) (s : Side) (B : Curve) : Prop where
  good : Good B
  inc : N42_1Fin.Inc B.run
  miss : ft e s.opp ≠ pole → ∀ x : ℝ, s.opp.sign * pos e s.opp ≤ s.opp.sign * x → realPt (x - pos e s) ∉ B.trace

theorem wd_legal (hK : narrow K) (he : Dep e) : (wd K e).legal := by
  refine ⟨wd_ordered he, fun s r _ => ?_⟩
  have h1 := crit_gt hK
  cases s
  · rw [cum_left he]; split_ifs <;> linarith
  · rw [cum_right he]; split_ifs <;> linarith

theorem inner_legal' (hK : narrow K) (he : Dep e) : ((outS K (wd K e)).innerWord K).legal := by
  have hK0 : 0 < K := by linarith [hK.1]
  rw [N47_2Fin.Wal.inner_eq]
  exact ⟨N5_2.word_ordered _ _ _ _, fun s r hr => by
    rw [show (N19_1Cor.retS K (outS K (wd K e))).word K 0 0 = N19_1Cor.outW K (wd K e) from rfl, N19_1Cor.outW_cum hK0 (wd_ordered he) s hr]
    exact (wd_legal hK he).2 s r hr⟩

theorem through_pole (s : Side) : (alongRay s).through {pole} = alongRay s := by
  have hS := N7_3Fin.alongRay_simple s
  have h1 : (alongRay s).firstTime {pole} = 1 := by
    rw [← N14_1.alongRay_finish s]; exact N6_5Fin.first_run hS ⟨zero_le_one, le_rfl⟩
  rw [Curve.through, h1, N1_1.part_zero_one]

/-- The translated arc. -/
theorem moved_good {B : Curve} (hB : Good B) (y : ℝ) : (B.map (translate (y : ℂ))).Simple ∧ (B.map (translate (y : ℂ))).start = realPt y ∧
    (B.map (translate (y : ℂ))).finish = pole ∧ (B.map (translate (y : ℂ))).trace = translate (y : ℂ) '' B.trace := by
  have hc := N5_2.continuous_translate (y : ℂ)
  obtain ⟨h1, h2⟩ := N59_2.map_endpoints (A := B) hc.continuousOn
  refine ⟨N59_2.map_simple hB.1 hc (N27_3Fin.translate_inj _), ?_, ?_, N7_1C.trace_map _ hc⟩
  · rw [h1, hB.2.1, ← N7_3Fin.realPt_zero, N7_3Fin.translate_realPt, zero_add]
  · rw [h2, hB.2.2.1]; rfl

variable {X : HField → Stage} {E : History HField}

/-- **A simple chord with the points of the walk of the side `s`** is the old shore followed by the arc. -/
theorem side_walk (hK : narrow K) (he : Dep e) (s : Side) [IsProbabilityMeasure (outS K (wd K e)).law]
    (hE : IGHistories (dual K) (outS K (wd K e)) (outS K (wd K e)).law (fun h => h) E) :
    ∀ᵐ h ∂(outS K (wd K e)).law, (∀ L : Curve, Good L → L.finiteTrace = boundaryWalkSet (dual K) (outS K (wd K e)) E s h →
      (olS e s).join (arcO K e h s) = L) ∧ (ft e s ≠ pole → ∃ B, arcO K e h s = B.map (translate (pos e s)) ∧ ArcOK e s B) := by
  have hb : (outS K (wd K e)).valid := outS_valid
  have hk := dual_flow hK
  have hgff := (N47_2Fin.gff_of_law hb).2
  have hprog : IsBoundaryContinuedProgram (boundaryWalkSpec (outS K (wd K e)).value (outS K (wd K e)).changes s.θ (decide (s = .right))).2.2 := by
    refine Theorem14.isBoundaryContinuedProgram_boundaryWalkSpec _ _ ?_ _
    unfold Side.θ
    constructor <;> cases s <;> simp [Side.sign] <;> linarith [Real.pi_pos]
  have hH := (hE _ hprog).1
  by_cases hf : ft e s = pole
  · filter_upwards [N17_1Fin.first_dead hk.1 hb hgff hH (zero_dead hK he s)] with h h0
    refine ⟨fun L hL hw => ?_, fun h => absurd hf h⟩
    have h1 : olS e s = alongRay s := by unfold olS; rw [hf, through_pole]
    have h2 : arcO K e h s = Curve.const pole := by unfold arcO; rw [ite_eq_right (not_not.2 hf)]
    rw [h1, h2, ← N14_1.alongRay_finish s, N42_1Fin.join_const]
    refine N17_3Fin.front_line (N12_1Fin.ray_good s) hL ?_
    rw [hw]
    refine Subset.trans ?_ (end_side hK he hf (D := fun j => E _ j h) h0.1)
    intro z hz
    have h3 : pt z ∈ (alongRay s).trace := hz
    rw [N7_3Fin.alongRay_trace] at h3
    rcases h3 with h3 | ⟨x, hx, h3⟩
    · exact absurd h3 (OnePoint.coe_ne_infty _)
    · exact ⟨x, hx, OnePoint.coe_injective h3⟩
  · have hm : ∀ᵐ c ∂chordal (dual K) (((outS K (wd K e)).moved (pos e s)).word (dual K) 0 s.θ), ft e s.opp ≠ pole →
        ∀ x : ℝ, s.opp.sign * pos e s.opp ≤ s.opp.sign * x → realPt (x - pos e s) ∉ c.trace := by
      by_cases hf' : ft e s.opp = pole
      · exact .of_forall fun c h => absurd hf' h
      · filter_upwards [lau_eq (K := K) (e := e) s ▸ lau_miss hK he hf hf'] with c h _ using h
    filter_upwards [(go_side hK he hf).piece hk hb hgff hH (lau_eq (K := K) (e := e) s ▸ lau_legal hK he hf) hm] with h h1
    obtain ⟨B, eB, hB, hi, hmi, hsub⟩ := h1
    have hA : arcO K e h s = B.map (translate (pos e s)) := by
      unfold arcO; rw [ite_eq_left hf, eB, lau_eq]; rfl
    refine ⟨fun L hL hw => ?_, fun _ => ⟨B, hA, hB, hi, hmi⟩⟩
    obtain ⟨m1, m2, m3, m4⟩ := moved_good hB (pos e s)
    have hp := pos_ray he hf
    obtain ⟨o1, o2, o3, o4⟩ := old_facts hp
    have hsub' := hsub.trans (show _ ⊆ L.finiteTrace from hw.symm.subset)
    have eo : olS e s = (alongRay s).through {realPt (pos e s)} := by unfold olS; rw [ft_eq hf]
    rw [eo, hA]
    refine arc_cut hL.1 o1 m1 (o2.trans hL.2.1.symm) (o3.trans m2.symm) (m3.trans hL.2.2.1.symm) ?_ ?_
    · rw [o4]
      rintro _ ⟨z, hz, rfl⟩
      refine hsub' (Or.inl ⟨z, ?_, rfl⟩)
      cases s
      · have a1 : 0 ≤ (-1 : ℝ) * z := hz.1
        have a2 : (-1 : ℝ) * z ≤ (-1 : ℝ) * pos e .left := hz.2
        simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ite_false]
        exact ⟨by linarith, by linarith⟩
      · have a1 : 0 ≤ (1 : ℝ) * z := hz.1
        have a2 : (1 : ℝ) * z ≤ (1 : ℝ) * pos e .right := hz.2
        simp only [decide_true, ite_true]
        exact ⟨by linarith, by linarith⟩
    · rw [m4]
      rintro _ ⟨z, hz, rfl⟩
      induction z using OnePoint.rec with
      | infty =>
        show pole ∈ L.trace
        rw [← hL.2.2.1]; exact N15_8Fin.finish_mem L
      | coe w => exact hsub' (Or.inr ⟨w, hz, rfl⟩)

/-- **The bands of the outward field.** -/
theorem bands_ae (hK : narrow K) (he : Dep e) : ∀ᵐ h ∂(outS K (wd K e)).law,
    frontierOrder ((olS e .left).join (arcO K e h .left)) ((olS e .right).join (arcO K e h .right))
      ((jointGraph ((K, (outS K (wd K e)).innerWord K), signedIn (dual K) h)).map exchange) ∧
    ∀ s, ft e s ≠ pole → ∃ B, arcO K e h s = B.map (translate (pos e s)) ∧ ArcOK e s B := by
  have hb : (outS K (wd K e)).valid := outS_valid
  have hP : IsProbabilityMeasure (outS K (wd K e)).law := (N47_2Fin.gff_of_law hb).1
  obtain ⟨X, E, F⟩ := N47_2Fin.Wal.frame_law hK.1 hb (inner_legal' hK he)
  filter_upwards [side_walk hK he .left F.hist, side_walk hK he .right F.hist, F.front hK.1,
    N47_2Fin.Wal.frame_path hK.1 (inner_legal' hK he) F] with h h1 h2 ⟨L, R, h3, h4, h5⟩ h6
  have o := h3.order
  rw [h1.1 L ⟨o.1, o.2.2.1⟩ h4, h2.1 R ⟨o.2.1, o.2.2.2.1⟩ h5, h6]
  refine ⟨o, fun s hs => ?_⟩
  cases s
  · exact h1.2 hs
  · exact h2.2 hs

end IGBlueprint.Lib.N63_1Fin
