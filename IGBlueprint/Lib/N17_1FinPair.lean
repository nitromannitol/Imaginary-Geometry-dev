import IGBlueprint.Lib.N17_1FinSides
import IGBlueprint.Lib.N17_1FinEdge
import IGBlueprint.Lib.N15_8FinSwap
import IGBlueprint.Lib.N15_8FinGaps
import IGBlueprint.Lib.N9_4FinPkt

/-!
# Node 17.1: the walls of the past and of the future

`past_front`: the walls of the past are the escaping path of a landed arm and the positive ray.
`fut_front`: the walls of the future are the wall of a chord with the word `(k-4; 0, -k/2)` and the positive ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin
open IGBlueprint.Lib.N5_3Fin (Good)

variable {K : ℝ}

/-- A simple chord inside another one is that chord. -/
theorem chord_sub {c d : Curve} (hc : Good c) (hd : Good d) (h : c.trace ⊆ d.trace) : c = d := by
  refine ext_trace hc.1 hd.1 (hc.2.1.trans hd.2.1.symm) (h.antisymm ?_)
  refine N6_4Fin.arc_sub hd.1 (conn_part c le_rfl le_rfl) h ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ?_ ?_
  · show d.start ∈ c.trace
    rw [hd.2.1, ← hc.2.1]; exact start_mem c
  · show d.finish ∈ c.trace
    rw [hd.2.2.1, ← hc.2.2.1]; exact finish_mem c

theorem trace_sub_of_finite {c d : Curve} (hc : halfChord c) (hd : halfChord d)
    (h : c.finiteTrace ⊆ d.finiteTrace) : c.trace ⊆ d.trace := by
  rw [trace_of_finite hc, trace_of_finite hd]
  exact insert_subset_insert (image_mono h)

theorem ray_good : Good (alongRay .right) := ⟨N7_3Fin.alongRay_simple _, N9_4Fin.ray_chord _⟩

theorem ray_finite : (alongRay .right).finiteTrace = ((↑) : ℝ → ℂ) '' Ici 0 := by
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy⟩ := ray_sub (show pt z ∈ (alongRay .right).trace from hz)
    refine ⟨y, ray_mem.1 (hy ▸ hz), OnePoint.coe_injective hy⟩
  · rintro ⟨y, hy, rfl⟩
    exact ray_mem.2 hy

/-! ### The escaping arm -/

theorem land_of {A : Curve} (h : landed A) : ∃ w < -1, A.finish = realPt w ∧ N15_6P.Land A w := by
  obtain ⟨h1, h2, ⟨y, hy, hf⟩, h4, -⟩ := h
  exact ⟨y, hy, hf.symm, ⟨h1, h2, hf.symm, hy, h4⟩⟩

theorem esc_good {A : Curve} (h : landed A) : Good (escaping A) := by
  obtain ⟨w, hw, -, hL⟩ := land_of h
  refine ⟨hL.simple_esc, hL.esc_start, hL.esc_finish, ?_⟩
  rw [esc_trace hL]
  refine union_subset hL.trace_sub (insert_subset N17_2Chart.pole_mem ?_)
  rintro _ ⟨x, -, rfl⟩
  exact N9_8.realPt_mem_closure_half x

/-! ### The wall of the second arm -/

/-- The left wall of the future: the segment from `0` to `-1` followed by `E - 1`. -/
def wallB (E : Curve) : Curve := ((linePiece 1 0).join E).map down

/-- The facts of the second arm. -/
structure Back (E : Curve) : Prop where
  good : Good E
  clear : ∀ s, 0 < s → s ≤ 1 → realPt s ∉ E.trace
  neg : ∀ x : ℚ, (x : ℝ) < 0 → realPt (x : ℝ) ∉ E.trace
  wall : Good (wallB E)
  trace : (wallB E).trace = down '' (realPt '' Icc 0 1 ∪ E.trace)

theorem lawA (hK : narrow K) : IsProbabilityMeasure (chordal (dual K) (outgoing (dual K))) :=
  StageLaw.isProbabilityMeasure_chordal (dual_range hK).1.1 out_ordered

theorem lawB (hK : narrow K) : IsProbabilityMeasure (chordal (dual K) (endw (dual K) 1)) :=
  endw_prob (dual_range hK).1.1 zero_le_one

/-- **The pair of independent arms.** -/
theorem pair_ae (hK : narrow K) : ∀ᵐ z ∂(chordal (dual K) (outgoing (dual K))).prod
    (chordal (dual K) (endw (dual K) 1)),
    Shape (z.1, inread z) z.2 ∧ landed (reflectArms (z.1, inread z)).1 := by
  have := lawA hK
  have := lawB hK
  obtain ⟨hk, hk2⟩ := dual_range hK
  have hO := (par_near hK).land
  have hm : Measurable fun z : Curve × Curve => (z.1, inread z) := measurable_fst.prodMk measurable_inread
  have h0 : ∀ᵐ E ∂chordal (dual K) (endw (dual K) 1), ∀ x : ℚ, (x : ℝ) < 0 → realPt (x : ℝ) ∉ E.trace := by
    rw [ae_all_iff]
    intro x
    by_cases hx : (x : ℝ) < 0
    · exact (endw_miss hk hk2 hx).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hx
  have h1 : ∀ᵐ a ∂stripArms (dual K), landed (reflectArms a).1 := by
    have h : ∀ᵐ a ∂stripArms (dual K), landed a.1 := by
      filter_upwards [shape_ae (par_near hK)] with a ha
      exact ha.choose_spec.land
    rw [← strip_reflect hK] at h
    exact ae_of_ae_map measurable_reflect.aemeasurable h
  rw [strip_eq hk.1 hO] at h1
  filter_upwards [ae_of_ae_map hm.aemeasurable h1, Measure.quasiMeasurePreserving_fst.ae hO,
    Measure.quasiMeasurePreserving_snd.ae (N5_3Fin.legal_good ⟨hk.1, hk.2.le⟩ (endw_legal hk hk2)),
    Measure.quasiMeasurePreserving_snd.ae h0] with z h2 h3 h4 h5
  exact ⟨⟨h3, h4, h5, inread_eq (exists_inc h3) h4.2.2.2⟩, h2⟩

theorem pathL_eq {A E : Curve} (h : Shape (A, inread (A, E)) E) : pathL (A, inread (A, E)) = wallB E := by
  unfold pathL futureLeft wallB
  rw [h.back_path, (exists_inc h.land).old]
  rfl

theorem back_of {A E : Curve} (h : Shape (A, inread (A, E)) E)
    (hl : landed (reflectArms (A, inread (A, E))).1) : Back E := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.wall_facts hl
  rw [pathL_eq h] at h1 h2 h3 h4 h5
  refine ⟨h.good, fun s hs hs1 hm => ?_, h.miss, ⟨h1, h4, h5, h3⟩, h2⟩
  have := h.clear hl ⟨s, ⟨hs.le, hs1⟩, rfl⟩ hm
  exact hs.ne' (N9_8.realPt_injective (this.trans pt_zero'.symm))

/-- **The second arm.** -/
theorem back_ae (hK : narrow K) : ∀ᵐ E ∂chordal (dual K) (endw (dual K) 1), Back E := by
  have := lawA hK
  have := lawB hK
  have h := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (pair_ae hK))
  filter_upwards [h] with E hE
  obtain ⟨A, h1, h2⟩ := hE.exists
  exact back_of h1 h2

/-! ### The walls of the frames -/

variable {w : Word} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {X : Ω → Stage} {E : History Ω}

theorem right_wall {L R c : Curve} (h : Front L R c) (hR : ((↑) : ℝ → ℂ) '' Ici 0 ⊆ R.finiteTrace) :
    R = alongRay .right := by
  have h1 : Good R := ⟨h.order.2.1, h.order.2.2.2.1⟩
  exact (chord_sub ray_good h1 (trace_sub_of_finite ray_good.2 h1.2 (by rw [ray_finite]; exact hR))).symm

/-- **The walls of the past.** -/
theorem past_front (hK : narrow K) (F : Frame K (pastSteps K) (pastWord K) P h X E) :
    ∃ A : Ω → Curve, AEMeasurable A P ∧ P.map A = chordal (dual K) (outgoing (dual K)) ∧
      ∀ᵐ ω ∂P, landed (A ω) ∧ Edge ((X ω).path.map exchange) ∧
        Front (escaping (A ω)) (alongRay .right) ((X ω).path.map exchange) ∧
        (escaping (A ω)).finiteTrace = boundaryWalkSet (dual K) (pastSteps K) E .left ω ∧
        (alongRay .right).finiteTrace = boundaryWalkSet (dual K) (pastSteps K) E .right ω := by
  obtain ⟨A, h1, h2, h3⟩ := past_walks hK F
  have hO := (par_near hK).land
  rw [← h2] at hO
  refine ⟨A, h1, h2, ?_⟩
  filter_upwards [h3, ae_of_ae_map h1 hO, past_edge hK F, F.front (by linarith [hK.1])]
    with ω h4 h5 h6 ⟨L, R, h7, h8, h9⟩
  refine ⟨h5, h6, ?_⟩
  rw [← h8, ← h9]
  rw [← h8, ← h9] at h4
  obtain rfl := right_wall h7 h4.2
  obtain ⟨y, hy, hf, hL⟩ := land_of h5
  have hLg : Good L := ⟨h7.order.1, h7.order.2.2.1⟩
  have hA : (A ω).trace ⊆ L.trace := by
    intro z hz
    induction z using OnePoint.rec with
    | infty => exact (show pole ∈ L.trace from hLg.2.2.1 ▸ finish_mem L)
    | coe z => exact h4.1 hz
  have e : escaping (A ω) = L := by
    refine chord_sub (esc_good h5) hLg ?_
    rw [esc_trace hL]
    refine union_subset hA (insert_subset (by rw [← hLg.2.2.1]; exact finish_mem L) ?_)
    rintro _ ⟨x, hx, rfl⟩
    have h10 : (y : ℂ) ∈ L.finiteTrace := by
      show realPt y ∈ L.trace
      rw [← hf]; exact hA (finish_mem _)
    have h11 := (h7.floorL.subset ⟨h10, y, by show y ≤ 0; linarith, rfl⟩).1
    have h12 := h6.down x y hx hy h11
    exact (h7.floorL.symm.subset ⟨h12, x, by show x ≤ 0; linarith [show x ≤ y from hx], rfl⟩).1
  rw [e]; exact ⟨h7, rfl, rfl⟩

/-- **The walls of the future.** -/
theorem fut_front (hK : narrow K) (F : Frame K (futSteps K) w P h X E) :
    ∃ B : Ω → Curve, AEMeasurable B P ∧ P.map B = chordal (dual K) (endw (dual K) 1) ∧
      ∀ᵐ ω ∂P, Back (B ω) ∧ Front (wallB (B ω)) (alongRay .right) ((X ω).path.map exchange) ∧
        (wallB (B ω)).finiteTrace = boundaryWalkSet (dual K) (futSteps K) E .left ω ∧
        (alongRay .right).finiteTrace = boundaryWalkSet (dual K) (futSteps K) E .right ω ∧
        ∀ p ∈ boundaryWalkSet (dual K) (futSteps K) E .left ω, p ∉ InteractingSLE.ExplState.ordinarySet (dual K)
          (futSteps K).value (futSteps K).changes (InteractingSLE.boundaryWalkSpec (futSteps K).value (futSteps K).changes
            (Real.pi / 2) false) (fun i => E (InteractingSLE.boundaryWalkSpec (futSteps K).value (futSteps K).changes
            (Real.pi / 2) false) i ω) → p ∈ ((↑) : ℝ → ℂ) '' Ioc (-1) 0 := by
  obtain ⟨B, h1, h2, h3⟩ := fut_walks hK F
  have hO := back_ae hK
  rw [← h2] at hO
  refine ⟨B, h1, h2, ?_⟩
  filter_upwards [h3, ae_of_ae_map h1 hO, F.front (by linarith [hK.1])] with ω h4 h5 ⟨L, R, h7, h8, h9⟩
  refine ⟨h5, ?_⟩
  rw [← h8, ← h9]
  rw [← h8, ← h9] at h4
  obtain rfl := right_wall h7 h4.2.1
  have hLg : Good L := ⟨h7.order.1, h7.order.2.2.1⟩
  have hp : pole ∈ L.trace := by rw [← hLg.2.2.1]; exact finish_mem L
  have e : wallB (B ω) = L := by
    refine chord_sub h5.wall hLg ?_
    rw [h5.trace]
    rintro _ ⟨z, (⟨s, hs, rfl⟩ | hz), rfl⟩
    · rw [down_real]
      exact h4.1 (Or.inl ⟨s - 1, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩)
    · induction z using OnePoint.rec with
      | infty => rw [show down (OnePoint.infty) = pole from down_pole]; exact hp
      | coe z =>
        have := h4.1 (Or.inr ⟨z, hz, rfl⟩)
        exact this
  rw [e]; exact ⟨h7, rfl, rfl, h4.2.2⟩

end IGBlueprint.Lib.N17_1Fin
