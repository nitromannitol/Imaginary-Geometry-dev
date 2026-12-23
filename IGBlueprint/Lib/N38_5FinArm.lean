import IGBlueprint.Lib.N38_5FinGap
import IGBlueprint.Lib.N38_5FinRim

/-!
# Node 38.5: the repeated points of the past on its arm

`meet_cases`: a repeated point of the past which the future can visit is the landing point of the arm or the image of a real
point `x < -1`. `arm_countable`: these points are countable. `fut_miss`: the future misses each fixed `x < -1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N15_8Fin hiding glue
open IGBlueprint.Lib.N17_1Fin (PastOk Once pastLaw futLaw parts glue Rim rim_of dom_off land_of land_real wallB Front Back)
open IGBlueprint.Lib.N19_1Rep (ccl)
open IGBlueprint.Lib.N38_1Fin (Vis Many visits_of_many frontier_strip vis_trace)

attribute [-instance] curveTopology

variable {K : ℝ} {A B p f : Curve} {ζ ξ : Sph} {C : Chamber}

local notation "cl" => closure (half : Set Sph)

theorem not_many_once {c : Curve} {z : Sph} (h : Once c z) : ¬ Many c 2 z := fun hm => by
  have h1 := one_lt_visits hm
  have h2 : c.times z ⊆ {1} := fun t ht => h t ht.1 ht.2
  have h3 := encard_le_encard h2
  rw [encard_singleton] at h3
  exact absurd h1 (not_lt.2 h3)

/-- **The common repeated points.** -/
theorem meet_cases (h : PastOk A p) (ho : Once p (pt 0)) (hξ : ξ ∈ cl) (hp : undo (A, A) ξ ∈ p.trace)
    (hm : Many p 2 (undo (A, A) ξ)) : undo (A, A) ξ = A.finish ∨ ∃ x < -1, ξ = realPt x := by
  obtain ⟨hA, hE, hF⟩ := h
  have hi := exists_inc hA
  obtain ⟨-, u2, -, -, u5⟩ := undo_facts (a := (A, A)) hA
  rcases N5_2Fin.closure_half_cases' hξ with h1 | rfl | ⟨x, rfl⟩
  · exact absurd hp (Set.disjoint_left.1 (dom_off hi hA hF) (hi.strip.1.1.1.2.2.1.mapsTo (up_half h1)))
  · rw [u5] at hm
    exact absurd hm (not_many_once ho)
  · rcases lt_trichotomy x (-1) with hx | rfl | hx
    · exact Or.inr ⟨x, hx, rfl⟩
    · left
      show incomingChart A (up (realPt (-1))) = _
      rw [up_real, show (-1 : ℝ) + 1 = 0 by norm_num, N7_3Fin.realPt_zero, hi.zero]
    · exfalso
      have hs : 0 < x + 1 := by linarith
      obtain ⟨t, ht, he, k1, k2, -⟩ := hi.real hs
      have he' : undo (A, A) (realPt x) = realPt t := by
        show incomingChart A (up (realPt x)) = _
        rw [up_real, he]
      rw [he'] at hp
      obtain ⟨w, hw, hf, hL⟩ := land_of hA
      have hwt : w < t := by
        rcases le_or_gt (x + 1) 1 with h2 | h2
        · have h3 : realPt t ∈ realPt '' Icc w (-1) := by
            rw [← hi.low hf, ← he]
            exact mem_image_of_mem _ ⟨_, ⟨hs.le, h2⟩, rfl⟩
          obtain ⟨t', ht', e⟩ := h3
          rw [N9_8.realPt_injective e] at ht'
          refine lt_of_le_of_ne ht'.1 fun hwt => ?_
          rw [← hwt, ← hf, ← hi.zero] at he
          have h4 := hi.strip.2 (N9_8.realPt_mem_closure_half _) N17_2Chart.pt_zero_mem he
          rw [← N7_3Fin.realPt_zero] at h4
          exact hs.ne' (N9_8.realPt_injective h4)
        · exact hw.trans (k1 h2)
      have h5 : realPt t ∈ (escaping A).trace :=
        (hF.floorL.symm.subset ⟨show (t : ℂ) ∈ p.finiteTrace from hp, t, ht.le, rfl⟩).1
      rw [esc_trace hL] at h5
      rcases h5 with h5 | h5 | ⟨r, hr, h5⟩
      · exact hwt.ne' (land_real hL t ht h5)
      · exact absurd h5 (OnePoint.coe_ne_infty _)
      · rw [N9_8.realPt_injective h5] at hr
        exact absurd hr (not_le.2 hwt)

/-- A point of the past on the boundary of the pocket lies on the boundary of its gap. -/
theorem gap_front (h : PastOk A p) (hξ : ξ ∈ cl) (hp : undo (A, A) ξ ∈ p.trace) (hC : C ∈ gaps (escaping A))
    (hz : undo (A, A) ξ ∈ closure C.U) : undo (A, A) ξ ∈ frontier C.U := by
  obtain ⟨hA, hE, hF⟩ := h
  have hi := exists_inc hA
  have ho : IsOpen C.U := (N17_3Fin.chart_spec hC.1).1.1.1.2.1.1
  rw [ho.frontier_eq]
  refine ⟨hz, fun hU => ?_⟩
  have hR := rim_of hi
  have hoff := dom_off hi hA hF
  obtain ⟨u1, -⟩ := undo_facts (a := (A, A)) hA
  have h1 : undo (A, A) ξ ∈ closure (onSphere (incident A (-1)).dom) := by
    refine closure_mono ?_ (u1.image_closure (mem_image_of_mem _ hξ))
    rintro _ ⟨w, hw, rfl⟩
    exact hi.strip.1.1.1.2.2.1.mapsTo (up_half hw)
  have h2 : (C.U ∩ onSphere (incident A (-1)).dom).Nonempty := mem_closure_iff.1 h1 _ ho hU
  have h3 : C.U ⊆ half \ A.trace := by
    obtain ⟨-, ⟨V, ⟨z, hz, -, -, hVe⟩, hCV⟩, -⟩ := hC
    rw [hCV, hVe]
    rintro _ ⟨w, hw, rfl⟩
    have h4 := connectedComponentIn_subset _ _ hw
    exact ⟨⟨w, h4.1, rfl⟩, fun hm => h4.2 (Or.inr (N17_1Fin.arm_sub hA hm))⟩
  have h5 := hR.absorb (N17_3Fin.chart_spec hC.1).1.1.1.2.1.2.isPreconnected h3 h2
  exact Set.disjoint_left.1 hoff (h5 hU) hp

theorem map_ident (c : Curve) : c.map id = c := N15_8Fin.map_ident c fun _ => rfl

/-- Many visits of the path are many visits of one piece. -/
theorem gap_many {L c : Curve} (h : frontierOrder L (alongRay .right) c) (hc : c.trace ⊆ cl) (hz : ζ ∈ c.trace)
    (hm : Many c 2 ζ) : ∃ C ∈ gaps L, ζ ∈ closure C.U ∧ Many (C.piece c) 2 ζ := by
  obtain ⟨C, hC, k1, k2, k3⟩ := gap_of h hz hm
  obtain ⟨δ, hδ, hv⟩ := hm
  refine ⟨C, hC, k1, δ, hδ, ?_⟩
  have h1 := part_vis (G := id) (ζ := ζ) hc continuousOn_id (injOn_id _) k3.2.2.1 (hc hz) k2 (by norm_num : 1 ≤ 2)
    (by rw [map_ident]; exact hv)
  rwa [map_ident] at h1

/-- **The repeated points on the arm**, for almost every past of an arm. -/
theorem arm_countable (h1 : FixedStep) (h2 : RimStep) (hK : narrow K) {μ : Measure Curve} [IsProbabilityMeasure μ]
    (hI : independentPieces μ (gaps (escaping A)) fun C => inChart C.chart (critical K))
    (hp : ∀ᵐ p ∂μ, PastOk A p ∧ p.finish = pt 0 ∧ Once p (pt 0) ∧ p.start = pole ∧ p.trace ⊆ cl) :
    ∀ᵐ p ∂μ, ¬ Many p 2 A.finish ∧ {x : ℝ | x < -1 ∧ Many p 2 (undo (A, A) (realPt x))}.Countable := by
  obtain ⟨p₀, h0, -⟩ := hp.exists
  have hcount : (gaps (escaping A)).Countable := N17_3Fin.tiled_countable h0.2.2.order.2.2.2.2.2.2.2.1
  obtain ⟨w, hw, hf, hL⟩ := land_of h0.1
  have hreal : ∀ C ∈ gaps (escaping A), A.finish ∉ C.U := fun C hC hm => by
    rw [hf] at hm
    exact N7_3Fin.realPt_not_half w (N17_1Fin.gap_half hC hm)
  have h3 : ∀ᵐ p ∂μ, ∀ C ∈ gaps (escaping A), ¬ Many (C.piece p) 2 A.finish ∧
      {ζ | ζ ∈ frontier C.U ∧ Many (C.piece p) 2 ζ}.Countable := by
    refine (ae_ball_iff hcount).2 fun C hC => ?_
    have hs := N17_3Fin.chart_spec hC.1
    obtain ⟨p1, p2⟩ := hI.1 C hC
    change μ.map C.piece = inChart C.chart (critical K) at p2
    have h4 := (fixed_chart h1 hK hs (hreal C hC)).and (rim_chart h2 hK hs)
    rw [← p2] at h4
    exact ae_of_ae_map p1 h4
  obtain ⟨-, u2, -⟩ := undo_facts (a := (A, A)) h0.1
  filter_upwards [h3, hp] with p h4 ⟨h5, _, _, _, h6⟩
  have hF := h5.2.2.order
  constructor
  · intro hm
    obtain ⟨δ, hδ, hv⟩ := id hm
    obtain ⟨C, hC, -, k2⟩ := gap_many hF h6 (vis_trace hv (by norm_num)) hm
    exact (h4 C hC).1 k2
  · have hinj : InjOn (fun x : ℝ => undo (A, A) (realPt x)) univ := fun x _ y _ he =>
      N9_8.realPt_injective (u2 (N9_8.realPt_mem_closure_half x) (N9_8.realPt_mem_closure_half y) he)
    have h7 : (⋃ C ∈ gaps (escaping A), {ζ | ζ ∈ frontier C.U ∧ Many (C.piece p) 2 ζ}).Countable :=
      hcount.biUnion fun C hC => (h4 C hC).2
    refine (h7.preimage_of_injOn (hinj.mono (subset_univ _))).mono ?_
    rintro x ⟨hx, hm⟩
    obtain ⟨δ, hδ, hv⟩ := id hm
    have h8 := vis_trace hv (by norm_num)
    obtain ⟨C, hC, k1, k2⟩ := gap_many hF h6 h8 hm
    exact mem_iUnion₂.2 ⟨C, hC, gap_front h5 (N9_8.realPt_mem_closure_half x) h8 hC k1, k2⟩

/-- **The future misses a fixed point of the arm.** -/
theorem fut_miss (hK : narrow K) {x : ℝ} (hx : x < -1) : ∀ᵐ f ∂futLaw K, realPt x ∉ f.trace := by
  obtain ⟨hk, hk2⟩ := dual_range hK
  have := N17_1Fin.lawB hK
  obtain ⟨η, e1, e2, -, e4⟩ := N17_1Fin.fut_split hK
  change _ = futLaw K at e2
  rw [← e2]
  refine AeFactor.ae_map_of_ae measurable_snd ?_
  have h1 : (chordal (dual K) (endw (dual K) 1) ⊗ₘ η).map Prod.fst = chordal (dual K) (endw (dual K) 1) :=
    Measure.fst_compProd _ _
  have h2 := endw_miss hk hk2 (show x + 1 < 0 by linarith)
  rw [← h1] at h2
  filter_upwards [e4, ae_of_ae_map measurable_fst.aemeasurable h2] with z h3 h4 hm
  have h5 : realPt x ∈ (wallB z.1).trace :=
    (h3.2.floorL.symm.subset ⟨show (x : ℂ) ∈ z.2.finiteTrace from hm, x, by show x ≤ 0; linarith, rfl⟩).1
  rw [h3.1.trace] at h5
  obtain ⟨e, he, h6⟩ := h5
  have h7 : e = realPt (x + 1) := by rw [← up_real, ← h6, up_down]
  rcases he with ⟨s, hs, h8⟩ | he
  · rw [h7] at h8
    linarith [N9_8.realPt_injective h8, hs.1]
  · exact h4 (h7 ▸ he)

end IGBlueprint.Lib.N38_5Fin
