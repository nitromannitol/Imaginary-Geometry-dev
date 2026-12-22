import IGBlueprint.Lib.N19_1RepLaw
import IGBlueprint.Lib.N19_1RepKids
import IGBlueprint.Lib.N6_2Germ

/-!
# Node 19.4: a negative weight makes the arc of the past touch the visited shore

`touch`: if the left cumulative weights of a filling word are negative, the left wall of the past of the chord up to
its visit of `-1` meets the positive ray (in the chart of the strip). `fold`: hence the future of the chord visits a
point of the shore visited by the past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N19_4Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N19_1Cor IGBlueprint.Lib.N19_1Rep
open IGBlueprint.Lib.N15_8Fin
open IGBlueprint.Lib.N16_1Fin (stopAt)
open IGBlueprint.Lib.FlowLineLaw (flowWord drvPath evolution_wordOf chordal_flowWord)
open IGBlueprint.Lib.N17_1Fin (Front tn parts drv_trace first_tips lam_pos dual_pos' front_unique land_of)

local notation "I" => unitInterval

variable {K : ℝ} {w : Word}

/-- The arc can touch the visited shore. -/
theorem arc_low (hK : 4 < K) (hw : w.filling K) (hn : ∀ r, 0 ≤ r → w.cum .left r < 0) :
    (arcW K w 1).cum .right 0 < avoid (dual K) := by
  have hK0 : 0 < K := by linarith
  have hl := lam_pos hK0
  have hk := lam_pos (dual_pos' hK0)
  have hd := lam_dual_eq hK0
  have hh := lam_half hK0
  obtain ⟨y, h1, h2, h3⟩ := arc_right (w := w) (x := 1) hK0 le_rfl
  have h1 : 0 < y := h1
  have h4 : (-(1 : ℝ)⁻¹) < y := by rw [inv_one]; linarith
  rw [past_near hK0 hw.1.1 h4 h2] at h3
  have h5 := hn (y + 1⁻¹)⁻¹ (inv_nonneg.2 (by linarith))
  unfold avoid
  by_contra h6
  have h7 : sleLambda (dual K) * (1 + (dual K / 2 - 2)) ≤ sleLambda (dual K) * (1 + (arcW K w 1).cum .right 0) :=
    mul_le_mul_of_nonneg_left (by linarith) hk.le
  rw [h3] at h7
  nlinarith

/-- **The left wall of the past meets the visited shore.** -/
theorem touch (hK : 4 < K) (hw : w.filling K) (hn : ∀ r, 0 ≤ r → w.cum .left r < 0) :
    ∀ᵐ p ∂(chordal K w).map (fun c => ((stopAt 1).cut c).map tn), ∀ L, Front L (alongRay .right) p →
      ∃ u > 0, realPt u ∈ L.trace := by
  have hK0 : 0 < K := by linarith
  have hk := dual_flow hK
  have h1 : (0 : ℝ) < 1 := one_pos
  obtain ⟨Ω, _, _, P, _, h, X, E, F⟩ := exists_past hK hw one_pos
  have hex : Measurable fun c : Curve => c.map exchange := N61_1.measurable_cmap N17_2Rev.continuous_exchange
  have hm : Measurable fun c : Curve => (c.through {realPt (-1)}).map (N16_1Fin.mob 1⁻¹) :=
    (N61_1.measurable_cmap (N16_1Fin.continuous_mob _)).comp (N37_3.measurable_through isClosed_singleton)
  have e : (chordal K w).map (fun c => ((stopAt 1).cut c).map tn) = P.map fun ω => (X ω).path.map exchange := by
    have e1 : P.map (fun ω => (X ω).path.map exchange) = (P.map fun ω => (X ω).path).map fun c => c.map exchange :=
      (AEMeasurable.map_map_of_aemeasurable hex.aemeasurable F.meas).symm
    rw [e1, F.law, ← ret_law hK hw one_pos, Measure.map_map hex hm]
    congr 1
    funext c
    symm
    show ((c.through {realPt (-1)}).map (N16_1Fin.mob 1⁻¹)).map exchange = _
    rw [inv_one, N17_1Fin.tn_map]; rfl
  rw [e]
  set spec := boundaryWalkSpec (pastS K w 1).value (pastS K w 1).changes (Real.pi / 2) false with hspec
  have hprog : IsBoundaryContinuedProgram spec.2.2 :=
    Theorem14.isBoundaryContinuedProgram_boundaryWalkSpec _ _ ⟨by linarith [Real.pi_pos], le_rfl⟩ _
  have hF : IsFlowLineDriver (dual K) (pastS K w 1).value (pastS K w 1).changes (Real.pi / 2) P h
      (fun t ω => (E spec 0 ω).1 t) (fun ω => (E spec 0 ω).2) := by
    refine IsStagedHistory.isFlowLineDriver_first hk.1 F.valid F.gff (F.hist spec hprog).1 rfl (t := ⊤)
      (rest := (spec.2.2).tail) ?_
    simp [hspec, boundaryWalkSpec, List.replicate_succ]
  have hAm : AEMeasurable (fun ω => drvPath (fun t => (E spec 0 ω).1 t) (E spec 0 ω).2) P := by
    obtain ⟨h₁, 𝓕, VL, VR, B, _, hC⟩ := hF
    obtain ⟨VL', VR', hE⟩ := evolution_wordOf hC.1
    exact ExtYu.aemeasurable_drvPath
      (w := flowWord (dual K) (pastS K w 1).value (pastS K w 1).changes (Real.pi / 2)) hk.1 hE
  have hAl : P.map (fun ω => drvPath (fun t => (E spec 0 ω).1 t) (E spec 0 ω).2) = chordal (dual K) (arcW K w 1) :=
    (chordal_flowWord hk.1 hF).symm
  obtain ⟨r1, r2, -, -⟩ := arc_reads hK hw h1
  have hr : (arcW K w 1).ready := N5_2Fin.ready_of_cum (N5_2.word_ordered _ _ _ _) fun s => by
    cases s
    · exact r2
    · exact r1 0 le_rfl
  have hfix := N6_2Germ.n6_2_full (dual K) (arcW K w 1) .right ⟨hk.1, hk.2.le⟩ hr (arc_low hK hw hn)
  rw [← hAl] at hfix
  have hspec0 : spec.2.2[0]? = some (Sum.inl (Real.pi / 2, ⊤)) := by
    simp [hspec, boundaryWalkSpec, List.replicate_succ]
  have hc : AEMeasurable (fun ω => (X ω).path.map exchange) P := hex.comp_aemeasurable F.meas
  rw [Measure.map_congr hc.ae_eq_mk]
  refine AeFactor.ae_map_of_ae hc.measurable_mk ?_
  filter_upwards [(F.hist spec hprog).2, ae_of_ae_map hAm hfix, past_edge hK hw h1 F, F.front hK, hc.ae_eq_mk]
    with ω h4 h5 h9 ⟨L, R, f, fL, fR⟩ h10 L' hL'
  rw [← h10] at hL'
  rw [inv_one] at h9
  obtain ⟨g0, hW, η, hη, hi⟩ := h4 0 (Real.pi / 2) ⊤ (Chart.id.recenter 0) hspec0 (by
    rw [Theorem14.GW1Conn.run_one_boundaryWalkSpec, Exist.Staged.launches_launch, Function.update_self]
    rfl)
  rw [top_inf_eq] at hW hη hi
  have e2 : (-(Side.left.sign) * Real.pi / 2) = Real.pi / 2 := by simp [Side.sign]
  have e3 : boundaryWalkSet (dual K) (pastS K w 1) E .left ω =
      ExplState.physSet (dual K) (pastS K w 1).value (pastS K w 1).changes spec (fun k => E spec k ω) := by
    unfold boundaryWalkSet
    simp only [e2, reduceCtorEq, decide_false]
    rfl
  have hsub : (drvPath (fun t => (E spec 0 ω).1 t) (E spec 0 ω).2).finiteTrace ⊆ L.finiteTrace := by
    rw [fL, e3]
    exact (drv_trace g0 hW hη hi).trans (first_tips (D := fun j => E spec j ω) g0 hW hη)
  obtain rfl : R = alongRay .right := N17_1Fin.right_wall f (by
    rintro _ ⟨u, hu, rfl⟩
    exact (f.floorR.symm.subset ⟨h9.floor u hu, ⟨u, hu, rfl⟩⟩).1)
  obtain rfl := front_unique f hL'
  obtain ⟨t, ht, u, hu, he⟩ := h5 1 one_pos
  refine ⟨u, by simpa [Side.ray, Side.sign] using hu, hsub (a := (u : ℂ)) ?_⟩
  show realPt u ∈ (drvPath (fun t => (E spec 0 ω).1 t) (E spec 0 ω).2).trace
  rw [he]
  exact ⟨t, ⟨ht.1.le, (ht.2.trans_le (min_le_left _ _)).le⟩, rfl⟩

/-- The arc is on the boundary of its pocket. -/
theorem arc_rim {a : Curve} (h : landed a) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : a.run t ∈ frontier (dom a) := by
  have hi := exists_inc h
  have hs := hi.spec.1
  have ho := (N6_6Region.dom_region hs).1
  show _ ∈ frontier (onSphere (incident a (-1)).dom)
  rw [ho.frontier_eq]
  refine ⟨?_, fun hd => (N6_6Region.dom_in hs hd).2 ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩⟩
  have h0 : (incident a (-1)).first = 0 := by
    set q := incident a (-1) with hq
    have e1 : q.chart (pt 0) = pt 0 := by
      have := hi.pole'
      rw [hi.eq] at this
      change q.chart (exchange pole) = pt 0 at this
      rwa [N6_3.exchange_pole] at this
    have e2 : a.run q.first = a.run 0 := by
      rw [← hs.2.2.2.2.1.1.2.1, e1]; exact hi.land.start.symm
    exact hi.land.simple ⟨hs.1, hs.2.1.le.trans hs.2.2.1⟩ ⟨le_rfl, zero_le_one⟩ e2
  have hb := hs.2.2.2.2.2.2.2.1
  have harc : (incident a (-1)).arc a = a := by
    show a.part (incident a (-1)).first (incident a (-1)).last = a
    rw [h0, hi.last]; exact StrongMarkov.part_zero_one' a
  rw [harc] at hb
  have h1 : a.run t ∈ a.openTrace := ⟨t, ht, rfl⟩
  rw [← hb] at h1
  obtain ⟨_, ⟨s, -, rfl⟩, hs'⟩ := h1
  rw [← hs', ← N6_6Branch.closed_image hs]
  exact mem_image_of_mem _ (N9_8.realPt_mem_closure_half s)

end IGBlueprint.Lib.N19_4Fin
