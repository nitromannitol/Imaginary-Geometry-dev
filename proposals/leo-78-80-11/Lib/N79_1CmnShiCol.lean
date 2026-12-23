import IGBlueprint.Lib.N79_1CmnShiPul
import IGBlueprint.Lib.N79_1CmnInnRel
import IGBlueprint.Lib.N79_1CmnInnMea
import IGBlueprint.Lib.N79_1CmnOutTrn
import IGBlueprint.Lib.N80_3FinGrwTop
import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.GaTransport79

/-!
# Node 79.1, `PullStep`: the points near the circle lie in the inner collar

`outer_edge`: the outer edge is not in the outer region. `far_domain`: the points of the old strip to the right of the new piece are outside
the new stub. `collar_near`: a point of the new window whose coordinate is close to the circle lies in the inner collar of the old cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.QMarkov IGBlueprint.QLines
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1CmnShi

open N79_1Cmn N79_1CmnInn
open SectorSeparation (bdry_notMem)

variable {I J : AnnularCut} {x : ℝ} {r : Radial}

/-- The disk chart takes the disk coordinate back. -/
theorem chart_diskLog (hI : I.marked) {w : ℂ} (hw : w ∈ N79_2.strip I.modulus) : I.outer.diskChart (pt (I.diskLog w)) = I.logPoint w := by
  obtain ⟨-, -, -, -, -, -, -, -, hc, -⟩ := cut_data hI (ray_spec hI).1 (ray_spec hI).2
  have hr : I.logPoint w ∈ I.outer.region := ((QGrow.strip_facts I hI).mem w hw).1
  have hv : pt (value (I.logPoint w)) = I.logPoint w := by
    rw [← (phys_props hI).2.1 w hw]; rfl
  obtain ⟨q, hq, e⟩ := hc.1.2.2.1.surjOn hr
  obtain ⟨h1, h2⟩ := Classical.epsilon_spec (p := fun x => x ∈ disc ∧ I.outer.diskChart x = I.logPoint w) ⟨q, hq, e⟩
  set y := Classical.epsilon (fun x => x ∈ disc ∧ I.outer.diskChart x = I.logPoint w) with hy
  have e1 : I.diskLog w = value y := by
    show value (InverseOn I.outer.diskChart disc (pt (value (I.logPoint w)))) = _
    rw [hv]; rfl
  obtain ⟨b, hb, e2⟩ := h1
  have e3 : pt (value y) = y := by rw [← e2]; rfl
  rw [e1, e3, h2]

/-- **The outer edge is not in the outer region.** -/
theorem outer_edge (hI : I.marked) {w : ℂ} (hw : w.re = I.modulus) : I.logPoint w ∉ I.outer.region := by
  have hm := hI.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, hc, -⟩ := cut_data hI (ray_spec hI).1 (ray_spec hI).2
  have ew : w = (I.modulus : ℂ) + w.im * Complex.I := by
    apply Complex.ext <;> simp [hw]
  have hne : (𝓝[N79_2.strip I.modulus] w).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have h : N79_2.strip I.modulus = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
    rw [h, Complex.closure_preimage_re, closure_Ioo hm.ne]
    show w.re ∈ Icc 0 I.modulus
    rw [hw]; exact ⟨hm.le, le_rfl⟩
  have h1 : Tendsto I.logPoint (𝓝[N79_2.strip I.modulus] w) (𝓝 (I.logPoint w)) :=
    (((QGrow.strip_facts I hI).cont w (by show w.re ∈ Icc 0 I.modulus; rw [hw]; exact ⟨hm.le, le_rfl⟩)).mono
      fun v hv => Ioo_subset_Icc_self hv).tendsto
  have h2 := Out.diskLog_edge hI w.im
  rw [← ew] at h2
  set a := I.edgeAngle w.im with ha
  have hcl : cpt a ∈ closure disc := by
    have h3 : Tendsto (fun v => pt (I.diskLog v)) (𝓝[N79_2.strip I.modulus] w) (𝓝 (pt (cis a))) :=
      (OnePoint.continuous_coe.tendsto _).comp h2
    exact mem_closure_of_tendsto h3 (eventually_nhdsWithin_of_forall fun v hv =>
      ⟨_, mem_ball_zero_iff.2 (Out.diskLog_lt hI hv), rfl⟩)
  have h4 : Tendsto (fun v => I.outer.diskChart (pt (I.diskLog v))) (𝓝[N79_2.strip I.modulus] w) (𝓝 (I.outer.diskChart (cpt a))) := by
    refine Tendsto.comp (hc.2 _ hcl) (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp h2, ?_⟩)
    exact eventually_nhdsWithin_of_forall fun v hv => subset_closure ⟨_, mem_ball_zero_iff.2 (Out.diskLog_lt hI hv), rfl⟩
  have h5 : I.logPoint w = I.outer.diskChart (cpt a) := tendsto_nhds_unique h1
    (h4.congr' (eventually_nhdsWithin_of_forall fun v hv => chart_diskLog hI hv))
  rw [h5]; exact bdry_notMem hc a

/-- **To the right of the new piece one is outside the new stub.** -/
theorem far_domain (hI : I.marked) (h : OnRay I x r J) {m : ℝ} (hx : x < m) (hm : m ≤ I.modulus) (h0 : 0 < m) :
    ∀ w : ℂ, w.re ∈ Icc m I.modulus → I.logPoint w ∈ (gluedRay I r).domain J.time := by
  obtain ⟨A, hA1, hA2, -, hA4, hA5, hgr, he, hsI, hsJ⟩ := h
  obtain ⟨ho, hJ, -, htJ, -, T, hT, hstJ, -⟩ := hgr
  have sI := QGrow.strip_facts I hI
  have hfillI : I.stub.trace ⊆ I.fill := fun q hq h => connectedComponentIn_subset _ _ h hq
  have hoff : ∀ w : ℂ, w.re ∈ Icc m I.modulus → I.logPoint w ∉ I.fill := fun w hw hf => by
    rcases hw.2.eq_or_lt with h | h
    · exact outer_edge hI h (hI.2.1 hf)
    · exact (sI.mem w ⟨h0.trans_le hw.1, h⟩).2 hf
  have hsub : (A.part 0 T).trace ⊆ A.trace := by
    rw [N60_4Fin.part_tr A le_rfl hT.1.le hT.2.le]
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, ⟨hu.1, hu.2.trans hT.2.le⟩, rfl⟩
  have hcA : ContinuousOn (I.logPoint ∘ value) (A.part 0 T).trace := N80_3Fin.Grw.cont_read hI (hsub.trans hA4)
  have hjoin : I.stub.finish = ((A.part 0 T).map (I.logPoint ∘ value)).start := by
    have hs0 : A.run 0 = I.start false := hA2
    rw [N53_2Fin.start_map_on hcA, N60_4Fin.part_start, hs0, ← hI.2.2.2.2.2.1]; rfl
  have htr : J.stub.trace = I.stub.trace ∪ (I.logPoint ∘ value) '' (A.part 0 T).trace := by
    rw [hstJ, N53_2Fin.trace_join_on hjoin, N61_3Fin.map_trace hcA]
  have hdis : ∀ w : ℂ, w.re ∈ Icc m I.modulus → I.logPoint w ∈ J.stub.traceᶜ := fun w hw hmem => by
    rw [htr] at hmem
    rcases hmem with h | ⟨q, hq, hqe⟩
    · exact hoff w hw (hfillI h)
    · have hqA := hsub hq
      obtain ⟨v, rfl⟩ : ∃ v : ℂ, pt v = q := by
        rcases hA4 hqA with ⟨v, -, h⟩ | ⟨v, -, h⟩ <;> exact ⟨v, h⟩
      have hvx := hA5 v hqA
      have hqe' : I.logPoint v = I.logPoint w := hqe
      rcases hA4 hqA with ⟨v', hv', h⟩ | ⟨v', hv', h⟩
      · obtain rfl : v' = v := OnePoint.coe_injective h
        have hvs : v' ∈ N79_2.strip I.modulus := hv'
        rcases hw.2.eq_or_lt with h2 | h2
        · exact outer_edge hI h2 (hqe' ▸ (sI.mem v' hvs).1)
        · obtain ⟨n, hn⟩ := (sI.inj v' hvs w ⟨h0.trans_le hw.1, h2⟩).1 (congrArg value hqe')
          have h3 : w.re = v'.re := by rw [hn]; simp [N79_1RingEdge.τ]
          linarith [hw.1]
      · obtain rfl : v' = v := OnePoint.coe_injective h
        have hv0 : v'.re = 0 := hv'
        exact hoff w hw (hfillI (hqe' ▸ sI.edge v' hv0))
  have hpre : IsPreconnected (I.logPoint '' {w : ℂ | w.re ∈ Icc m I.modulus}) :=
    (((convex_Icc m I.modulus).linear_preimage Complex.reLm).isPreconnected).image _
      (sI.cont.mono fun w hw => ⟨h0.le.trans hw.1, hw.2⟩)
  have hq : I.logPoint (I.modulus : ℂ) ∈ connectedComponentIn J.stub.traceᶜ pole := by
    by_contra hn
    have h1 : I.logPoint (I.modulus : ℂ) ∈ J.fill := hn
    have h2 := hJ.2.1 h1
    rw [ho] at h2
    exact outer_edge hI (Complex.ofReal_re _) h2
  have hfill := N80_3Fin.Clk.fill_eq he hsJ
  intro w hw
  have h1 : I.logPoint w ∈ connectedComponentIn J.stub.traceᶜ pole := by
    rw [connectedComponentIn_eq hq]
    refine hpre.subset_connectedComponentIn ⟨_, ?_, rfl⟩ ?_ ⟨w, hw, rfl⟩
    · show ((I.modulus : ℝ) : ℂ).re ∈ Icc m I.modulus
      rw [Complex.ofReal_re]; exact ⟨hm, le_rfl⟩
    · rintro _ ⟨v, hv, rfl⟩; exact hdis v hv
  by_contra hn
  have h2 : I.logPoint w ∈ J.fill := by rw [hfill]; exact hn
  exact h2 h1

/-- **Near the circle the points of the new window lie in the inner collar.** -/
theorem collar_near (hI : I.marked) (h0 : r.W 0 = (refRay I).w I.time) (h : OnRay I x r J) {m : ℝ} (hx : x < m) (hm : m < I.modulus)
    (hm0 : 0 < m) : ∃ ρ : ℝ, ρ < 1 ∧ ∀ z ∈ points J.window, ρ < ‖N79_1Cmn.inChart J z‖ → z ∈ points (collar I m) := by
  have hfar := far_domain hI h hx hm.le hm0
  obtain ⟨hsub, hball⟩ := chart_rel hI h0 h
  obtain ⟨A, -, -, -, -, -, hgr, he, hsI, hsJ⟩ := h
  have hJ : J.marked := hgr.2.1
  have sI := QGrow.strip_facts I hI
  have hfJ := (cut_data hJ he hsJ).1
  have hinJ := inChart_ray hJ he hsJ
  set f := (gluedRay I r).inv J.time with hf
  have hext : Extended f disc ((gluedRay I r).domain J.time) := hfJ.1
  set K : Set Sph := I.logPoint '' (Icc m I.modulus ×ℂ Icc 0 (2 * π)) with hK
  have hKc : IsCompact K := (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
    (sI.cont.mono fun w hw => ⟨hm0.le.trans hw.1.1, hw.1.2⟩)
  have hKall : ∀ w : ℂ, w.re ∈ Icc m I.modulus → I.logPoint w ∈ K := fun w hw => by
    set n : ℤ := -⌊w.im / (2 * π)⌋ with hn
    have hπ := Real.two_pi_pos
    have h1 := Int.floor_le (w.im / (2 * π))
    have h2 := Int.lt_floor_add_one (w.im / (2 * π))
    rw [le_div_iff₀ hπ] at h1
    rw [div_lt_iff₀ hπ] at h2
    rw [← sI.per w n]
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · show (w + n * N79_1RingEdge.τ).re ∈ Icc m I.modulus
      have : (w + n * N79_1RingEdge.τ).re = w.re := by simp [N79_1RingEdge.τ]
      rw [this]; exact hw
    · show (w + n * N79_1RingEdge.τ).im ∈ Icc 0 (2 * π)
      have : (w + n * N79_1RingEdge.τ).im = w.im + n * (2 * π) := by simp [N79_1RingEdge.τ]
      rw [this, hn]; push_cast
      exact ⟨by linarith, by linarith⟩
  have hKd : K ⊆ (gluedRay I r).domain J.time := by
    rintro _ ⟨w, hw, rfl⟩; exact hfar w hw.1
  -- the points of the closed disk over `K`
  have hcl : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, pt ζ ∈ closure disc := fun ζ hζ => by
    have h1 : ζ ∈ closure (Metric.ball (0 : ℂ) 1) := by rwa [closure_ball _ one_ne_zero]
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨ζ, h1, rfl⟩
  have hcf : ContinuousOn (fun ζ : ℂ => f (pt ζ)) (Metric.closedBall 0 1) :=
    hext.2.comp OnePoint.continuous_coe.continuousOn hcl
  set C : Set ℂ := Metric.closedBall 0 1 ∩ (fun ζ : ℂ => f (pt ζ)) ⁻¹' K with hC
  have hCc : IsCompact C := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (hcf.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hKc.isClosed) inter_subset_left
  have hC1 : ∀ ζ ∈ C, ‖ζ‖ < 1 := fun ζ hζ => by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hζ.1) fun h1 => ?_
    have h2 : ζ = cis ζ.arg := by
      have := Complex.norm_mul_exp_arg_mul_I ζ
      rw [h1, Complex.ofReal_one, one_mul] at this
      exact this.symm
    have h3 := bdry_notMem hext ζ.arg
    have h4 : f (pt ζ) ∈ K := hζ.2
    rw [h2] at h4
    exact h3 (hKd h4)
  have hρ : ∃ ρ : ℝ, ρ < 1 ∧ ∀ ζ ∈ C, ‖ζ‖ ≤ ρ := by
    rcases C.eq_empty_or_nonempty with h | h
    · exact ⟨0, one_pos, fun ζ hζ => by rw [h] at hζ; exact hζ.elim⟩
    · obtain ⟨ζ, hζ, hmax⟩ := hCc.exists_isMaxOn h continuous_norm.continuousOn
      exact ⟨‖ζ‖, hC1 ζ hζ, fun ζ' h' => hmax h'⟩
  obtain ⟨ρ, hρ1, hρ2⟩ := hρ
  refine ⟨ρ, hρ1, fun z hz hzρ => ?_⟩
  have hzI := hsub hz
  rw [← (phys_props hI).2.2] at hzI
  obtain ⟨w, hw, rfl⟩ := hzI
  have hw' : w.re ∈ Ioo 0 I.modulus := hw
  have hlow : w.re < m := by
    by_contra hn
    have h1 := hKall w ⟨not_lt.1 hn, hw'.2.le⟩
    have h2 := (hball _ hz).1
    have hzJ : phys I w ∈ (gluedRay I r).exterior J.time := by
      show pt (phys I w) ∈ (gluedRay I r).domain J.time
      rw [(phys_props hI).2.1 w hw]
      exact hfar w ⟨not_lt.1 hn, hw'.2.le⟩
    have h3 : f (pt (N79_1Cmn.inChart J (phys I w))) = I.logPoint w := by
      have haP : N79_1Cmn.inChart J (phys I w) ∈ (N21_3.puncDisc : Set ℂ) := by rw [hinJ]; exact N21_3.jCoord_mem hfJ hzJ
      rw [N21_3.chart_spec hfJ haP, ← (phys_props hI).2.1 w hw]
      congr 1
      rw [hinJ]; exact N21_3.chart_jCoord hfJ hzJ
    have h4 := hρ2 (N79_1Cmn.inChart J (phys I w)) ⟨Metric.ball_subset_closedBall h2, by
      show f (pt _) ∈ K; rw [h3]; exact h1⟩
    linarith
  have hop := phys_open hI (N79_2.strip m) (fun v hv => ⟨hv.1, hv.2.trans hm⟩) (open_strip m)
  refine interior_maximal ?_ hop ⟨w, ⟨hw'.1, hlow⟩, rfl⟩
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨v, hv, ?_⟩
  exact ((phys_props hI).2.1 v ⟨hv.1, hv.2.trans hm⟩).symm

end IGBlueprint.Lib.N79_1CmnShi
