import IGBlueprint.Lib.N69_3FinCpy
import IGBlueprint.Lib.N69_3FinBnB
import IGBlueprint.Lib.N69_4FinSid
import IGBlueprint.Lib.N63_6FinPas
import IGBlueprint.Lib.N56_9FinAsm
import IGBlueprint.Lib.N69_1FinGrs
import IGBlueprint.Lib.N67_1FinBeg
import IGBlueprint.Lib.N67_1FinUnq
import IGBlueprint.Lib.N67_1FinClk

/-!
# Node 69.4, `SeedStep`: measurability

`agree_meas`: to have a common beginning is a measurable condition on two curves. `genuine_reg`: a regular landing of the lower ray is the first landing of the
lower bank. `ev_null`: the statement of `SeedStep` for one program is a null-measurable event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_2Fin (cpyN low_window stp_valid stp_permits gap_ne Reg)
open IGBlueprint.Lib.N69_3Fin (Able way toD dat fldO pln code enc planR exists_charts low_rdmL copy_path toD_cont planR_valid planR_angles after_planR dat_permits code_meas)

attribute [-instance] curveTopology

variable {K : ℝ} {w : Word} {u : ℂ} {g : HField} {D : HitBook} {q : HitProgram}

/-! ### Common beginnings -/

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem nontriv_meas : MeasurableSet {c : Curve | c.Nontrivial} := by
  have e : {c : Curve | c.Nontrivial} = ⋃ n : ℕ, {c | c.run (TopologicalSpace.denseSeq unitInterval n) = c.run 0}ᶜ := by
    ext c
    simp only [mem_iUnion, mem_compl_iff, mem_ofPred_eq]
    constructor
    · intro h
      by_contra hn
      push Not at hn
      have h1 : ∀ t : unitInterval, c.run t = c.run 0 := fun t => by
        have hcl : IsClosed {t : unitInterval | c.run t = c.run 0} :=
          isClosed_eq ((N17_2Window.continuous_run c).comp continuous_subtype_val) continuous_const
        have : closure (range (TopologicalSpace.denseSeq unitInterval)) ⊆ {t : unitInterval | c.run t = c.run 0} :=
          closure_minimal (by rintro _ ⟨n, rfl⟩; exact hn n) hcl
        exact this ((TopologicalSpace.denseRange_denseSeq unitInterval) t)
      obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, hst⟩ := (show c.trace.Nontrivial from h)
      exact hst ((h1 ⟨s, hs⟩).trans (h1 ⟨t, ht⟩).symm)
    · rintro ⟨n, hn⟩
      exact ⟨_, ⟨_, (TopologicalSpace.denseSeq unitInterval n).2, rfl⟩, _, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hn⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => (measurableSet_eq_fun (N1_1.measurable_run _) (N1_1.measurable_run 0)).compl

end

/-- A common beginning can be cut at a rational time. -/
theorem agree_iff {A B : Curve} : A.initialAgreement B ↔ ∃ s : ℚ, (s : ℝ) ∈ unitInterval ∧ (A.part 0 s).Nontrivial ∧ (A.part 0 s).Prefix B := by
  constructor
  · rintro ⟨b, h1, ⟨s, hs, rfl⟩, h3⟩
    have htr : ∀ r ∈ unitInterval, (A.part 0 r).trace = A.run '' Icc 0 r := fun r hr => N15_1.trace_part A le_rfl hr.1 hr.2
    have h1' : (A.run '' Icc 0 s).Nontrivial := htr s hs ▸ (show (A.part 0 s).trace.Nontrivial from h1)
    -- a point which is not the start
    obtain ⟨t, ht, hne⟩ : ∃ t ∈ Icc 0 s, A.run t ≠ A.run 0 := by
      by_contra hn
      push Not at hn
      obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ := h1'
      exact hab ((hn a ha).trans (hn b hb).symm)
    have ht0 : 0 < t := ht.1.lt_of_ne fun e => hne (by rw [← e])
    have hO : {r : ℝ | A.run r ≠ A.run 0} ∈ 𝓝 t := (isOpen_ne_fun (N17_2Window.continuous_run A) continuous_const).mem_nhds hne
    obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.1 hO
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max 0 (t - δ) < t from max_lt ht0 (by linarith))
    have r0 : (0:ℝ) < r := (le_max_left _ _).trans_lt hr1
    have rI : (r : ℝ) ∈ unitInterval := ⟨r0.le, hr2.le.trans (ht.2.trans hs.2)⟩
    refine ⟨r, rI, ?_, ?_⟩
    · show (A.part 0 r).trace.Nontrivial
      rw [htr r rI]
      refine ⟨_, ⟨r, ⟨r0.le, le_rfl⟩, rfl⟩, _, ⟨0, ⟨le_rfl, r0.le⟩, rfl⟩, hd ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right 0 (t - δ)]
    · refine pre_trans ⟨r / s, ⟨div_nonneg r0.le hs.1, ?_⟩, ?_⟩ h3
      · exact div_le_one_of_le₀ (hr2.le.trans ht.2) hs.1
      · have hs0 : s ≠ 0 := fun e => by rw [e] at ht; exact ht0.not_ge ht.2
        rw [N1_1.part_part A hs ⟨div_nonneg r0.le hs.1, div_le_one_of_le₀ (hr2.le.trans ht.2) hs.1⟩, mul_div_cancel₀ _ hs0]
  · rintro ⟨s, hs, h1, h2⟩
    exact ⟨_, h1, ⟨s, hs, rfl⟩, h2⟩

theorem agree_meas : MeasurableSet {p : Curve × Curve | p.1.initialAgreement p.2} := by
  have e : {p : Curve × Curve | p.1.initialAgreement p.2} = ⋃ s : ℚ, {p | (s : ℝ) ∈ unitInterval ∧ (p.1.part 0 s).Nontrivial ∧ (p.1.part 0 s).Prefix p.2} := by
    ext p; rw [mem_iUnion]; exact agree_iff
  rw [e]
  refine MeasurableSet.iUnion fun s => (MeasurableSet.const _).inter ((nontriv_meas.preimage ((N64_3Fin.part_meas s).comp measurable_fst)).inter ?_)
  exact N64_3Fin.measurableSet_prefix.preimage (((N64_3Fin.part_meas s).comp measurable_fst).prodMk measurable_snd)

/-! ### A regular landing is genuine -/

theorem genuine_reg (h66 : N56_9Fin.Used66_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, g ∈ Reg K w u → N69_2Fin.lowerFirstGenuine K w u g := by
  filter_upwards [(h66 K w u hK hw hu).1.2.2, (h66 K w u hK hw hu).2] with g h1 h2 hr hn
  obtain ⟨hX, hX0, -, -, hO⟩ := h1.1
  have hs := h2 .right
  set Z := geometricBanks K w u g with hZ
  obtain ⟨c1, c2, -⟩ := hO.1.1.1 .right
  have c0 : (Z .right).run 0 = pt 0 := c2.trans hX0
  have hcl : (Z .right).trace ⊆ closure half := fun x hx => hO.1.2.2.1 (N47_2Fin.walk_closed .right hx)
  have hco : ContinuousOn (coverOut u) (Z .right).trace :=
    ((N49_5Fin.toOut_cont hu).comp_continuousOn hO.2.1).mono fun x hx => N47_2Fin.walk_closed .right hx
  -- before the end the bank is inside
  have hin : ∀ q ∈ (Z .right).trace, q ≠ pole → q ≠ pt 0 → q ∈ half := by
    rintro _ ⟨t, ht, rfl⟩ n1 n0
    by_contra hh
    have hF : (Z .right).run t ∈ frontier half \ {pt 0} := ⟨by rw [N1_1.isOpen_half.frontier_eq]; exact ⟨hcl ⟨t, ht, rfl⟩, hh⟩, n0⟩
    have h3 := N4_1.firstTime_le ht hF
    have hm := N4_1.firstTime_mem (Z .right) (frontier half \ {pt 0})
    have h4 : ((Z .right).through (frontier half \ {pt 0})).finish = (Z .right).run ((Z .right).firstTime (frontier half \ {pt 0})) := N67_1Fin.run_p1 _ _ _
    have h5 : (Z .right).run ((Z .right).firstTime (frontier half \ {pt 0})) = pole := h4.symm.trans hn
    have h6 : (Z .right).run 1 = pole := (hO.1.1.1 .right).2.2.trans hX.2.1
    have h7 := c1 hm ⟨zero_le_one, le_rfl⟩ (h5.trans h6.symm)
    have h8 : t = 1 := le_antisymm ht.2 (h7 ▸ h3)
    exact n1 (h8 ▸ h6)
  have key := N63_6Fin.map_thr (F := {pole}) (F' := frontier half) hco isClosed_singleton fun q hq => by
    constructor
    · intro h; rw [show q = pole from h, N65_4Fin.out_pole hu]; exact N17_2Far.pole_mem_frontier
    · intro h
      by_contra hp
      have h9 : coverOut u q ∈ half := by
        by_cases h0 : q = pt 0
        · rw [h0, cov_ctr hu]; exact ⟨_, N69_1Fin.ctr_mem hu, rfl⟩
        · exact N57_2Fin.out_half hu (hin q hq hp h0)
      rw [N1_1.isOpen_half.frontier_eq] at h; exact h.2 h9
  rw [key] at hs
  have h3 : ((Z .right).through {pole}).finish = pole := by
    have h6 : pole ∈ (Z .right).trace := ⟨1, ⟨zero_le_one, le_rfl⟩, (hO.1.1.1 .right).2.2.trans hX.2.1⟩
    exact (N67_1Fin.run_p1 _ _ _).trans (N17_2Step.firstTime_spec h6).2
  have h4 : (N69_2Fin.low K w u g).stem.finish = pole := by
    rw [show (N69_2Fin.low K w u g).stem = _ from hs.symm]
    refine (N67_1Fin.map_ends (hco.mono ?_)).2.trans ?_
    · exact N67_1Fin.part_sub le_rfl (N4_1.firstTime_mem _ _).1 (N4_1.firstTime_mem _ _).2
    · show coverOut u (((Z .right).through {pole}).finish) = pole
      rw [h3, N65_4Fin.out_pole hu]
  have h5 := (show (N69_2Fin.low K w u g).regularHit from hr).1.2.2
  rw [h4] at h5
  exact OnePoint.infty_ne_coe _ h5

/-! ### The event -/

section
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem way_aem (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (D : HitBook) (hq : Able q) :
    AEMeasurable (fun g => (way D K u (N69_2Fin.low K w u g) 0 q).map (toD u (N69_2Fin.low K w u g) 0)) ((w.field K).restrict (Reg K w u)) := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hK4 : 4 < K := hK.1
  have hk := N56_9Fin.flowing_dual hK4
  have hb : (w.outerSteps K).valid := N47_2Fin.outerSteps_valid K w
  obtain ⟨h1, h2, κ, h⟩ := low_rdmL (w := w) hK hu 0
  obtain ⟨F, hF, hFe⟩ := exists_charts hu 0
  have hz : ∀ g, cpyN (N69_2Fin.low K w u g) 0 = 0 := fun g => Nat.zero_min _
  simp only [hz] at h hFe
  have hc0 : ∀ a : Arrival, cpyN a 0 = 0 := fun a => Nat.zero_min _
  simp only [hc0] at hFe
  have hG : ∀ᵐ g ∂(w.field K).restrict (Reg K w u), (dat K (N69_2Fin.low K w u g) 0).permits (dual K) (planR q D F) :=
    h2.mono fun g e => dat_permits hK4 (stp_valid e.slit hb (gap_ne e.slit.mid))
      (stp_permits hK rfl (by show Side.right.θ + π - π = _; ring) e.slit (Nat.zero_le _) (gap_ne e.slit.mid) (low_window hK hw g)) (planR_angles hq)
  have h3 := h.walk hk (planR_valid hF hq) hG
  have hcode : AEMeasurable (fun g => code (N69_2Fin.low K w u g)) ((w.field K).restrict (Reg K w u)) := code_meas hb h.given.1 (h2.mono fun g e => e.slit)
  have h4 : AEMeasurable (fun g => way D K u (N69_2Fin.low K w u g) 0 q) ((w.field K).restrict (Reg K w u)) := by
    refine h3.congr ?_
    filter_upwards [h2] with g e
    show (Outward.result _ _ _ _).state.past = (Outward.result _ _ _ _).state.past
    rw [after_planR]
    have e3 : N47_3Fin.planOf q D (F (code (N69_2Fin.low K w u g))) = pln D u (N69_2Fin.low K w u g) 0 q := by
      unfold pln N47_3Fin.planOf N47_3Fin.hitTurn
      have e : N47_3Fin.logG (F (code (N69_2Fin.low K w u g))) = N47_3Fin.logG (toD u (N69_2Fin.low K w u g) 0) := by
        funext l z; exact hFe _ e.slit ⟨_, (N47_3Fin.mv l z).2, rfl⟩
      rw [e]
    rw [e3]
  have hcont : ∀ᵐ g ∂(w.field K).restrict (Reg K w u), ContinuousOn (toD u (N69_2Fin.low K w u g) 0) (closure half) :=
    h2.mono fun g e => toD_cont hu e.slit (gap_ne e.slit.mid)
  have hin : ∀ p ∈ half, AEMeasurable (fun g => toD u (N69_2Fin.low K w u g) 0 p) ((w.field K).restrict (Reg K w u)) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ((hF.meas ⟨z, hz⟩).comp_aemeasurable hcode).congr (h2.mono fun g e => hFe _ e.slit ⟨z, hz, rfl⟩)
  refine N42_1Fin.aemeasurable_mapCurve hcont (fun p hp => ?_) h4 ?_
  · obtain ⟨x, hx, hxp⟩ := mem_closure_iff_seq_limit.1 hp
    refine aemeasurable_of_tendsto_metrizable_ae atTop (fun n => hin (x n) (hx n)) (hcont.mono fun g hg => ?_)
    have h5 := (hg p hp).tendsto
    exact h5.comp (tendsto_nhdsWithin_iff.2 ⟨hxp, Eventually.of_forall fun n => subset_closure (hx n)⟩)
  · have h5 := (ae_restrict_iff'₀ h1).2 (copy_path hK hw hu D hq)
    filter_upwards [h5, h2, hcont] with g a1 a2 a3
    have hv : (pln D u (N69_2Fin.low K w u g) 0 q).valid := N69_3Fin.planOf_valid' (D := D) (a3.mono subset_closure) hq
    exact (N42_1Fin.works_of hk (N69_3Fin.dat_valid K _ 0) hv (a1 0 (Nat.zero_le _))).2.2.1

end

/-- **The statement of `SeedStep` for one program is null-measurable.** -/
theorem ev_null (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (D : HitBook) (hq : Able q) :
    NullMeasurableSet {g | ((way D K u (N69_2Fin.low K w u g) 0 q).map (toD u (N69_2Fin.low K w u g) 0)).initialAgreement (origin q K w u g)}
      ((w.field K).restrict (Reg K w u)) := by
  have hb : (w.outerSteps K).valid := N47_2Fin.outerSteps_valid K w
  have hk := N56_9Fin.flowing_dual hK.1
  have h1 : AEMeasurable (fun g => halfPath (dual K) (q.first - π) (w.outerSteps K) (-u⁻¹) (centeredOut (dual K) g)) (w.field K) := by
    have h2 := N56_9Fin.aem_path (θ := q.first - π) hk hb (N69_1Fin.ctr_mem hu)
    rw [← N56_9Fin.out_law K w] at h2
    exact h2.comp_aemeasurable (N56_9Fin.meas_out (dual K)).aemeasurable
  have h3 : AEMeasurable (fun g => origin q K w u g) (w.field K) := by
    refine N42_1Fin.aemeasurable_mapCurve (F := fun _ => roundOut u) (ae_of_all _ fun _ => N47_3Fin.roundOut_cont hu) (fun p _ => aemeasurable_const) h1 ?_
    have hg := N64_3Fin.ae_good (θ := q.first - π) hk hb (N69_1Fin.ctr_mem hu)
    exact (N65_4Fin.out_ae w hg).mono fun g e => N64_3Fin.stem_closed (N69_1Fin.ctr_mem hu) e
  exact ((way_aem hK hw hu D hq).prodMk (h3.mono_measure Measure.restrict_le_self)).nullMeasurableSet_preimage agree_meas

end IGBlueprint.Lib.N69_4Fin
