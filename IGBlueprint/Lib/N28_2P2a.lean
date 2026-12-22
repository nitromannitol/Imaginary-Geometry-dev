import IGBlueprint.Lib.N28_2P2aZip
import IGBlueprint.Lib.N28_2P2Def

/-!
# Node 28.2, piece P2a: the future after a return is a fresh strand

`restart_indep`: on the event that the first return after `q` is a landing, the lifted future with its field has the
law of the strand and is independent of the record of the past, which gives the zipper at the return.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer

namespace IGBlueprint.Lib.N28_2P2

open IGBlueprint.Lib.N28_2P2a IGBlueprint.Lib.N42_1Fin

theorem restart_indep {k m : ℝ} (hk : flowing k) (hm : -2 < m) (s : Side) (q : ℝ≥0) :
    ∃ (R : Stage → Stage × Bool) (G : Stage × Bool → ℂ → ℂ) (A : Stage × Bool → ℂ → ℝ),
      Measurable R ∧ (∀ z ∈ H, Measurable fun r => G r z) ∧
      let μ := (coupled k (.one s 0 m)).restrict {p | N27_4Fin.Lands s q p.1.η}
      let T := fun p : Stage × HField => N27_4Fin.nextReal p.1.η q
      let x := fun p : Stage × HField => (p.1.liftedFuture (T p), p.1.active k p.2 (T p))
      (∀ᵐ p ∂μ, EqOn (G (R p.1)) (N27_4Fin.zipMap p.1 (T p)) (closure H) ∧
        EqOn (A (R p.1)) (N27_4Fin.zipArg p.1 (T p)) H) ∧
      AEMeasurable x μ ∧ μ.map (fun p => (R p.1, x p)) = (μ.map fun p => R p.1).prod (paired k (.one s 0 m)) := by
  set w := Word.one s 0 m with hwd
  have hl : w.legal := N27_4Fin.one_legal hm
  have hr : w.ready := N5_2.ready_of_legal hl
  have hP := N4_1.isProbabilityMeasure_coupled hk.1 hr.1
  have hP' := N4_1.isProbabilityMeasure_paired hk.1 hr.1
  -- almost sure facts
  have hS : ∀ᵐ a ∂stageLaw k w, StrandOK k w a ∧ a.life = ⊤ :=
    (ae_strand hk hr fun e x hx => by
      have := hl.2 e _ (abs_nonneg x)
      unfold crit; linarith [hk.2]).and
      ((N7_2Fin.ae_facts ⟨hk.1, hk.2.le⟩ hr).mono fun b h => h.2.2.2.2.2 hl)
  rw [← N15_6.coupled_fst hk.1 hr.1] at hS
  have hT0 : AEMeasurable (fun a : Stage => N27_4Fin.nextReal a.η q) ((coupled k w).map Prod.fst) :=
    N27_4Fin.meas_nextReal (fun t => (PathMeasurable.measurable_eta_at t).aemeasurable)
      (hS.mono fun a h => h.1.reg.cont) q
  let T' : Stage → ℝ≥0∞ := fun a => (hT0.mk _ a : ℝ≥0∞)
  have hT'm : Measurable T' := hT0.measurable_mk.coe_nnreal_ennreal
  have hST := hS.and hT0.ae_eq_mk
  have hF : ∀ᵐ p ∂coupled k w, (StrandOK k w p.1 ∧ p.1.life = ⊤) ∧
      recT T' p.1 = (RootData.stopped p.1 (N27_4Fin.nextReal p.1.η q), false) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hST] with p h
    refine ⟨h.1, ?_⟩
    have h1 : T' p.1 = (N27_4Fin.nextReal p.1.η q : ℝ≥0∞) := congrArg _ h.2.symm
    rw [recT_eq T' (regular_of h.1.1.reg h.1.1.pos), h.1.2, min_eq_left le_top, h1]
    unfold core cutStage
    rw [ite_eq_right ENNReal.coe_ne_top, ENNReal.toNNReal_coe, h.1.2, decide_eq_false (by simp)]
  have hRm : Measurable (recT T') := measurable_recT hT'm
  refine ⟨recT T', readG, fun r => N27_4Fin.zipArg r.1 r.1.life.toNNReal, hRm, fun z hz => measurable_readG hz, ?_⟩
  intro μ T x
  have hηm : ∀ t, AEMeasurable (fun p : Stage × HField => p.1.η t) (coupled k w) := fun t =>
    ((PathMeasurable.measurable_eta_at t).comp measurable_fst).aemeasurable
  have hηc : ∀ᵐ p ∂coupled k w, Continuous p.1.η := hF.mono fun p h => h.1.1.reg.cont
  have hE : NullMeasurableSet {p : Stage × HField | N27_4Fin.Lands s q p.1.η} (coupled k w) :=
    N27_4Fin.null_lands hηm hηc s q
  have hTm : AEMeasurable T (coupled k w) := N27_4Fin.meas_nextReal hηm hηc q
  have hμF : ∀ᵐ p ∂μ, (StrandOK k w p.1 ∧ p.1.life = ⊤) ∧
      recT T' p.1 = (RootData.stopped p.1 (N27_4Fin.nextReal p.1.η q), false) := ae_restrict_of_ae hF
  -- the pair is measurable
  have hact : AEMeasurable (fun p : Stage × HField => p.1.active k p.2 (T p)) (coupled k w) :=
    meas_active (v := fun _ => w) measurable_fst.aemeasurable (hF.mono fun p h => h.1.1) hTm
      measurable_snd.aemeasurable
  obtain ⟨hgm, hge⟩ := N15_6.fieldGraph_graphPath hk.1 hr.1
  have hx : AEMeasurable x μ := by
    have h1 := N27_4Fin.landing_full hk.1 hm s
      (measurableSet_eq_fun (hgm.comp measurable_snd) measurable_fst) hge
    have h2 : AEMeasurable (fun p : Stage × HField => p.1.active k p.2 (T p)) μ := hact.restrict
    refine ((hgm.comp_aemeasurable h2).prodMk h2).congr ?_
    filter_upwards [ae_restrict_of_ae h1, hμF, ae_restrict_mem₀ hE] with p a1 a2 a3
    exact Prod.ext (a1 _ (N27_4Fin.lands_end a2.1.1.reg.cont a2.1.2 a3)) rfl
  refine ⟨?_, hx, ?_⟩
  · filter_upwards [hμF] with p h
    rw [h.2]
    exact ⟨fun z _ => readG_stopped h.1.1.reg (by rw [h.1.2]; exact le_top) z,
      fun z hz => readA_stopped h.1.1.reg _ hz⟩
  -- the product law
  have hRx : AEMeasurable (fun p : Stage × HField => (recT T' p.1, x p)) μ :=
    (hRm.comp measurable_fst).aemeasurable.prodMk hx
  have : IsProbabilityMeasure (paired k w) := hP'
  refine (Measure.prod_eq fun C D hC hD => ?_).symm
  have hR1 : Measurable fun p : Stage × HField => recT T' p.1 := hRm.comp measurable_fst
  have hZ : NullMeasurableSet ({p : Stage × HField | recT T' p.1 ∈ C ∧ x p ∈ D} ∩
      {p | N27_4Fin.Lands s q p.1.η}) (coupled k w) :=
    (nullMeasurableSet_restrict hE).1 (hRx.nullMeasurableSet_preimage (hC.prod hD))
  have hZ0 : NullMeasurableSet ({p : Stage × HField | recT T' p.1 ∈ C} ∩
      {p | N27_4Fin.Lands s q p.1.η}) (coupled k w) :=
    (hR1 hC).nullMeasurableSet.inter hE
  rw [Measure.map_apply_of_aemeasurable hRx (hC.prod hD),
    Measure.map_apply hR1 hC,
    Measure.restrict_apply₀ (hRx.nullMeasurableSet_preimage (hC.prod hD)),
    Measure.restrict_apply₀ (hR1 hC).nullMeasurableSet]
  have hN : ∀ N : ℕ, NullMeasurableSet {p : Stage × HField | T p ≤ (N : ℝ≥0)} (coupled k w) := fun N =>
    hTm.nullMeasurableSet_preimage measurableSet_Iic
  have hlim : ∀ Z : Set (Stage × HField), coupled k w Z = ⨆ N : ℕ, coupled k w (Z ∩ {p | T p ≤ (N : ℝ≥0)}) :=
    fun Z => by
      rw [← Monotone.measure_iUnion, ← inter_iUnion]
      · congr 1
        refine (inter_eq_left.2 fun p _ => mem_iUnion.2 ?_).symm
        exact exists_nat_ge (T p)
      · exact fun i j hij p hp => ⟨hp.1, (show T p ≤ (i : ℝ≥0) from hp.2).trans (Nat.cast_le.2 hij)⟩
  have key : ∀ N : ℕ, coupled k w (({p : Stage × HField | recT T' p.1 ∈ C ∧ x p ∈ D} ∩
      {p | N27_4Fin.Lands s q p.1.η}) ∩ {p | T p ≤ (N : ℝ≥0)}) =
      coupled k w (({p : Stage × HField | recT T' p.1 ∈ C} ∩ {p | N27_4Fin.Lands s q p.1.η}) ∩
        {p | T p ≤ (N : ℝ≥0)}) * paired k w D := fun N => by
    have hcut : ∀ᵐ p ∂coupled k w, Cut q N ({b | N27_4Fin.Lands s q b.η} ∩ {b | (b, false) ∈ C}) p.1 ↔
        N27_4Fin.Lands s q p.1.η ∧ T p ≤ N ∧ recT T' p.1 ∈ C := by
      filter_upwards [hF] with p h
      rw [h.2]
      exact cut_iff h.1.1.reg.gen h.1.2
    refine restart_product hk.1 hr.1 q N (S := {b | N27_4Fin.Lands s q b.η} ∩ {b | (b, false) ∈ C}) ?_ hD
      (hZ.inter (hN N)) (hZ0.inter (hN N)) ?_ ?_ ?_
    · intro ν hν
      exact (N27_4Fin.null_lands (fun t => (PathMeasurable.measurable_eta_at t).aemeasurable) hν s q).inter
        ((measurable_id.prodMk measurable_const) hC).nullMeasurableSet
    · filter_upwards [hcut] with p h
      rw [h]
      exact ⟨fun a => ⟨a.1.2, a.2, a.1.1⟩, fun a => ⟨⟨a.2.2, a.1⟩, a.2.1⟩⟩
    · filter_upwards [hcut, hF] with p h h'
      have e : N27_4Fin.Lands s q p.1.η → T p ≤ N → N4_6LandingStop.landingStopN p.1 q N = T p := fun a b =>
        stop_next h'.1.1.reg.gen a b (by rw [h'.1.2]; exact ENNReal.coe_lt_top)
      rw [h]
      constructor
      · rintro ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
        refine ⟨⟨a3, a4, a1⟩, ?_⟩
        rw [e a3 a4]; exact a2
      · rintro ⟨⟨a3, a4, a1⟩, a2⟩
        rw [e a3 a4] at a2
        exact ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
    · intro a B hg hp h
      obtain ⟨h1, h2⟩ := cut_record hg h
      exact N27_4Fin.reword_one hg hp h1 h2
  exact (hlim _).trans (((iSup_congr key).trans (ENNReal.iSup_mul _ _).symm).trans
    (congrArg (· * paired k w D) (hlim _).symm))

end IGBlueprint.Lib.N28_2P2
