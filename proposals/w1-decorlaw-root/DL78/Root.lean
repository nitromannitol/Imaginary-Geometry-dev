import DL78.Code
import IGBlueprint.Lib.N5_2FinU
import DL78.PiecesData
import DL78.PiecesGlue
import DL78.PiecesLanding
import DL78.PiecesMove
import IGBlueprint.Lib.N78_TrlFin
import IGBlueprint.Lib.N78_1FinObs
import IGBlueprint.Lib.N78_1FinRotDef
import IGBlueprint.Lib.N78_1FinWrdB

/-! Root of `decor_law` (E4 of node 78.1, tasks/78.1/PiecesE4.lean 8c2a85ce666a) from two open parts, `Domination`
(the content) and `TrialMeas` (the E3 piece `trial_measurable`).

`Domination` is the decoration together with one inequality of laws: the law of (observation, cut data, held path, field)
under the successful experiment lies below a finite measure on (observation, cut data, held path) times the Gaussian field
of the remaining region. Everything else in `decor_law` is proved here: the local observation `Q` is the success part
completed by failed trials up to that product; `gaussianAfter` reads only the law of (observation, data, held, field); the
bit is success and the receivers are matched on the success part because this holds on the sample, through a standard Borel
code of the trial. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)








/-! ### Measurability of the coordinates of a trial -/

lemma measurable_coords : Measurable fun T : OuterTrial =>
    (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test) := comap_measurable _


lemma measurable_trialField : Measurable fun T : OuterTrial => T.field :=
  measurable_coords.snd.snd.snd.snd.snd.fst

lemma measurableSet_test : MeasurableSet {x : OuterTrial | x.test = true} :=
  measurable_coords.snd.snd.snd.snd.snd.snd (measurableSet_singleton true)

/-! ### The completion by failed trials -/

/-- A trial which is never successful and shows a given held datum and field. -/
def failed (w : Held × PlaneField) : OuterTrial :=
  ⟨w.1.1, w.1.2.1, (Curve.const pole, Curve.const pole), default, (w.1.2.2, w.1.2.2), w.2, false⟩

lemma measurable_failed : Measurable failed := by
  refine measurable_comap_iff.2 ?_
  change Measurable fun w : Held × PlaneField =>
    (w.1.1, w.1.2.1, (Curve.const pole, Curve.const pole), (default : DirectedPair), (w.1.2.2, w.1.2.2), w.2, false)
  exact measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk (measurable_const.prodMk
    (measurable_const.prodMk ((measurable_fst.snd.snd.prodMk measurable_fst.snd.snd).prodMk
      (measurable_snd.prodMk measurable_const)))))

lemma read_failed (s : Bool) (w : Held × PlaneField) : (heldOf s (failed w), (failed w).field) = w := by
  obtain ⟨⟨a, b, c⟩, h⟩ := w
  simp [heldOf, failed]

lemma not_success_of_const_pole (x : OuterTrial) (h : x.auxiliary = (Curve.const pole, Curve.const pole)) :
    ¬ x.success := by
  intro hx
  obtain ⟨-, -, -, -, -, -, -, -, -, haux, -⟩ := hx
  have h0 := (haux false).2.2.1
  have hs : (Curve.const pole).start = pole :=
    IGBlueprint.Lib.N5_2Fin.run_const (q := pole) (F := fun _ => pole) (fun _ => rfl) 0 (by simp)
  simp only [Bool.false_eq_true, ite_false, h] at h0
  rw [hs] at h0
  exact OnePoint.coe_ne_infty _ h0.symm

lemma measurable_cis_apply (φ : PlaneTest) : Measurable fun h : PlaneField => cis (h φ) := by
  have h : Measurable fun t : ℝ => cis t := by
    unfold cis
    fun_prop
  exact h.comp (LQGMetric.measurable_distOn_apply φ)

lemma norm_cis (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem complete (s : Bool) (R0 : Measure OuterTrial) [IsFiniteMeasure R0]
    (hR : R0.restrict {x | x.test = true} = R0) (hsucc : ∀ᵐ x ∂ R0, x.test = true ∧ x.success)
    (ν : Measure Held) [IsFiniteMeasure ν] (m : Held → ℂ → ℝ) (N : Kernel Held PlaneField) [IsMarkovKernel N]
    (hm : Measurable fun z => regular ⊤ (m z)) (hν : ∀ᵐ z ∂ν, HeldGood p z (m z) (N z))
    (hle : R0.map (fun x => (heldOf s x, x.field)) ≤ ν ⊗ₘ N) :
    ∃ Q : Measure OuterTrial, OuterTrial.gaussianAfter Q p s ∧ OuterTrial.tested Q ∧
      Q.restrict {x | x.test = true} = R0 := by
  set F : OuterTrial → Held × PlaneField := fun x => (heldOf s x, x.field) with hFdef
  have hF : Measurable F := (measurable_heldOf s).prodMk measurable_trialField
  set Λ : Measure (Held × PlaneField) := ν ⊗ₘ N with hΛ
  set Q : Measure OuterTrial := R0 + (Λ - R0.map F).map failed with hQ
  have hQF : Q.map F = Λ := by
    have hid : F ∘ failed = id := funext fun w => read_failed s w
    rw [hQ, Measure.map_add _ _ hF, Measure.map_map hF measurable_failed, hid, Measure.map_id, add_comm,
      Measure.sub_add_cancel_of_le hle]
  have hQfin : IsFiniteMeasure Q := by
    refine ⟨?_⟩
    have h : Q.map F univ = Q univ := by rw [Measure.map_apply hF MeasurableSet.univ, preimage_univ]
    rw [← h, hQF]
    exact measure_lt_top _ _
  have hQh : Q.map (heldOf s) = ν := by
    have h : Q.map (heldOf s) = (Q.map F).map Prod.fst := by
      rw [Measure.map_map measurable_fst hF]
      rfl
    rw [h, hQF, hΛ]
    exact Measure.fst_compProd ν N
  have hgood : ∀ᵐ T ∂Q, HeldGood p (heldOf s T) (m (heldOf s T)) (N (heldOf s T)) :=
    ae_of_ae_map (p := fun z => HeldGood p z (m z) (N z)) (measurable_heldOf s).aemeasurable
      (by rw [hQh]; exact hν)
  refine ⟨Q, ⟨?_, fun T => m (heldOf s T), ?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [hgood] with T hT
    exact ⟨hT.1, hT.2.1⟩
  · -- the Gaussian conditional law
    have hH := measurable_heldOf s
    have hM : Measurable fun T : OuterTrial => regular ⊤ (m (heldOf s T)) := hm.comp hH
    change GreenGiven Q (readSigma Q (heldOf s)) OuterTrial.field (fun T => regular ⊤ (m (heldOf s T)))
      (fun T => heldDomain (heldOf s T))
    have hG : readSigma Q (heldOf s) ≤ (inferInstance : MeasurableSpace OuterTrial) :=
      MeasurableSpace.generateFrom_le fun A hA => hA.1
    have hbase : ∀ A : Set OuterTrial, MeasurableSet[observed (heldOf s)] A →
        MeasurableSet[readSigma Q (heldOf s)] A := by
      intro A hA
      refine MeasurableSpace.measurableSet_generateFrom ⟨?_, A, hA, Eventually.of_forall fun _ => Iff.rfl⟩
      obtain ⟨C, hC, rfl⟩ := hA
      exact hH hC
    have hknown : ∀ A : Set OuterTrial, MeasurableSet[readSigma Q (heldOf s)] A →
        ∃ C : Set Held, MeasurableSet C ∧ ∀ᵐ T ∂Q, T ∈ A ↔ heldOf s T ∈ C := by
      intro A hA
      induction A, hA using MeasurableSpace.generateFrom_induction with
      | hC A hA =>
        obtain ⟨-, B, ⟨C, hC, rfl⟩, hae⟩ := hA
        exact ⟨C, hC, hae⟩
      | empty => exact ⟨∅, MeasurableSet.empty, Eventually.of_forall fun _ => Iff.rfl⟩
      | compl A _ ih =>
        obtain ⟨C, hC, hae⟩ := ih
        exact ⟨Cᶜ, hC.compl, hae.mono fun _ h => not_congr h⟩
      | iUnion f _ ih =>
        choose C hC hae using ih
        refine ⟨⋃ n, C n, MeasurableSet.iUnion hC, ?_⟩
        filter_upwards [ae_all_iff.2 hae] with T hT
        simp only [mem_iUnion]
        exact exists_congr hT
    refine ⟨hM.aemeasurable, fun B hB => ?_, fun φ => ?_⟩
    · refine ⟨_, hbase _ ?_, Eventually.of_forall fun _ => Iff.rfl⟩
      exact ⟨(fun z => regular ⊤ (m z)) ⁻¹' B, hm hB, rfl⟩
    · set gz : Held → ℂ := fun z => ∫ h, cis (h φ) ∂N z with hgz
      have hgzm : StronglyMeasurable gz :=
        (measurable_cis_apply φ).stronglyMeasurable.integral_kernel (κ := N)
      have hgb : ∀ z, ‖gz z‖ ≤ 1 := fun z => by
        refine (norm_integral_le_of_norm_le_const (C := 1)
          (Eventually.of_forall fun h => (norm_cis _).le)).trans ?_
        simp
      have hfm : Measurable fun T : OuterTrial => cis (T.field φ) :=
        (measurable_cis_apply φ).comp measurable_trialField
      have hfi : Integrable (fun T : OuterTrial => cis (T.field φ)) Q :=
        Integrable.of_bound hfm.aestronglyMeasurable 1 (Eventually.of_forall fun _ => (norm_cis _).le)
      have hgi : Integrable (fun T => gz (heldOf s T)) Q :=
        Integrable.of_bound (hgzm.comp_measurable hH).aestronglyMeasurable 1
          (Eventually.of_forall fun _ => hgb _)
      have hgG : StronglyMeasurable[readSigma Q (heldOf s)] fun T => gz (heldOf s T) := by
        have h1 : StronglyMeasurable[observed (heldOf s)] fun T => gz (heldOf s T) :=
          hgzm.comp_measurable (comap_measurable (heldOf s))
        exact h1.mono (fun A hA => hbase A hA)
      have hce : (fun T => gz (heldOf s T)) =ᵐ[Q]
          condExp (readSigma Q (heldOf s)) Q (fun T => cis (T.field φ)) := by
        refine ae_eq_condExp_of_forall_setIntegral_eq hG hfi (fun _ _ _ => hgi.integrableOn) (fun A hA _ => ?_)
          hgG.aestronglyMeasurable
        obtain ⟨C, hC, hAC⟩ := hknown A hA
        have hset : A =ᵐ[Q] (heldOf s ⁻¹' C) := Filter.eventuallyEqSet_iff.2 hAC
        rw [setIntegral_congr_set hset, setIntegral_congr_set hset]
        have h1 : ∫ T in heldOf s ⁻¹' C, gz (heldOf s T) ∂Q = ∫ z in C, gz z ∂ν := by
          rw [← hQh, setIntegral_map hC hgzm.aestronglyMeasurable hH.aemeasurable]
        have hcm : Measurable fun w : Held × PlaneField => cis (w.2 φ) := (measurable_cis_apply φ).comp measurable_snd
        have h2 : ∫ T in heldOf s ⁻¹' C, cis (T.field φ) ∂Q = ∫ w in C ×ˢ (univ : Set PlaneField), cis (w.2 φ) ∂Λ := by
          rw [← hQF, setIntegral_map (hC.prod MeasurableSet.univ) hcm.aestronglyMeasurable hF.aemeasurable]
          have h : F ⁻¹' (C ×ˢ univ) = heldOf s ⁻¹' C := by
            ext T
            simp [hFdef]
          rw [h]
        have hci : Integrable (fun w : Held × PlaneField => cis (w.2 φ)) Λ :=
          Integrable.of_bound hcm.aestronglyMeasurable 1 (Eventually.of_forall fun _ => (norm_cis _).le)
        rw [h1, h2, hΛ, Measure.setIntegral_compProd hC MeasurableSet.univ (hΛ ▸ hci.integrableOn)]
        simp only [Measure.restrict_univ, hgz]
      refine hce.symm.trans ?_
      filter_upwards [hgood] with T hT
      exact hT.2.2.2.2 φ
  · filter_upwards [hgood] with T hT
    exact ⟨hT.2.2.1, hT.2.2.2.1⟩
  · -- the bit is success
    rw [OuterTrial.tested, hQ, ae_add_measure_iff]
    refine ⟨hsucc.mono fun x hx => iff_of_true hx.1 hx.2, ?_⟩
    set E : Set OuterTrial := {x | x.auxiliary = (Curve.const pole, Curve.const pole) ∧ x.test = false} with hE
    have hEm : MeasurableSet E := by
      have h := measurable_coords
      exact (h.snd.snd.fst (measurableSet_singleton (Curve.const pole, Curve.const pole))).inter
        (h.snd.snd.snd.snd.snd.snd (measurableSet_singleton false))
    have h : ∀ᵐ x ∂(Λ - R0.map F).map failed, x ∈ E :=
      (ae_map_iff measurable_failed.aemeasurable hEm).2 (Eventually.of_forall fun _ => ⟨rfl, rfl⟩)
    filter_upwards [h] with x hx
    refine iff_of_false ?_ (not_success_of_const_pole x hx.1)
    rw [hx.2]
    exact Bool.false_ne_true
  · have h0 : ((Λ - R0.map F).map failed).restrict {x | x.test = true} = 0 := by
      rw [Measure.restrict_map measurable_failed measurableSet_test]
      have h : failed ⁻¹' {x | x.test = true} = ∅ := eq_empty_of_forall_notMem fun w hw => Bool.false_ne_true hw
      rw [h, Measure.restrict_empty, Measure.map_zero]
    rw [hQ, Measure.restrict_add, hR, h0, add_zero]

/-! ### `decor_law` -/



/-- The statement of `DominationC` from the two pieces. -/
theorem domination_of_pieces (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    DominationC p P u := by
  obtain ⟨δ, hmδ, hfδ, htrue, hgood, g, hg, hmov⟩ := moving_law_of_pieces p P hp hP u hu
  obtain ⟨lam, m, N, hlam, hN, hmm, hglue⟩ := chamber_glue_of_pieces p P hp hP u hu δ hmδ htrue
  -- the sampler of `lam`
  set κ' : Kernel (AnnularCut × DirectedPair) PlaneField :=
    lam.comap (fun a => (a.1, g a)) (measurable_fst.prodMk hg) with hκ'
  have : StandardBorelSpace PlaneField := inferInstanceAs (StandardBorelSpace (LQGMetric.DistOn ⊤))
  have : Nonempty PlaneField := ⟨0⟩
  obtain ⟨f, hf, hfmap⟩ := Kernel.exists_measurable_map_eq_unitInterval κ'
  set δ' : Decor := ⟨δ.dec, fun a => f (a.1, a.2.1) (projIcc 0 1 zero_le_one a.2.2)⟩ with hδ'
  have hfield : Measurable δ'.field := by
    have h : Measurable fun a : AnnularCut × DirectedPair × ℝ =>
        ((a.1, a.2.1), projIcc (0 : ℝ) 1 zero_le_one a.2.2) :=
      (measurable_fst.prodMk measurable_snd.fst).prodMk
        (continuous_projIcc.measurable.comp measurable_snd.snd)
    exact hf.comp h
  refine ⟨δ', hmδ, hfield, hgood, fun J hJ e S D s hT' => ?_⟩
  -- the two trials differ in the field only
  have hsame : ∀ ω, withField 0 (S.trial δ u D ω) = withField 0 (S.trial δ' u D ω) ∧
      ((S.trial δ' u D ω).test = true → (S.trial δ' u D ω).field =
        δ'.field ((S.trial δ' u D ω).data, (S.trial δ' u D ω).full, S.U ω)) ∧
      S.trial δ u D ω = (if (S.trial δ' u D ω).test = true then
        withField (δ.field ((S.trial δ' u D ω).data, (S.trial δ' u D ω).full, S.U ω)) (S.trial δ' u D ω)
        else S.trial δ' u D ω) := by
    intro ω
    unfold Source.trial trialMap
    by_cases h : Succeeds e δ u D (S.X ω) (S.Γ ω)
    · have h' : Succeeds e δ' u D (S.X ω) (S.Γ ω) := h
      rw [dif_pos h, dif_pos h']
      exact ⟨rfl, fun _ => rfl, rfl⟩
    · have h' : ¬ Succeeds e δ' u D (S.X ω) (S.Γ ω) := h
      rw [dif_neg h, dif_neg h']
      exact ⟨rfl, fun hc => (Bool.false_ne_true hc).elim, rfl⟩
  have hT : AEMeasurable (S.trial δ u D) S.μ := by
    set F : OuterTrial × ℝ → OuterTrial := fun a =>
      if a.1.test = true then withField (δ.field (a.1.data, a.1.full, a.2)) a.1 else a.1 with hF
    have hFm : Measurable F := by
      refine Measurable.ite (measurable_fst measurableSet_trial_test) (measurable_withField ?_ measurable_fst)
        measurable_fst
      exact hfδ.comp ((measurable_trial_data.comp measurable_fst).prodMk
        ((measurable_trial_full.comp measurable_fst).prodMk measurable_snd))
    refine (hFm.comp_aemeasurable (hT'.prodMk S.hU)).congr (Eventually.of_forall fun ω => ?_)
    exact (hsame ω).2.2.symm
  obtain ⟨hsucc, ⟨d, hd, hdae⟩, hml⟩ := hmov J hJ e S D hT
  obtain ⟨hheld, hbind⟩ := hglue J hJ e S D hT s
  obtain ⟨ρ, κ, hρκ⟩ := hml s
  have hfin : IsFiniteMeasure (S.R δ u D) := by unfold Source.R; infer_instance
  have hfin' : IsFiniteMeasure (S.R δ' u D) := by unfold Source.R; infer_instance
  -- the success parts agree off the field
  have hw : Measurable (withField 0) := measurable_withField measurable_const measurable_id
  have hRR : (S.R δ' u D).map (withField 0) = (S.R δ u D).map (withField 0) := by
    unfold Source.R
    rw [AEMeasurable.map_map_of_aemeasurable hw.aemeasurable hT',
      AEMeasurable.map_map_of_aemeasurable hw.aemeasurable hT]
    exact Measure.map_congr (Eventually.of_forall fun ω => (hsame ω).1.symm)
  refine ⟨?_, ?_⟩
  · -- the clause
    have h0 : FlowClause p (onSuccess (S.R δ u D)) s := flowClause_of_movingLaw hρκ
    have h1 : FlowClause p ((S.R δ u D).map (withField 0)) s := by
      obtain ⟨ρ1, κ1, a, b, c, d1⟩ := h0
      refine ⟨ρ1, κ1, a, b, fun A B hA hB => ?_, d1⟩
      have hE : MeasurableSet {x : OuterTrial | ((x.data, pr x.crossing s) ∈ A ∧ pr x.crossing (!s) ∈ B) ∧
          x.test = true} := by
        refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) measurableSet_trial_test
        · exact (measurable_trial_data.prodMk ((measurable_pr s).comp measurable_trial_crossing)) hA
        · exact ((measurable_pr (!s)).comp measurable_trial_crossing) hB
      rw [← c A B hA hB, Measure.map_apply hw hE]
      unfold onSuccess
      rw [Measure.restrict_apply' measurableSet_trial_test]
      congr 1
      ext x
      simp [withField]
    have h2 : FlowClause p (S.R δ' u D) s := by
      rw [← hRR] at h1
      obtain ⟨ρ1, κ1, a, b, c, d1⟩ := h1
      refine ⟨ρ1, κ1, a, b, fun A B hA hB => ?_, d1⟩
      have hE : MeasurableSet {x : OuterTrial | ((x.data, pr x.crossing s) ∈ A ∧ pr x.crossing (!s) ∈ B) ∧
          x.test = true} := by
        refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) measurableSet_trial_test
        · exact (measurable_trial_data.prodMk ((measurable_pr s).comp measurable_trial_crossing)) hA
        · exact ((measurable_pr (!s)).comp measurable_trial_crossing) hB
      rw [← c A B hA hB, Measure.map_apply hw hE]
      rfl
    refine flowClause_of_restrict ?_ h2
    unfold onSuccess
    rw [Measure.restrict_restrict measurableSet_trial_test, inter_self]
  -- the domination
  obtain ⟨hρfin, hκp, hae, heq, hfl⟩ := hρκ
  have hfmz : Measurable fun z : Seen => (z.1, z.2.2) := measurable_fst.prodMk measurable_snd.snd
  set y : Seen → Held := fun z => (z.1.outer, z.1, z.2.1) with hy
  have hym : Measurable y := (measurable_outer.comp measurable_fst).prodMk (measurable_fst.prodMk measurable_snd.fst)
  -- the restricted moving kernel
  set r0 : Seen → Measure Curve := fun z => (κ (z.1, z.2.2)).restrict (Tests z.1 z.2.2 (!s)) with hr0
  have hr0ae : AEMeasurable r0 ρ := hae.comp_measurable hfmz
  set r1 : Seen → Measure Curve := hr0ae.mk r0 with hr1
  have hr1m : Measurable r1 := hr0ae.measurable_mk
  set r : Kernel Seen Curve :=
    ⟨fun z => if r1 z univ ≤ 1 then r1 z else 0,
      Measurable.ite (measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hr1m) measurable_const)
        hr1m measurable_const⟩ with hr
  have : IsFiniteKernel r := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun z => ?_⟩⟩
    change (if r1 z univ ≤ 1 then r1 z else 0) univ ≤ 1
    split_ifs with h
    · exact h
    · simp
  have hr_eq : ∀ᵐ z ∂ρ, r z = r0 z := by
    filter_upwards [hr0ae.ae_eq_mk] with z hz
    have h1 : r0 z univ ≤ 1 := by
      have := hκp (z.1, z.2.2)
      rw [hr0]
      exact (Measure.restrict_le_self univ).trans prob_le_one
    change (if r1 z univ ≤ 1 then r1 z else 0) = r0 z
    rw [hr1, ← hz, if_pos h1]
  set R0 := onSuccess (S.R δ u D) with hR0
  have hfin0 : IsFiniteMeasure R0 := by rw [hR0]; unfold onSuccess; infer_instance
  set G : OuterTrial → Seen × Curve := fun x => (seenOf s x, pr x.crossing (!s)) with hG
  have hGm : Measurable G := (measurable_seenOf s).prodMk ((measurable_pr (!s)).comp measurable_trial_crossing)
  have hσ : R0.map G = ρ ⊗ₘ r := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply hGm (hA.prod hB), Measure.compProd_apply_prod hA hB, hR0]
    unfold onSuccess
    rw [Measure.restrict_apply' measurableSet_trial_test]
    have h1 : G ⁻¹' (A ×ˢ B) ∩ {x | x.test = true} =
        {x | (seenOf s x ∈ A ∧ pr x.crossing (!s) ∈ B) ∧ x.test = true} := rfl
    rw [h1, heq A B hA hB]
    refine lintegral_congr_ae (ae_restrict_of_ae (hr_eq.mono fun z hz => ?_))
    change _ = r z B
    rw [hz, hr0]
    exact (Measure.restrict_apply hB).symm
  set Pos : Set Seen := {z | 0 < r z univ} with hPos
  have hPosm : MeasurableSet Pos :=
    measurableSet_lt measurable_const (r.measurable_coe MeasurableSet.univ)
  set ν : Measure Held := (ρ.restrict Pos).map y with hν
  have hνfin : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have := hN s
  refine ⟨ν, m s, N s, hνfin, hN s, hmm s, ?_, ?_⟩
  · -- the held datum is good: `ν` has no more null sets than the success law
    have habs : ν ≪ R0.map (heldOf s) := by
      refine Measure.AbsolutelyContinuous.mk fun E hE h0 => ?_
      have hhe : R0.map (heldOf s) = (ρ ⊗ₘ r).map (fun w => y w.1) := by
        rw [← hσ, Measure.map_map (show Measurable (fun w : Seen × Curve => y w.1) from hym.comp measurable_fst) hGm]
        refine Measure.map_congr ?_
        filter_upwards [hsucc] with x hx
        change (x.observation, x.data, pr x.full s) = (x.data.outer, x.data, pr x.full s)
        rw [hx.1]
      rw [hhe, Measure.map_apply (by exact hym.comp measurable_fst) hE] at h0
      have h1 : (fun w : Seen × Curve => y w.1) ⁻¹' E = (y ⁻¹' E) ×ˢ univ := by
        ext w; simp
      rw [h1, Measure.compProd_apply_prod (hym hE) MeasurableSet.univ,
        setLIntegral_eq_zero_iff (hym hE) (r.measurable_coe MeasurableSet.univ)] at h0
      rw [hν, Measure.map_apply hym hE, Measure.restrict_apply (hym hE)]
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [h0] with z hz
      rintro ⟨hzE, hzP⟩
      exact hzP.ne' (hz hzE)
    exact habs.ae_le hheld
  · refine Measure.le_iff.2 fun T hTm => ?_
    -- the field is sampled from `lam` independently of the rest
    have hΦ1 : Measurable fun x : OuterTrial =>
        κ' (x.data, x.full) (Prod.mk (heldOf s x) ⁻¹' T) := by
      have hset : MeasurableSet {a : OuterTrial × PlaneField | (heldOf s a.1, a.2) ∈ T} :=
        (((measurable_heldOf s).comp measurable_fst).prodMk measurable_snd) hTm
      exact Kernel.measurable_kernel_prodMk_left
        (κ := κ'.comap (fun x : OuterTrial => (x.data, x.full))
          (measurable_trial_data.prodMk measurable_trial_full)) hset
    have hLHS' : (onSuccess (S.R δ' u D)).map (fun x => (heldOf s x, x.field)) T =
        ∫⁻ x in {x | x.test = true}, κ' (x.data, x.full) (Prod.mk (heldOf s x) ⁻¹' T) ∂(S.R δ u D) := by
      have hpm : Measurable fun x : OuterTrial => (heldOf s x, x.field) :=
        (measurable_heldOf s).prodMk measurable_trial_field
      have hY : AEMeasurable (fun ω => (S.X ω, S.Γ ω)) S.μ := S.hX.prodMk S.hΓ
      set W : Set ((DirectedPair × (Ray × Ray)) × ℝ) :=
        {a | (d a.1).test = true ∧
          (heldOf s (d a.1), f ((d a.1).data, (d a.1).full) (projIcc 0 1 zero_le_one a.2)) ∈ T} with hW
      have hWm : MeasurableSet W := by
        have hproj : Measurable (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc.measurable
        have h1 : Measurable fun a : (DirectedPair × (Ray × Ray)) × ℝ => d a.1 := hd.comp measurable_fst
        refine MeasurableSet.inter (h1 measurableSet_trial_test) ?_
        refine (((measurable_heldOf s).comp h1).prodMk (hf.comp (((measurable_trial_data.comp h1).prodMk
          (measurable_trial_full.comp h1)).prodMk (hproj.comp measurable_snd)))) hTm
      have h1 : (onSuccess (S.R δ' u D)).map (fun x => (heldOf s x, x.field)) T =
          S.μ.map (fun ω => ((S.X ω, S.Γ ω), S.U ω)) W := by
        rw [Measure.map_apply hpm hTm]
        unfold onSuccess Source.R
        rw [Measure.restrict_apply' measurableSet_trial_test,
          Measure.map_apply_of_aemeasurable hT' ((hpm hTm).inter measurableSet_trial_test),
          Measure.map_apply_of_aemeasurable (hY.prodMk S.hU) hWm]
        refine measure_congr (eventuallyEqSet_iff.2 ?_)
        filter_upwards [hdae] with ω hω
        have h2 : d (S.X ω, S.Γ ω) = withField 0 (S.trial δ' u D ω) := hω.symm.trans (hsame ω).1
        simp only [mem_preimage, mem_inter_iff, mem_setOf_eq, hW, h2]
        constructor
        · rintro ⟨ha, hb⟩
          refine ⟨hb, ?_⟩
          rw [(hsame ω).2.1 hb] at ha
          exact ha
        · rintro ⟨hb, ha⟩
          refine ⟨?_, hb⟩
          rw [(hsame ω).2.1 hb]
          exact ha
      have h3 : (S.μ.map (fun ω => ((S.X ω, S.Γ ω), S.U ω))) W =
          ∫⁻ a, {a | (d a).test = true}.indicator
            (fun a => κ' ((d a).data, (d a).full) (Prod.mk (heldOf s (d a)) ⁻¹' T)) a
              ∂(S.μ.map (fun ω => (S.X ω, S.Γ ω))) := by
        rw [S.noise, Measure.prod_apply hWm]
        refine lintegral_congr fun a => ?_
        by_cases ha : (d a).test = true
        · rw [indicator_of_mem (show a ∈ {a | (d a).test = true} from ha), ← hfmap]
          have hfa : Measurable (f ((d a).data, (d a).full)) := hf.comp (measurable_const.prodMk measurable_id)
          have hE : MeasurableSet (Prod.mk (heldOf s (d a)) ⁻¹' T) := measurable_prodMk_left hTm
          have hproj : Measurable (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc.measurable
          have hvol : (volume.restrict (Ioo (0 : ℝ) 1)).map (projIcc (0 : ℝ) 1 zero_le_one) =
              (volume : Measure unitInterval) := by
            have h01 : volume.restrict (Ioo (0 : ℝ) 1) = volume.restrict unitInterval :=
              Measure.restrict_congr_set Ioo_ae_eq_Icc
            have hcoe : (volume : Measure unitInterval).map Subtype.val = volume.restrict unitInterval :=
              (measurePreserving_subtype_coe measurableSet_Icc).map_eq
            rw [h01, ← hcoe, Measure.map_map hproj measurable_subtype_coe]
            have hid : projIcc (0 : ℝ) 1 zero_le_one ∘ Subtype.val = id := by
              funext t
              exact projIcc_val zero_le_one t
            rw [hid, Measure.map_id]
          rw [← hvol, Measure.map_apply hfa hE, Measure.map_apply hproj (hfa hE)]
          congr 1
          ext v
          simp [hW, ha]
        · rw [indicator_of_notMem (show a ∉ {a | (d a).test = true} from ha)]
          have : Prod.mk a ⁻¹' W = ∅ := eq_empty_of_forall_notMem fun v hv => ha hv.1
          rw [this, measure_empty]
      have hΨ : Measurable fun x : OuterTrial => {x : OuterTrial | x.test = true}.indicator
          (fun x => κ' (x.data, x.full) (Prod.mk (heldOf s x) ⁻¹' T)) x :=
        hΦ1.indicator measurableSet_trial_test
      rw [h1, h3, ← lintegral_indicator measurableSet_trial_test]
      have h4 : (S.μ.map (fun ω => (S.X ω, S.Γ ω))).map d = (S.R δ u D).map (withField 0) := by
        rw [AEMeasurable.map_map_of_aemeasurable hd.aemeasurable hY]
        unfold Source.R
        rw [AEMeasurable.map_map_of_aemeasurable hw.aemeasurable hT]
        exact Measure.map_congr (hdae.mono fun ω h => h.symm)
      have h5 : ∫⁻ x, {x : OuterTrial | x.test = true}.indicator
          (fun x => κ' (x.data, x.full) (Prod.mk (heldOf s x) ⁻¹' T)) x ∂((S.R δ u D).map (withField 0)) =
          ∫⁻ x, {x : OuterTrial | x.test = true}.indicator
            (fun x => κ' (x.data, x.full) (Prod.mk (heldOf s x) ⁻¹' T)) x ∂(S.R δ u D) := by
        rw [lintegral_map hΨ hw]
        rfl
      rw [← h5, ← h4, lintegral_map hΨ hd]
      rfl
    -- the success law is read through the moving law and then bounded by the Gaussian law
    set Φ : Seen × Curve → ℝ≥0∞ := fun w =>
      lam (w.1.1, pairAt s w.1.2.2 w.2) (Prod.mk (y w.1) ⁻¹' T) with hΦ
    have hΦm : Measurable Φ := by
      have hq : Measurable fun w : Seen × Curve => (w.1.1, pairAt s w.1.2.2 w.2) :=
        measurable_fst.fst.prodMk ((measurable_pairAt s).comp (measurable_fst.snd.snd.prodMk measurable_snd))
      have hset : MeasurableSet {a : (Seen × Curve) × PlaneField | (y a.1.1, a.2) ∈ T} :=
        ((hym.comp measurable_fst.fst).prodMk measurable_snd) hTm
      exact Kernel.measurable_kernel_prodMk_left (κ := lam.comap _ hq) hset
    have h1 : ∫⁻ x in {x | x.test = true}, κ' (x.data, x.full) (Prod.mk (heldOf s x) ⁻¹' T) ∂(S.R δ u D) =
        ∫⁻ w, Φ w ∂(ρ ⊗ₘ r) := by
      rw [← hσ, lintegral_map hΦm hGm]
      change ∫⁻ x, κ' (x.data, x.full) (Prod.mk (heldOf s x) ⁻¹' T) ∂ R0 = _
      refine lintegral_congr_ae ?_
      filter_upwards [hsucc] with x hx
      have h2 : y (seenOf s x) = heldOf s x := by
        change (x.data.outer, x.data, pr x.full s) = (x.observation, x.data, pr x.full s)
        rw [hx.1]
      change lam (x.data, g (x.data, x.full)) _ = lam (x.data, pairAt s (pr x.crossing s) (pr x.crossing (!s))) _
      rw [pairAt_pr, ← hx.2]
      change _ = lam (x.data, x.crossing) (Prod.mk (y (seenOf s x)) ⁻¹' T)
      rw [h2]
    have h3 : ∀ᵐ z ∂ρ, ∫⁻ B, Φ (z, B) ∂r z ≤ Pos.indicator (fun z => N s (y z) (Prod.mk (y z) ⁻¹' T)) z := by
      filter_upwards [hr_eq, hbind ρ κ ⟨hρfin, hκp, hae, heq, hfl⟩] with z hz hb
      by_cases hP0 : z ∈ Pos
      · rw [indicator_of_mem hP0]
        have hpos : 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!s)) := by
          have h : 0 < r z univ := hP0
          rwa [hz, hr0, Measure.restrict_apply_univ] at h
        have hfm : Measurable fun B => lam (z.1, pairAt s z.2.2 B) :=
          lam.measurable.comp (measurable_const.prodMk
            ((measurable_pairAt s).comp (measurable_const.prodMk measurable_id)))
        have hE : MeasurableSet (Prod.mk (y z) ⁻¹' T) := measurable_prodMk_left hTm
        rw [← show (κ (z.1, z.2.2)).bind (fun B => lam (z.1, pairAt s z.2.2 B)) = N s (y z) from hb hpos,
          Measure.bind_apply hE hfm.aemeasurable, hz]
        exact setLIntegral_le_lintegral _ _
      · rw [indicator_of_notMem hP0]
        have h0 : r z = 0 := Measure.measure_univ_eq_zero.1 (nonpos_iff_eq_zero.1 (not_lt.1 hP0))
        rw [h0, lintegral_zero_measure]
    have hNT : Measurable fun q : Held => N s q (Prod.mk q ⁻¹' T) := Kernel.measurable_kernel_prodMk_left hTm
    rw [hLHS', h1, Measure.lintegral_compProd hΦm]
    refine (lintegral_mono_ae h3).trans (le_of_eq ?_)
    rw [lintegral_indicator hPosm, Measure.compProd_apply hTm, hν, lintegral_map hNT hym]


/-- `lem:annobserver`, the law of the decorated datum, from the pieces. -/
theorem decorLaw_of_pieces : DecorLaw := by
  intro p P hp hP u hu
  obtain ⟨δ, hm, hf, hg, hdom⟩ := domination_of_pieces p P hp hP u hu
  refine ⟨δ, hm, hf, hg, fun J hJ e S D => ?_⟩
  set R0 := onSuccess (S.R δ u D) with hR0
  have hfin : IsFiniteMeasure R0 := by
    rw [hR0]
    unfold onSuccess Source.R
    infer_instance
  have hR : R0.restrict {x | x.test = true} = R0 := by
    rw [hR0]
    unfold onSuccess
    rw [Measure.restrict_restrict measurableSet_trial_test, inter_self]
  have hT : AEMeasurable (S.trial δ u D) S.μ := trial_measurable p P J hp hP u hu hJ e S δ hm hf D
  have hcode : ∀ᵐ x ∂S.R δ u D, x.test = true → x.success ∧ x.observation.matched p := by
    have h := ae_map_code S.μ (S.trial δ u D) hT trialCode measurable_trialCode
      (fun y => ∀ x : OuterTrial, trialCode x = y → x.test = true → x.success ∧ x.observation.matched p) (by
        filter_upwards [hg J hJ e S] with ω hω x hx ht
        obtain ⟨h0, h1, h2, -⟩ := trialCode_eq hx
        rw [h1] at ht
        rw [h0, h2]
        have hsu : Succeeds e δ u D (S.X ω) (S.Γ ω) := (trial_test _ _ _ _ _ _).1 ht
        have hdg := hω hsu.1
        refine ⟨(trial_success_spec δ u D _ _ (S.U ω) hdg.1 hsu).1, ?_⟩
        have ho : (S.trial δ u D ω).observation = obs e δ (S.X ω) (S.Γ ω) := trial_observation _ _ _ _ _ _
        rw [ho]
        exact hdg.2.1)
    filter_upwards [h] with x hx
    exact hx x rfl
  have hall : ∀ᵐ x ∂ R0, x.test = true ∧ x.success ∧ x.observation.matched p := by
    have h1 : ∀ᵐ x ∂ R0, x.test = true := by
      rw [hR0]
      exact ae_restrict_mem measurableSet_trial_test
    have h2 : ∀ᵐ x ∂ R0, x.test = true → x.success ∧ x.observation.matched p := by
      rw [hR0]
      exact ae_restrict_of_ae hcode
    filter_upwards [h1, h2] with x a b
    exact ⟨a, b a⟩
  refine ⟨fun s => ?_, hall.mono fun x hx => hx.2.2⟩
  obtain ⟨hfl, ν, m, N, hν, hN, hmm, hae, hle⟩ := hdom J hJ e S D s hT
  obtain ⟨Q, h1, h2, h3⟩ := complete p s R0 hR (hall.mono fun x hx => ⟨hx.1, hx.2.1⟩) ν m N hmm hae hle
  exact ⟨Q, h1, h2, h3, flowClause_of_restrict (hR.trans h3.symm) hfl⟩

#print axioms decorLaw_of_pieces
#print axioms domination_of_pieces

end IGBlueprint.E3
