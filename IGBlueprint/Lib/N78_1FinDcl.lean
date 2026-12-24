import IGBlueprint.Lib.N78_1FinObs
import IGBlueprint.Lib.N78_1FinWrdB
import IGBlueprint.Lib.N21_2GivenChar
import IGBlueprint.Lib.N5_2FinU

/-! Node 78.1: `decor_law` from `DominationC` and `trial_measurable`. The local observation for a held path is the success law plus a remainder of failed trials
which fills the law of (held datum, field) up to `ν ⊗ₘ N`. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable {p : PairParameters} {P J : Measure DirectedPair} {e : Exp}

/-- On the source: the bit is success, and a set bit gives a matched observation. -/
theorem source_good (u : ℝ) (hJ : J = P) (δ : Decor) (hg : GoodOn p P δ) (S : Source p J e) (D : ℝ) :
    ∀ᵐ ω ∂S.μ, ((S.trial δ u D ω).test = true ↔ (S.trial δ u D ω).success) ∧
      ((S.trial δ u D ω).test = true → (S.trial δ u D ω).observation.matched p) := by
  filter_upwards [hg J hJ _ S] with ω hgood
  have ht : (S.trial δ u D ω).test = true ↔ Succeeds e δ u D (S.X ω) (S.Γ ω) := trial_test _ _ _ _ _ _
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · have h1 := ht.1 h
    exact (trial_success_spec δ u D _ _ (S.U ω) (hgood h1.1).1 h1).1
  · rw [ht]
    by_contra hn
    have hbad : S.trial δ u D ω = badTrial e δ (S.X ω) (S.Γ ω) := by
      unfold Source.trial trialMap; rw [dif_neg hn]
    rw [hbad] at h
    exact lt_irrefl (0 : ℝ) h.2.1.2.2.2.1
  · have e1 : (S.trial δ u D ω).observation = obs e δ (S.X ω) (S.Γ ω) := trial_observation _ _ _ _ _ _
    rw [e1]
    exact (hgood (ht.1 h).1).2.1

/-- The same under the law of the trial. -/
theorem law_good (u : ℝ) (hJ : J = P) (δ : Decor) (hg : GoodOn p P δ) (S : Source p J e) (D : ℝ) (hT : AEMeasurable (S.trial δ u D) S.μ) :
    (∀ᵐ x ∂S.R δ u D, (x.test = true ↔ x.success)) ∧ ∀ᵐ x ∂onSuccess (S.R δ u D), x.observation.matched p := by
  have h := ae_map_code S.μ (S.trial δ u D) hT trialCode measurable_trialCode
    (fun y => ∀ x : OuterTrial, trialCode x = y → (x.test = true ↔ x.success) ∧ (x.test = true → x.observation.matched p)) (by
      filter_upwards [source_good u hJ δ hg S D] with ω hω x hx
      obtain ⟨h0, h1, h2, -⟩ := trialCode_eq hx
      rw [h0, h1, h2]
      exact hω)
  unfold onSuccess Source.R
  exact ⟨h.mono fun x hx => (hx x rfl).1, (ae_restrict_iff' measurableSet_trial_test).2 (h.mono fun x hx => (hx x rfl).2)⟩

/-- A failed trial with a given held datum and a given field. -/
def filler (s : Bool) (y : Held × PlaneField) : OuterTrial :=
  ⟨y.1.1, y.1.2.1, (Curve.const pole, Curve.const pole), default, if s then (default, y.1.2.2) else (y.1.2.2, default), y.2, false⟩

theorem measurable_filler (s : Bool) : Measurable (filler s) := by
  refine measurable_comap_iff.2 ?_
  have h1 : Measurable fun y : Held × PlaneField => y.1.2.2 := measurable_fst.snd.snd
  have h2 : Measurable fun y : Held × PlaneField => (if s then (default, y.1.2.2) else (y.1.2.2, default) : DirectedPair) := by
    cases s
    · exact h1.prodMk measurable_const
    · exact measurable_const.prodMk h1
  exact measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk (measurable_const.prodMk (measurable_const.prodMk
    (h2.prodMk (measurable_snd.prodMk measurable_const)))))

theorem filler_read (s : Bool) (y : Held × PlaneField) : (heldOf s (filler s y), (filler s y).field) = y := by
  cases s <;> rfl

theorem const_not_simple (q : Sph) : ¬ (Curve.const q).Simple := fun h => by
  have h1 := Lib.N5_2Fin.run_const (q := q) (F := fun _ => q) fun _ => rfl
  have h2 := h (show (0 : ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩) (show (1 : ℝ) ∈ unitInterval from ⟨zero_le_one, le_rfl⟩)
    ((h1 0 ⟨le_rfl, zero_le_one⟩).trans (h1 1 ⟨zero_le_one, le_rfl⟩).symm)
  exact zero_ne_one h2

/-- **The local observation**, for one finite law `M` of successes. -/
theorem local_of_domination {M : Measure OuterTrial} [IsFiniteMeasure M] (hM : M.restrict {x | x.test = true} = M)
    (hsucc : ∀ᵐ x ∂M, (x.test = true ↔ x.success)) {s : Bool} {ν : Measure Held} [IsFiniteMeasure ν] {m : Held → ℂ → ℝ}
    {N : Kernel Held PlaneField} [IsMarkovKernel N] (hm : Measurable fun z => regular ⊤ (m z)) (hN : ∀ᵐ z ∂ν, HeldGood p z (m z) (N z))
    (hle : M.map (fun x => (heldOf s x, x.field)) ≤ ν ⊗ₘ N) :
    ∃ Q : Measure OuterTrial, OuterTrial.gaussianAfter Q p s ∧ OuterTrial.tested Q ∧ Q.restrict {x | x.test = true} = M := by
  set T : OuterTrial → Held × PlaneField := fun x => (heldOf s x, x.field) with hT
  have hTm : Measurable T := (measurable_heldOf s).prodMk measurable_trial_field
  have hΦ := measurable_filler s
  set Z : Measure (Held × PlaneField) := ν ⊗ₘ N - M.map T with hZ
  have hZa : Z + M.map T = ν ⊗ₘ N := Measure.sub_add_cancel_of_le hle
  set Q : Measure OuterTrial := M + Z.map (filler s) with hQ
  have hQT : Q.map T = ν ⊗ₘ N := by
    rw [hQ, Measure.map_add _ _ hTm, Measure.map_map hTm hΦ, show T ∘ filler s = id from funext (filler_read s), Measure.map_id, add_comm]
    exact hZa
  have hZf : IsFiniteMeasure Z := ⟨lt_of_le_of_lt (Measure.sub_le univ) (measure_lt_top _ _)⟩
  have hQf : IsFiniteMeasure Q := by rw [hQ]; infer_instance
  have hheld : Q.map (heldOf s) = ν := by
    have h1 : Q.map (heldOf s) = (Q.map T).map Prod.fst := (Measure.map_map measurable_fst hTm).symm
    rw [h1, hQT]
    exact Measure.fst_compProd ν N
  have hgood : ∀ᵐ x ∂Q, HeldGood p (heldOf s x) (m (heldOf s x)) (N (heldOf s x)) :=
    ae_of_ae_map (measurable_heldOf s).aemeasurable (hheld.symm ▸ hN)
  have hgiven : Given Q (heldOf s) OuterTrial.field N := by
    refine ⟨(measurable_heldOf s).aemeasurable, measurable_trial_field.aemeasurable, N.measurable.aemeasurable, ae_of_all _ fun z => inferInstance,
      fun A B hA hB => ?_⟩
    have h1 : Q {x | heldOf s x ∈ A ∧ x.field ∈ B} = (Q.map T) (A ×ˢ B) := (Measure.map_apply hTm (hA.prod hB)).symm
    rw [h1, hQT, Measure.compProd_apply_prod hA hB, ← setLIntegral_map hA (N.measurable_coe hB) (measurable_heldOf s), hheld]
  refine ⟨Q, ⟨hgood.mono fun x h => ⟨h.1, h.2.1⟩, fun x => m (heldOf s x), ?_, hgood.mono fun x h => ⟨h.2.2.1, h.2.2.2.1⟩⟩, ?_, ?_⟩
  · have hMm : Measurable fun x : OuterTrial => regular ⊤ (m (heldOf s x)) := hm.comp (measurable_heldOf s)
    refine ⟨hMm.aemeasurable, fun B hB => ?_, fun φ => ?_⟩
    · refine ⟨_, MeasurableSpace.measurableSet_generateFrom ⟨hMm hB, _, ⟨_, hm hB, rfl⟩, ae_of_all _ fun _ => Iff.rfl⟩, ae_of_all _ fun _ => Iff.rfl⟩
    · have hf : Measurable fun h : PlaneField => cis (h φ) :=
        (show Continuous cis from by unfold cis; fun_prop).measurable.comp (LQGMetric.measurable_distOn_apply φ)
      have hc := Lib.N21_2.condExp_readSigma_given (measurable_heldOf s) hgiven hf fun h => le_of_eq (Complex.norm_exp_ofReal_mul_I _)
      filter_upwards [hc, hgood] with x h1 h2
      exact h1.trans (h2.2.2.2.2 φ)
  · refine ae_add_measure_iff.2 ⟨hsucc, ?_⟩
    have hC : MeasurableSet {x : OuterTrial | x.auxiliary = (Curve.const pole, Curve.const pole) ∧ x.test = false} := by
      have := Lib.N1_2.curve_msc
      exact (measurable_trial_coords.snd.snd.fst (measurableSet_singleton _)).inter
        (measurable_trial_coords.snd.snd.snd.snd.snd.snd (measurableSet_singleton false))
    have h1 : ∀ᵐ x ∂Z.map (filler s), x.auxiliary = (Curve.const pole, Curve.const pole) ∧ x.test = false :=
      (ae_map_iff hΦ.aemeasurable hC).2 (ae_of_all _ fun y => ⟨rfl, rfl⟩)
    refine h1.mono fun x hx => iff_of_false (by rw [hx.2]; exact Bool.false_ne_true) fun hs => ?_
    have h2 := (hs.2.2.2.2.2.2.2.2.2.1 false).1
    rw [hx.1] at h2
    exact const_not_simple pole h2
  · rw [hQ, Measure.restrict_add, hM, Measure.restrict_map hΦ measurableSet_trial_test,
      show filler s ⁻¹' {x | x.test = true} = ∅ from eq_empty_of_forall_notMem fun y hy => Bool.false_ne_true hy, Measure.restrict_empty, Measure.map_zero,
      add_zero]

/-- **`decor_law` from `DominationC`.** -/
theorem decorLaw_of (hT : TrialMeas) (hD : ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u →
    DominationC p P u) : DecorLaw := by
  intro p P hp hP u hu
  obtain ⟨δ, hm, hf, hg, hl⟩ := hD p P hp hP u hu
  refine ⟨δ, hm, hf, hg, fun J hJ e S D => ?_⟩
  have hA := hT p P J hp hP u hu hJ e S δ hm hf D
  obtain ⟨h1, h2⟩ := law_good u hJ δ hg S D hA
  refine ⟨fun s => ?_, h2⟩
  obtain ⟨hfl, ν, m, N, hν, hN, hmm, hgood, hle⟩ := hl J hJ e S D s hA
  have hfin : IsFiniteMeasure (onSuccess (S.R δ u D)) := by unfold onSuccess Source.R; infer_instance
  have hMM : (onSuccess (S.R δ u D)).restrict {x | x.test = true} = onSuccess (S.R δ u D) := by
    unfold onSuccess
    rw [Measure.restrict_restrict measurableSet_trial_test, inter_self]
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := local_of_domination hMM (ae_restrict_of_ae h1) hmm hgood hle
  exact ⟨Q, hQ1, hQ2, hQ3, flowClause_of_restrict (hMM.trans hQ3.symm) hfl⟩

end IGBlueprint.E3
