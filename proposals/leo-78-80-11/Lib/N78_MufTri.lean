import IGBlueprint.Lib.N78_MufTxt
import IGBlueprint.Lib.N78_MufGlu
import IGBlueprint.Lib.N78_MufMix
import IGBlueprint.Lib.N78_TrlFin
import IGBlueprint.Lib.N78_CrsFin

/-!
# Node 78.1: the trial on success, read from the paths and the rays

What is needed for the assembly of `FreePieces`: the clauses of the cut and the crossing on success, the measurability of the data and the crossing in the
paths and the rays alone, and pull backs under a.e. measurable maps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Muf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3

attribute [-instance] IGBlueprint.curveTopology

theorem null_pull {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {f : X → Y} (hf : AEMeasurable f μ) {E : Set Y}
    (hE : NullMeasurableSet E (μ.map f)) : NullMeasurableSet (f ⁻¹' E) μ := by
  obtain ⟨E', -, hm, he⟩ := hE.exists_measurable_superset_ae_eq
  refine (hf.nullMeasurableSet_preimage hm).congr ?_
  exact (ae_of_ae_map hf he).mono fun x hx => hx

theorem lintegral_pull {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {f : X → Y} (hf : AEMeasurable f μ) {E : Set Y}
    (hE : NullMeasurableSet E (μ.map f)) {g : Y → ℝ≥0∞} (hg : AEMeasurable g ((μ.map f).restrict E)) :
    ∫⁻ x in f ⁻¹' E, g (f x) ∂μ = ∫⁻ y in E, g y ∂μ.map f := by
  rw [← lintegral_indicator₀ hE, ← lintegral_indicator₀ (null_pull hf hE), lintegral_map' ((aemeasurable_indicator_iff₀ hE).2 hg) hf]
  rfl

variable {e : Exp} {δ : Decor} {u D : ℝ}

/-- The part of a trial which does not see the field. -/
def red (x : OuterTrial) : AnnularCut × DirectedPair × Bool := (x.data, x.crossing, x.test)

theorem measurable_red : Measurable red := measurable_trial_data.prodMk (measurable_trial_crossing.prodMk N78_CrsFin.trial_meas.snd.snd.snd.snd.snd.snd)

theorem red_field (x : DirectedPair) (γ : Ray × Ray) (v : ℝ) : red (trialMap e δ u D x γ v) = red (trialMap e δ u D x γ 0) := by
  unfold trialMap
  split_ifs <;> rfl

theorem cxW_field (j : Bool) (x : DirectedPair) (γ : Ray × Ray) (v : ℝ) : cxW j (trialMap e δ u D x γ v) = wOf e δ u D j x γ :=
  congrArg (fun r : AnnularCut × DirectedPair × Bool => (r.1, pr r.2.1 j)) (red_field x γ v)

theorem test_iff (x : DirectedPair) (γ : Ray × Ray) (v : ℝ) : (trialMap e δ u D x γ v).test = true ↔ Succeeds e δ u D x γ := by
  unfold trialMap
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h' => absurd h' (by simp [badTrial]), fun h' => absurd h' h⟩

/-- What is asked of a trial. -/
def Facts (o : OuterObservation) (x : DirectedPair) (s : ℝ) (T : OuterTrial) : Prop :=
  T.data.outer = o ∧ T.data.stub = orderedPrefix x.1 s ∧ T.data.time = s ∧ T.data.marked ∧ T.data.separated ∧ T.data.stubMark ∧
    crossProp T.data x T.crossing ∧ T.full = x

theorem facts_good {o : OuterObservation} {x : DirectedPair} {s : ℝ} {I : AnnularCut} (h : cutProp o x s I) (γ : Ray × Ray) (v : ℝ) :
    Facts o x s (goodTrial e δ I x γ v) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, hB⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, Classical.epsilon_spec hB, rfl⟩

theorem deep_cut {o : OuterObservation} {x : DirectedPair} {k : ℕ} (h : DeepCut u D o x k) :
    cutProp o x (u - (k : ℝ)) (cut o x (u - (k : ℝ))) := Classical.epsilon_spec h.2.1.2.2.1

theorem suc_facts' {x : DirectedPair} {γ : Ray × Ray} (h : Succeeds e δ u D x γ) (v : ℝ) :
    ∀ o, o = obs e δ x γ → ∀ k, k = cutLevel u D o → Facts o x (u - (k : ℝ)) (trialMap e δ u D x γ v) := by
  rintro o rfl k rfl
  have a := facts_good (e := e) (δ := δ) (deep_cut h.2) γ v
  unfold trialMap
  rw [dite_eq_left h]
  exact a

/-- The clauses on success. -/
theorem suc_facts {x : DirectedPair} {γ : Ray × Ray} (h : Succeeds e δ u D x γ) (v : ℝ) :
    Facts (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ)) (trialMap e δ u D x γ v) := suc_facts' h v _ rfl _ rfl

/-- What a hit asks of the observation, the data with the held crossing, and the held path. -/
def HitAt (u D : ℝ) (j : Bool) (k m : ℕ) (o : OuterObservation) (w : AnnularCut × Curve) (A : Curve) : Prop :=
  cutLevel u D o = k ∧ (j = true → o.region ⊆ pt '' Metric.ball 0 1) ∧ m ∈ lensIdx A ∧
    ∃ D₀ ∈ w.1.disks w.2 (!j), (closure D₀.U ∩ w.1.oneEdge).Nonempty ∧ w.1.logPoint (value D₀.enter) = lensGate A m

theorem hit_iff {j : Bool} {k m : ℕ} {x : DirectedPair} {γ : Ray × Ray} :
    Hit e δ u D j k m x γ ↔ Succeeds e δ u D x γ ∧ HitAt u D j k m (obs e δ x γ) (wOf e δ u D j x γ) (pr x j) := Iff.rfl

theorem obs_same {j : Bool} {x y : DirectedPair} {γ : Ray × Ray} (hx : Succeeds e δ u D x γ) (hy : Succeeds e δ u D y γ)
    (hw : wOf e δ u D j y γ = wOf e δ u D j x γ) : obs e δ y γ = obs e δ x γ := by
  have h1 : (wOf e δ u D j x γ).1.outer = obs e δ x γ := (suc_facts hx 0).1
  have h2 : (wOf e δ u D j y γ).1.outer = obs e δ y γ := (suc_facts hy 0).1
  rw [← h1, ← h2, hw]

/-- A hit is read from the success, the data and the held path. -/
theorem hit_move {j : Bool} {k m : ℕ} {x y : DirectedPair} {γ : Ray × Ray} (hx : Succeeds e δ u D x γ) (hy : Succeeds e δ u D y γ)
    (hw : wOf e δ u D j y γ = wOf e δ u D j x γ) (hp : pr y j = pr x j) (h : Hit e δ u D j k m x γ) : Hit e δ u D j k m y γ := by
  have h1 := (hit_iff.1 h).2
  rw [← obs_same hx hy hw, ← hw, ← hp] at h1
  exact hit_iff.2 ⟨hy, h1⟩

/-- The data and the crossing are measurable in the paths and the rays. -/
theorem red_aem {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) (hu : SingleTips P u)
    (hδ : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (κ : Kernel DirectedPair (Ray × Ray)) [IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) (D : ℝ) :
    AEMeasurable (fun q : DirectedPair × (Ray × Ray) => red (trialMap e δ u D q.1 q.2 0)) (P ⊗ₘ κ) := by
  have : IsProbabilityMeasure P := hP.1
  have h := trialMap_aem N78_TrlFin.baseMeas N78_TrlFin.auxMeas N78_TrlFin.cutGoodMeas N78_TrlFin.cutMeas N78_TrlFin.crossingMeas N78_TrlFin.auxTrialMeas u hu
    (e := e) (κ := κ) ⟨hp, hP, inferInstance, hκ⟩ δ hδ hf D
  have h1 := (measurable_red.comp_aemeasurable h).prod_swap
  obtain ⟨g, hg, he⟩ := h1
  have h2 := Measure.ae_ae_of_ae_prod he
  have hne : (volume.restrict (Ioo (0 : ℝ) 1)) ≠ 0 := fun h0 => by
    have := congrArg (fun μ : Measure ℝ => μ univ) h0
    simp at this
  have : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot := ae_neBot.2 hne
  obtain ⟨v, hv⟩ := h2.exists
  exact ⟨fun q => g (v, q), hg.comp measurable_prodMk_left, hv.mono fun q hq => (red_field q.1 q.2 v).symm.trans hq⟩

end IGBlueprint.Lib.N78_Muf
