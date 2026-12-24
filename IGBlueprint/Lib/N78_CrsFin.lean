import IGBlueprint.Lib.N78_1FinWrdB
import IGBlueprint.Lib.N78_CrsFinMap

/-!
# 78.1: `crossing_select`

On success the crossing pair of the trial is a Borel function of its cut and its two paths, the same one for all decorations, sources and depths, and the
recorded observation is that of the cut. `select_ae` has no hypothesis on the decoration; `crossing_select` has the words of `MovingLaw.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_CrsFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3

attribute [-instance] IGBlueprint.curveTopology

/-- The trial on success. -/
theorem trial_read {g : AnnularCut × DirectedPair → DirectedPair}
    (hg : ∀ (I : AnnularCut) (x B : DirectedPair), x.1 ∈ properCurves → x.2 ∈ properCurves → I.marked → I.separated → I.stubMark →
      crossProp I x B → B = g (I, x)) (e : Exp) (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray) (v : ℝ) :
    (trialMap e δ u D x γ v).test = true → (trialMap e δ u D x γ v).observation = (trialMap e δ u D x γ v).data.outer ∧
      (trialMap e δ u D x γ v).crossing = g ((trialMap e δ u D x γ v).data, (trialMap e δ u D x γ v).full) := by
  unfold trialMap
  split_ifs with h
  · intro _
    have hI : cutProp (obs e δ x γ) x _ (cut (obs e δ x γ) x _) := Classical.epsilon_spec h.2.2.1.2.2.1
    obtain ⟨ho, -, -, h1, h2, h3, hB⟩ := hI
    exact ⟨ho.symm, hg _ x _ h.1.1 h.1.2.1 h1 h2 h3 (Classical.epsilon_spec hB)⟩
  · intro h
    exact absurd h (by simp [badTrial])

theorem trial_meas : Measurable fun T : OuterTrial => (T.observation, T.data, T.auxiliary, T.crossing, T.full, T.field, T.test) :=
  comap_measurable _

theorem test_meas : MeasurableSet {x : OuterTrial | x.test = true} := trial_meas.snd.snd.snd.snd.snd.snd (measurableSet_singleton true)

theorem select_meas {g : AnnularCut × DirectedPair → DirectedPair} (hg : Measurable g) :
    MeasurableSet {x : OuterTrial | x.observation = x.data.outer ∧ x.crossing = g (x.data, x.full)} := by
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have : StandardBorelSpace OuterObservation := Root802.outer_standard
  have h := trial_meas
  exact (measurableSet_eq_fun h.fst (Piece.measurable_outer.comp h.snd.fst)).inter
    (measurableSet_eq_fun h.snd.snd.snd.fst (hg.comp (h.snd.fst.prodMk h.snd.snd.snd.snd.fst)))

/-- One map for all decorations, sources and depths. -/
theorem select_ae : ∃ g : AnnularCut × DirectedPair → DirectedPair, Measurable g ∧
    ∀ (p : PairParameters) (J : Measure DirectedPair) (e : Exp) (S : Source p J e) (δ : Decor) (u D : ℝ), AEMeasurable (S.trial δ u D) S.μ →
      ∀ᵐ x ∂onSuccess (S.R δ u D), x.observation = x.data.outer ∧ x.crossing = g (x.data, x.full) := by
  obtain ⟨g, hgm, hg⟩ := exists_cross
  refine ⟨g, hgm, fun p J e S δ u D hT => ?_⟩
  refine (ae_restrict_iff' test_meas).2 ?_
  have hs : MeasurableSet {x : OuterTrial | x ∈ {x : OuterTrial | x.test = true} →
      x.observation = x.data.outer ∧ x.crossing = g (x.data, x.full)} := by
    have e : {x : OuterTrial | x ∈ {x : OuterTrial | x.test = true} → x.observation = x.data.outer ∧ x.crossing = g (x.data, x.full)} =
        {x : OuterTrial | x.test = true}ᶜ ∪ {x : OuterTrial | x.observation = x.data.outer ∧ x.crossing = g (x.data, x.full)} := by
      ext x; exact imp_iff_not_or
    rw [e]
    exact test_meas.compl.union (select_meas hgm)
  exact (ae_map_iff hT hs).2 (Eventually.of_forall fun ω => trial_read hg e δ u D (S.X ω) (S.Γ ω) (S.U ω))

end IGBlueprint.Lib.N78_CrsFin

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-- **`crossing_select`**, in the words of `MovingLaw.lean`. -/
theorem crossing_select (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∃ g : AnnularCut × DirectedPair → DirectedPair, Measurable g ∧
      ∀ (δ : Decor), (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ →
        ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
          AEMeasurable (S.trial δ u D) S.μ →
          ∀ᵐ x ∂onSuccess (S.R δ u D), x.observation = x.data.outer ∧ x.crossing = g (x.data, x.full) := by
  obtain ⟨g, hg, h⟩ := Lib.N78_CrsFin.select_ae
  exact ⟨g, hg, fun δ _ _ _ J _ e S D hT => h p J e S δ u D hT⟩

end IGBlueprint.E3
