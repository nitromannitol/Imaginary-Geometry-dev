import InteractingSLE.Spec.Restart.StoppedCont
import InteractingSLE.Spec.Coupling.Assembly11
import InteractingSLE.Spec.Sec2.Assembly2Entr
import IGBlueprint.Lib.N2_3Stage
import IGBlueprint.Lib.StageLaw

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-! # Node 20.2: transfer of a history event through a Galmarino stop

The printed low case of node 20.2 (IG.tex 8690-8701) reads two chordal statements (landing at the
force point, Lemma overshoot; screening, Lemma bandcontacts) inside a window stopped at a rule. The
transfer step is the same for both: an event of killed dyadic histories which holds almost surely
for the history of every full integrated evolution killed at its rule stop `R ∧ ζ₀` holds almost
surely for the history of any stopped evolution with that rule stop
(`ae_killedHistory_mem_of_stop`).

The proof is Leo's stopped continuation (`StoppedCont.stoppedContinuationStatement`) followed by the
identification of the killed history laws (`StoppedExtendWF.map_killedHistory_eq_of_continuation`),
with the reference evolution of `exists_isIntegratedSLEEvolution_assembled`. -/

namespace IGBlueprint.Lib.N20_2

open InteractingSLE InteractingSLE.LawUnique InteractingSLE.Restart

universe u

variable {nL nR : ℕ} {κ : ℝ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
  {ρR : Fin nR → ℝ}

/-- The history of a full evolution killed at its rule stop `R ∧ ζ₀`. -/
def stopRuleHist {Ω₀ : Type*} (R : HistorySpace nL nR → ℝ≥0∞) (W₀ : ℝ≥0 → Ω₀ → ℝ)
    (VL₀ : Fin nL → ℝ≥0 → Ω₀ → ℝ) (VR₀ : Fin nR → ℝ≥0 → Ω₀ → ℝ) (ζ₀ : Ω₀ → ℝ≥0∞) (ω₀ : Ω₀) :
    HistorySpace nL nR :=
  killedHistory W₀ VL₀ VR₀ (fun ω => min (R (killedHistory W₀ VL₀ VR₀ ζ₀ ω)) (ζ₀ ω)) ω₀

/-- **Transfer of a history event through a Galmarino stop.** An event of killed histories that
holds almost surely for every full integrated evolution killed at its rule stop holds almost surely
for the history of a stopped evolution whose stop is the rule of its own killed history. -/
theorem ae_killedHistory_mem_of_stop (hκ : 0 < κ) (hF : IsOrderedForceWord xL xR)
    {R : HistorySpace nL nR → ℝ≥0∞} (hRm : Measurable R)
    (hRg : StoppedExtendWF.IsHistGalmarino R) {S : Set (HistorySpace nL nR)} (hS : MeasurableSet S)
    (href : ∀ {Ω₀ : Type} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
      {𝓕₀ : Filtration ℝ≥0 mΩ₀} {W₀ : ℝ≥0 → Ω₀ → ℝ} {VL₀ : Fin nL → ℝ≥0 → Ω₀ → ℝ}
      {VR₀ : Fin nR → ℝ≥0 → Ω₀ → ℝ} {B₀ : ℝ≥0 → Ω₀ → ℝ} {ζ₀ : Ω₀ → ℝ≥0∞},
      IsIntegratedSLEEvolution κ xL xR ρL ρR P₀ 𝓕₀ W₀ VL₀ VR₀ B₀ ζ₀ →
      ∀ᵐ ω₀ ∂P₀, stopRuleHist R W₀ VL₀ VR₀ ζ₀ ω₀ ∈ S)
    {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {V : Ω → ℝ≥0∞}
    (hE : Sec2.IsSLEEvolutionUpTo κ xL xR ρL ρR P 𝓕 W VL VR B V)
    (hc : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (T : ℝ≥0∞) = V ω →
      ContinuousOn (fun t => (W t ω, fun i => VL i t ω, fun j => VR j t ω)) (Iic T))
    (hV : ∀ᵐ ω ∂P, V ω = R (killedHistory W VL VR V ω)) :
    ∀ᵐ ω ∂P, killedHistory W VL VR V ω ∈ S := by
  obtain ⟨Ω₀, m₀, P₀, hP₀, 𝓕₀, W₀, VL₀, VR₀, B₀, ζ₀, hE₀⟩ :=
    exists_isIntegratedSLEEvolution_assembled (ρL := ρL) (ρR := ρR) hκ hF
  obtain ⟨Ω', mΩ', P', hP', π, hπ, 𝓕', W', VL', VR', B', ζ', hπP, hE', hag⟩ :=
    StoppedCont.stoppedContinuationStatement hκ xL xR ρL ρR hF P 𝓕 W VL VR B V hE hc
  have hX : IsMeasurableKilledDriving W VL VR V :=
    Coupling.isMeasurableKilledDriving_of_adaptedBefore hE.adapted_W hE.adapted_VL hE.adapted_VR
  have heq := StoppedExtendWF.map_killedHistory_eq_of_continuation hκ hF hRm hRg hX hV
    (hE.ae_path.mono fun ω hp => StoppedExtendWF.continuousOn_state_of_isSLEPathUpTo hp)
    hπ hπP hE' hag hE₀
  have hX₀ := Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hE₀
  have hk : Measurable (killedHistory W VL VR V) := measurable_killedHistory hX
  have hk₀ : Measurable (stopRuleHist R W₀ VL₀ VR₀ ζ₀) :=
    measurable_killedHistory (StoppedExtendWF.isMeasurableKilledDriving_of_le hX₀
      ((hRm.comp (measurable_killedHistory hX₀)).min (measurable_lifetime hX₀))
      (fun ω => min_le_right _ _))
  have h₀ : ∀ᵐ γ ∂(P₀.map (stopRuleHist R W₀ VL₀ VR₀ ζ₀)), γ ∈ S :=
    (ae_map_iff hk₀.aemeasurable hS).2 (href hE₀)
  rw [show P₀.map (stopRuleHist R W₀ VL₀ VR₀ ζ₀) = P.map (killedHistory W VL VR V) from
    heq.symm] at h₀
  exact (ae_map_iff hk.aemeasurable hS).1 h₀

/-! ### The reference event read on the stage law -/

/-- A killed history killed again at the rule `R`. -/
def histKillAt (R : HistorySpace nL nR → ℝ≥0∞) (γ : HistorySpace nL nR) : HistorySpace nL nR :=
  (min (R γ) γ.1, fun p => if (dyadicTime p : ℝ≥0∞) < min (R γ) γ.1 then γ.2 p else 0)

theorem measurable_histKillAt {R : HistorySpace nL nR → ℝ≥0∞} (hRm : Measurable R) :
    Measurable (histKillAt R) := by
  have hm : Measurable fun γ : HistorySpace nL nR => min (R γ) γ.1 := hRm.min measurable_fst
  refine hm.prodMk (measurable_pi_iff.2 fun p => ?_)
  exact Measurable.ite (measurableSet_lt measurable_const hm)
    ((measurable_pi_apply p).comp measurable_snd) measurable_const

theorem stopRuleHist_eq {Ω₀ : Type*} (R : HistorySpace nL nR → ℝ≥0∞) (W₀ : ℝ≥0 → Ω₀ → ℝ)
    (VL₀ : Fin nL → ℝ≥0 → Ω₀ → ℝ) (VR₀ : Fin nR → ℝ≥0 → Ω₀ → ℝ) (ζ₀ : Ω₀ → ℝ≥0∞) (ω₀ : Ω₀) :
    stopRuleHist R W₀ VL₀ VR₀ ζ₀ ω₀ = histKillAt R (killedHistory W₀ VL₀ VR₀ ζ₀ ω₀) := by
  unfold stopRuleHist histKillAt killedHistory
  refine Prod.ext rfl (funext fun p => ?_)
  simp only
  split_ifs with h1 h2
  · rfl
  · exact absurd (h1.trans_le (min_le_right _ _)) h2
  · rfl

/-- **The reference condition from the stage law.** If the stage law of an ordered word puts full
mass on the stages whose history killed at `R` lies in `S`, every integrated evolution of the word
killed at its rule stop has its history in `S` almost surely. -/
theorem ae_stopRuleHist_of_stageLaw {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered)
    {R : HistorySpace w.left.length w.right.length → ℝ≥0∞} (hRm : Measurable R)
    {S : Set (HistorySpace w.left.length w.right.length)} (hS : MeasurableSet S)
    (hst : ∀ᵐ a ∂stageLaw k w, histKillAt R (N2_3.stageHist w a) ∈ S)
    {Ω₀ : Type} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {𝓕₀ : Filtration ℝ≥0 mΩ₀} {W₀ : ℝ≥0 → Ω₀ → ℝ} {VL₀ : Fin w.left.length → ℝ≥0 → Ω₀ → ℝ}
    {VR₀ : Fin w.right.length → ℝ≥0 → Ω₀ → ℝ} {B₀ : ℝ≥0 → Ω₀ → ℝ} {ζ₀ : Ω₀ → ℝ≥0∞}
    (hE₀ : IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR P₀ 𝓕₀ W₀ VL₀ VR₀ B₀ ζ₀) :
    ∀ᵐ ω₀ ∂P₀, stopRuleHist R W₀ VL₀ VR₀ ζ₀ ω₀ ∈ S := by
  have hμ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw)
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hP, hE⟩, -⟩, -, hmap⟩ := hμ
  have := hP
  have hXd : IsMeasurableKilledDriving (fun t ω => (X ω).W t) (fun i t ω => (X ω).left w i t)
      (fun j t ω => (X ω).right w j t) (fun ω => (X ω).life) :=
    N2_3.isMeasurableKilledDriving_of (N2_3.measurable_toDrive.comp hXm)
  have hSt : Measurable (N2_3.stageHist w) :=
    measurable_killedHistory (N2_3.isMeasurableKilledDriving_of N2_3.measurable_toDrive)
  have hQ : MeasurableSet {a : Stage | histKillAt R (N2_3.stageHist w a) ∈ S} :=
    (measurable_histKillAt hRm).comp hSt hS
  -- on the experiment
  have h1 : ∀ᵐ ω ∂e.law, histKillAt R (N2_3.stageHist w (X ω)) ∈ S := by
    rw [← hmap] at hst
    exact (ae_map_iff hXm.aemeasurable hQ).1 hst
  have hX₀ := Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hE₀
  have hk₁ : Measurable fun ω => N2_3.stageHist w (X ω) := hSt.comp hXm
  have hk₀ : Measurable (killedHistory W₀ VL₀ VR₀ ζ₀) := measurable_killedHistory hX₀
  have hS' : MeasurableSet (histKillAt R ⁻¹' S) := measurable_histKillAt hRm hS
  have h2 : ∀ᵐ γ ∂(e.law.map fun ω => N2_3.stageHist w (X ω)), histKillAt R γ ∈ S :=
    (ae_map_iff hk₁.aemeasurable hS').2 h1
  have heq : e.law.map (fun ω => N2_3.stageHist w (X ω)) =
      P₀.map (killedHistory W₀ VL₀ VR₀ ζ₀) :=
    map_killedHistory_eq (Sec4.killedStateLawUnique_of_isOrderedForceWord hk w.ρL w.ρR hw)
      hE hXd hE₀ hX₀
  rw [heq] at h2
  filter_upwards [(ae_map_iff hk₀.aemeasurable hS').1 h2] with ω₀ h
  rw [stopRuleHist_eq]
  exact h

end IGBlueprint.Lib.N20_2
