import IGBlueprint.Lib.N78_MweGat
import IGBlueprint.Lib.N78_MweEnt

/-!
# Node 78.1: a hit is an event up to null sets

**`hitMeas`**: `HitMeas`. On success the clauses are read from the data, the held crossing and the held path: the level is the time of the cut, 
the index and the gate are those of `N78_MweGat`, and the last clause is `Ent` at the gate.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N78_Mwe
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Muf

theorem hit_read {e : Exp} {δ : Decor} {u D : ℝ} {j : Bool} {k m : ℕ} {x : DirectedPair} {γ : Ray × Ray} :
    Hit e δ u D j k m x γ ↔ (red (trialMap e δ u D x γ 0)).2.2 = true ∧ (wOf e δ u D j x γ).1.time = u - (k : ℝ) ∧
      m ∈ lensIdx (pr x j) ∧
      ((wOf e δ u D j x γ).1.marked ∧ HeldPath (wOf e δ u D j x γ).1 (wOf e δ u D j x γ).2 (!j)) ∧
        Ent (!j) (wOf e δ u D j x γ).1 (wOf e δ u D j x γ).2 (lensGate (pr x j) m) := by
  rw [hit_iff]
  constructor
  · rintro ⟨h, h1, h3, h4⟩
    obtain ⟨-, -, a3, a4, -, -, a7, -⟩ := suc_facts h 0
    refine ⟨(test_iff x γ 0).2 h, ?_, h3, ⟨a4, ?_⟩, h4⟩
    · rw [← h1]; exact a3
    · refine ⟨pr (trialMap e δ u D x γ 0).crossing (!j), ?_⟩
      cases j <;> exact a7.1.1
  · rintro ⟨h, h1, h3, -, h4⟩
    have h := (test_iff x γ 0).1 h
    obtain ⟨-, -, a3, -, -, -, -, -⟩ := suc_facts h 0
    refine ⟨h, ?_, h3, h4⟩
    have h5 := a3.symm.trans h1
    exact_mod_cast sub_right_injective h5

/-- **A hit is an event up to null sets.** -/
theorem hitMeas : HitMeas := by
  intro p P hp hP u hu δ hδ hf _ e D κ _ hκ j k m
  have : IsProbabilityMeasure P := hP.1
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i2 := std_sph
  have i3 : StandardBorelSpace AnnularCut := Root802.cut_standard
  have hr := red_aem (e := e) (δ := δ) hp hP hu hδ hf κ hκ D
  have hw : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => wOf e δ u D j q.1 q.2) (P ⊗ₘ κ) :=
    (measurable_fst.prodMk ((measurable_pr j).comp measurable_snd.fst) : Measurable fun r : AnnularCut × DirectedPair × Bool => (r.1, pr r.2.1 j)).comp_aemeasurable hr
  have hA : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => pr q.1 j) (P ⊗ₘ κ) := ((measurable_pr j).comp measurable_fst).aemeasurable
  have hF : ∀ᵐ q ∂(P ⊗ₘ κ), Fine (pr q.1 j) := by
    have h : Measure.map Prod.fst (P ⊗ₘ κ) = P := Measure.fst_compProd P κ
    exact ae_of_ae_map measurable_fst.aemeasurable (h.symm ▸ fine_pr hP j)
  have hg := gate_aem hA hF m
  have hcut : Measurable fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force) := comap_measurable _
  have b1 : NullMeasurableSet {q : DirectedPair × (Ray × Ray) | (red (trialMap e δ u D q.1 q.2 0)).2.2 = true} (P ⊗ₘ κ) :=
    hr.nullMeasurableSet_preimage (measurable_snd.snd (measurableSet_singleton true))
  have b2 : NullMeasurableSet {q : DirectedPair × (Ray × Ray) | (wOf e δ u D j q.1 q.2).1.time = u - (k : ℝ)} (P ⊗ₘ κ) :=
    hw.nullMeasurableSet_preimage ((hcut.snd.snd.fst.comp measurable_fst) (measurableSet_singleton _))
  have b4 := idx_null hA hF m
  have b5 := null_pull (hw.prodMk hg) ((ent_ana (!j)).null ((P ⊗ₘ κ).map _))
  refine (b1.inter (b2.inter (b4.inter b5))).congr (.of_forall fun q => propext ?_)
  exact hit_read.symm

end IGBlueprint.Lib.N78_Mwe
