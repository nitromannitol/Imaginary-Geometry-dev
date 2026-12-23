import IGBlueprint.Lib.N72_4FinUseRis
import IGBlueprint.Lib.N66_1FinRCar

/-!
# Node 72.4: the restarts of a probe (proof of `Rst`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

attribute [-instance] curveTopology

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_4Fin.Use
open IGBlueprint.Lib.N62_8Fin (Carrier Sample)

/-- A property of almost every stage with its field holds for almost every sample. -/
theorem ae_stage {k h h' : ℝ} (hk : flowing k) (hw : (Word.adjacent h h').ready) {S : Set Sample} (hS : Carrier k S) {p : Stage → HField → Prop}
    (hp : ∀ᵐ x ∂coupled k (.adjacent h h'), p x.1 x.2) : ∀ᵐ u ∂paired k (.adjacent h h'), ∃ X : Stage, X.path = u.1 ∧ p X u.2 := by
  set W := Word.adjacent h h' with hW
  set N := toMeasurable (coupled k W) {x | ¬ p x.1 x.2} with hN
  have hN0 : coupled k W N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hp
  set E : Set (Word × (Stage × HField)) := {x | x.1 ∈ Shp h h' → cd x.1 = ((0:ℝ), (0:ℝ)) → x.2 ∉ N} with hEd
  have hE : MeasurableSet E := by
    have e : E = {x | x.1 ∈ Shp h h'}ᶜ ∪ ({x | cd x.1 = ((0:ℝ), (0:ℝ))}ᶜ ∪ {x | x.2 ∈ N}ᶜ) := by
      ext x; simp only [hEd, mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
    rw [e]
    exact (measurable_fst measurable_shp).compl.union (((measurable_cd.comp measurable_fst) (measurableSet_singleton _)).compl.union
      (measurable_snd (measurableSet_toMeasurable _ _)).compl)
  obtain ⟨C, -, hC, hC'⟩ := N66_1Fin.exists_stage_carrier hk hE (fun w _ => by
    by_cases h1 : w ∈ Shp h h' ∧ cd w = ((0:ℝ), (0:ℝ))
    · have e : w = W := by have := shp_tw h1.1; rwa [h1.2, tw_zero] at this
      subst e
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx _ _ using hx
    · exact ae_of_all _ fun x a b => absurd ⟨a, b⟩ h1) hS
  filter_upwards [hC.2.2 W hw] with u hu
  obtain ⟨X, h1, h2⟩ := hC' _ hu
  refine ⟨X, h1, ?_⟩
  have h3 := tw_shp (h := h) (h' := h') (a := 0) (b := 0)
  rw [tw_zero] at h3
  have h4 := h2 h3.1 h3.2
  by_contra hn
  exact h4 (subset_toMeasurable _ _ hn)

/-- **Fact (ii).** Almost every sample of the flat word is `Fine`. -/
theorem rst : Rst := by
  refine ⟨1000, by norm_num, fun k h T hk hw hT => ?_⟩
  obtain ⟨U, S, hU, hS, hSU, hST, hcl⟩ := exists_clean hk hT
  have hh : -2 < h := by have := (N42_1Fin.ready_iff.1 hw).2 .left; rwa [N5_3Fin.cum_adjacent _ _ _ le_rfl] at this
  have hh' : -2 < -2 - h := by have := (N42_1Fin.ready_iff.1 hw).2 .right; rwa [N5_3Fin.cum_adjacent _ _ _ le_rfl] at this
  have hl : ∀ᵐ x ∂coupled k (.adjacent h (-2-h)), x.1.life = ⊤ := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun a : Stage => a.life = ⊤) measurable_fst.aemeasurable ?_
    rw [N15_6.coupled_fst hk.1 hw.1]
    exact N6_3.ae_life_legal hk.1 (Lnd.adj_legal hw)
  filter_upwards [ae_stage (p := fun X G => Good k h (-2-h) S X G ∧ X.life = ⊤) hk hw hS ((ae_good hk hw hS).and hl)] with u hu
  obtain ⟨X, h1, h2, h3⟩ := hu
  have hR := (N62_8Fin.core_facts h2.core).2.1
  obtain ⟨θ, hθ⟩ := exists_th hR h3
  have D : Dat k h (-2-h) U S X u.2 θ := ⟨hU, hSU, hcl, hh, hh', h2, h3, hθ⟩
  rw [← h1]
  refine ⟨fun z R f hR hf t ht hs => (D.start hR hf ht hs).mono hST fun _ _ _ _ h => h, fun z R f hR hf t ht hc hs => ?_, fun z R f hR hf t ht hl hs a₁ ha => ?_⟩
  · obtain ⟨η, h4, h5, h6⟩ := D.land hR hf ht hc hs
    exact ⟨η, h4, h5, fun b hb hl => (h6 b hb hl).mono hST fun _ _ _ _ h => h⟩
  · obtain ⟨a, h4, W, h5⟩ := D.rise hR hf ht hl hs ha
    exact ⟨a, h4, W, h5.mono hST fun _ _ _ _ h => h⟩

end IGBlueprint.Lib.N72_4Fin

