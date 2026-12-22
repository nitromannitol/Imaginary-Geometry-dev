import IGBlueprint.Lib.N8_1StageAlign
import IGBlueprint.Lib.N8_2CutMeas

/-!
# Node 8.3, piece P1: node 8.1 with no split, made exact on completion
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_3

open IGBlueprint IGBlueprint.Lib.N8_1StageAlign

/-- With no split, the couplings of node 8.1 can be taken equal on walks which do not stop. -/
theorem exact81 (k : ℝ) (hk : ordinary k) (w : Word) (v : ℕ → Word) (hm : Moving w v)
    (hd : ∀ x, ¬ SplitAt w v x) :
    ∃ (J : ℕ → Measure (Stage × Stage)) (ε : ℕ → ℝ),
      JoinedStages k w v J ∧ Tendsto ε atTop (𝓝 0) ∧
      HighProb J (fun n p => AlignAt w (v n) (ε n) p.1 p.2 ∧
        (p.1.life = ⊤ → p.2.η = p.1.η ∧ p.2.W = p.1.W)) := by
  obtain ⟨J, ε, hJ, hε, hHP⟩ :=
    n8_1_clause1_exact hk hm (fun x hx => absurd hx (hd x))
  refine ⟨J, ε, hJ, hε, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hHP
    (fun _ => bot_le) (fun n => ?_)
  have h1 : J n (Prod.fst ⁻¹' N4_6Gen.Genᶜ) = 0 := by
    refine le_antisymm ((Measure.le_map_apply measurable_fst.aemeasurable _).trans ?_) zero_le
    rw [(hJ n).1]
    exact (ae_iff.1 (N8_2Arc.ae_gen_stageLaw hk.1 hm.1.1)).le
  have h2 : J n (Prod.snd ⁻¹' N4_6Gen.Genᶜ) = 0 := by
    refine le_antisymm ((Measure.le_map_apply measurable_snd.aemeasurable _).trans ?_) zero_le
    rw [(hJ n).2]
    exact (ae_iff.1 (N8_2Arc.ae_gen_stageLaw hk.1 (hm.2.1 n).1)).le
  have hsub : {p : Stage × Stage | ¬ (AlignAt w (v n) (ε n) p.1 p.2 ∧
        (p.1.life = ⊤ → p.2.η = p.1.η ∧ p.2.W = p.1.W))} ⊆
      {p | ¬ (AlignAt w (v n) (ε n) p.1 p.2 ∧
        (p.1.life = ⊤ → ∀ q : ℚ, p.2.η (q : ℝ).toNNReal = p.1.η (q : ℝ).toNNReal ∧
          p.2.W (q : ℝ).toNNReal = p.1.W (q : ℝ).toNNReal))} ∪
        (Prod.fst ⁻¹' N4_6Gen.Genᶜ ∪ Prod.snd ⁻¹' N4_6Gen.Genᶜ) := by
    rintro ⟨a, b⟩ hx
    by_contra hcon
    rw [mem_union, mem_union, not_or, not_or] at hcon
    obtain ⟨hq, ha, hb⟩ := hcon
    replace hq := not_not.1 hq
    replace ha : a ∈ N4_6Gen.Gen := not_not.1 ha
    replace hb : b ∈ N4_6Gen.Gen := not_not.1 hb
    refine hx ⟨hq.1, fun htop => ?_⟩
    have hd : DenseRange fun q : ℚ => (q : ℝ).toNNReal :=
      (show Function.Surjective Real.toNNReal from
        fun x => ⟨x, Real.toNNReal_coe⟩).denseRange.comp
        Rat.denseRange_cast continuous_real_toNNReal
    exact ⟨hd.equalizer hb.1.1.2.2 ha.1.1.2.2 (funext fun q => (hq.2 htop q).1),
      hd.equalizer hb.1.1.1 ha.1.1.1 (funext fun q => (hq.2 htop q).2)⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add le_rfl ((measure_union_le _ _).trans (by rw [h1, h2, add_zero]))).trans ?_
  rw [add_zero]

end IGBlueprint.Lib.N8_3
