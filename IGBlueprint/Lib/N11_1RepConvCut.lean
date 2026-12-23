import IGBlueprint.Lib.N11_1RepConvDefs
import IGBlueprint.Lib.N9_2Path
import IGBlueprint.Lib.N19_2Geo

/-! # Node 11.1, `Conv`: the trace of a path cut at a level, and the last times -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1Rep

open IGBlueprint
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)

variable {w : Word} {a : Stage} {T τ : ℝ≥0∞}

theorem trace_cut (h : Fine w a) (hT : T ≤ a.life) (p : Sph) :
    p ∈ (cutE a T).trace ↔ (∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ T ∧ pt (a.η t) = p) ∨ (T = ⊤ ∧ p = pole) := by
  obtain ⟨h1, h2, h3, h4⟩ := upS_spec h hT
  rw [← h2, N9_2Path.trace_path h1.gen]
  constructor
  · rintro ⟨u, hu, rfl⟩
    unfold Stage.fromTime
    split_ifs with hu1
    · left
      rcases le_total (((u / (1 - u)).toNNReal : ℝ≥0) : ℝ≥0∞) T with h5 | h5
      · exact ⟨_, h5, by rw [(h4 _ h5).1]⟩
      · have h6 : T ≠ ⊤ := (h5.trans_lt ENNReal.coe_lt_top).ne
        refine ⟨T.toNNReal, ENNReal.coe_toNNReal_le_self, ?_⟩
        rw [h1.gen.2.2.1 _ (h3.le.trans h5), h3, (h4 _ ENNReal.coe_toNNReal_le_self).1]
    · unfold Stage.endPoint
      split_ifs with h5
      · exact Or.inr ⟨h3 ▸ h5, rfl⟩
      · left
        refine ⟨T.toNNReal, ENNReal.coe_toNNReal_le_self, ?_⟩
        rw [h3, (h4 _ ENNReal.coe_toNNReal_le_self).1]
  · rintro (⟨t, ht, rfl⟩ | ⟨ht, rfl⟩)
    · have h5 : (0 : ℝ) < 1 + t := by positivity
      refine ⟨(t : ℝ) / (1 + t), ⟨by positivity, (div_le_one h5).2 (by linarith)⟩, ?_⟩
      have h6 : (t : ℝ) / (1 + t) < 1 := (div_lt_one h5).2 (by linarith)
      have h7 : (t : ℝ) / (1 + t) / (1 - (t : ℝ) / (1 + t)) = t := by field_simp; ring
      unfold Stage.fromTime
      rw [ite_eq_left h6, h7, Real.toNNReal_coe, (h4 t ht).1]
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      unfold Stage.fromTime Stage.endPoint
      rw [ite_eq_right (lt_irrefl _), ite_eq_left (h3.trans ht)]

theorem pt_mem_cut (h : Fine w a) (hT : T ≤ a.life) (z : ℂ) :
    pt z ∈ (cutE a T).trace ↔ ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ T ∧ a.η t = z := by
  rw [trace_cut h hT]
  constructor
  · rintro (⟨t, h1, h2⟩ | ⟨-, h2⟩)
    · exact ⟨t, h1, OnePoint.coe_injective h2⟩
    · exact absurd h2 (OnePoint.coe_ne_infty z)
  · rintro ⟨t, h1, h2⟩
    exact Or.inl ⟨t, h1, by rw [h2]⟩

theorem pole_mem_cut (h : Fine w a) (hT : T ≤ a.life) : pole ∈ (cutE a T).trace ↔ T = ⊤ := by
  rw [trace_cut h hT]
  constructor
  · rintro (⟨t, -, h2⟩ | ⟨h1, -⟩)
    · exact absurd h2 (OnePoint.coe_ne_infty _)
    · exact h1
  · exact fun h => Or.inr ⟨h, rfl⟩

theorem mem_off (h : Fine w a) (hT : T ≤ a.life) (z : ℂ) :
    z ∈ off (cutE a T) ↔ z ∈ H ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ T → a.η t ≠ z := by
  show z ∈ H ∧ ¬ pt z ∈ (cutE a T).trace ↔ _
  rw [pt_mem_cut h hT]
  push Not
  rfl

theorem isOpen_off (c : Curve) : IsOpen (off c) := by
  have h1 : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  exact h1.sdiff ((N19_2.isCompact_trace c).isClosed.preimage OnePoint.continuous_coe)

/-! ### The filter of the late times -/

theorem tail_neBot (h : 0 < τ) : (tail τ).NeBot := by
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h⟩
  refine comap_neBot fun S hS => ?_
  obtain ⟨b, hb, hS'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h).1 hS
  obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
  exact ⟨r, hS' ⟨h1, h2⟩⟩

instance : (tail τ).IsCountablyGenerated := by unfold tail; infer_instance

theorem tail_lt (τ : ℝ≥0∞) : ∀ᶠ s : ℝ≥0 in tail τ, (s : ℝ≥0∞) < τ :=
  (eventually_mem_nhdsWithin (a := τ) (s := Iio τ)).comap _

theorem tail_ge {t : ℝ≥0} (h : (t : ℝ≥0∞) < τ) : ∀ᶠ s : ℝ≥0 in tail τ, t ≤ s := by
  have h1 : ∀ᶠ x in 𝓝[<] τ, (t : ℝ≥0∞) < x := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)
  exact (h1.comap _).mono fun s hs => (ENNReal.coe_lt_coe.1 hs).le

theorem tail_basis (h : 0 < τ) {S : Set ℝ≥0} (hS : S ∈ tail τ) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) < τ ∧ {s : ℝ≥0 | t ≤ s ∧ (s : ℝ≥0∞) < τ} ⊆ S := by
  obtain ⟨A, hA, hAS⟩ := hS
  obtain ⟨b, hb, hS'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h).1 hA
  obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
  exact ⟨r, h2, fun s hs => hAS (hS' ⟨h1.trans_le (ENNReal.coe_le_coe.2 hs.1), hs.2⟩)⟩

theorem tendsto_tail {ι : Type*} {f : Filter ι} {s : ι → ℝ≥0} (h1 : ∀ᶠ j in f, (s j : ℝ≥0∞) < τ)
    (h2 : ∀ t : ℝ≥0, (t : ℝ≥0∞) < τ → ∀ᶠ j in f, t ≤ s j) : Tendsto s f (tail τ) := by
  rw [tail, tendsto_comap_iff]
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩, h1⟩
  · obtain ⟨r, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
    filter_upwards [h2 r h4] with j hj
    exact h3.trans_le (ENNReal.coe_le_coe.2 hj)
  · filter_upwards [h1] with j hj using lt_trans hj hb

theorem tail_coe (t : ℝ≥0) : tail (t : ℝ≥0∞) ≤ 𝓝[<] t := by
  show Tendsto (fun s : ℝ≥0 => s) (tail (t : ℝ≥0∞)) _
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩, ?_⟩
  · obtain ⟨r, h3, h4⟩ := exists_between hb
    filter_upwards [tail_ge (ENNReal.coe_lt_coe.2 h4)] with j hj using h3.trans_le hj
  · filter_upwards [tail_lt (t : ℝ≥0∞)] with j hj using (ENNReal.coe_lt_coe.1 hj).trans hb
  · filter_upwards [tail_lt (t : ℝ≥0∞)] with j hj using ENNReal.coe_lt_coe.1 hj

end IGBlueprint.Lib.N11_1Rep
