import IGBlueprint.Lib.CurveMeas
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N47_3FinLim
import IGBlueprint.S60ShoreData

/-!
# `MoverStep`: measurability

* `aem_of_graph`: a function whose graph is, up to a null set of the parameter, a Borel set, is measurable up to a null set.
* `meas_subarc`: to be a subarc is a Borel relation of two curves.
* `meas_miss`: to miss a closed set during a compact set of times is a Borel event.
* `meas_cover`: that the times in `V` are covered by countably many open sets, each allowed by a Borel event, is a Borel event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst.Mov

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

theorem aem_of_graph {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {P : Measure Ω} {G : Set (Ω × X)} (hG : MeasurableSet G) {f : Ω → X} (h : ∀ᵐ ω ∂P, ∀ x, (ω, x) ∈ G ↔ x = f ω) : AEMeasurable f P := by
  set N := toMeasurable P {ω | ¬ ∀ x, (ω, x) ∈ G ↔ x = f ω} with hN
  have hN0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 h
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hgood : ∀ ω ∉ N, ∀ x, (ω, x) ∈ G ↔ x = f ω := fun ω hω => by
    by_contra hc
    exact hω (subset_toMeasurable _ _ hc)
  let x₀ : X := Classical.arbitrary X
  refine ⟨fun ω => if ω ∈ N then x₀ else f ω, fun B hB => ?_, ?_⟩
  · have hS : MeasurableSet (G ∩ Nᶜ ×ˢ B) := hG.inter (hNm.compl.prod hB)
    have hinj : InjOn Prod.fst (G ∩ Nᶜ ×ˢ B) := by
      rintro ⟨ω, x⟩ ⟨h1, h2, -⟩ ⟨ω', x'⟩ ⟨h1', -, -⟩ e
      obtain rfl : ω = ω' := e
      rw [(hgood ω h2 x).1 h1, (hgood ω h2 x').1 h1']
    have h1 : MeasurableSet (Prod.fst '' (G ∩ Nᶜ ×ˢ B)) := hS.image_of_measurable_injOn measurable_fst hinj
    have e : (fun ω => if ω ∈ N then x₀ else f ω) ⁻¹' B = Prod.fst '' (G ∩ Nᶜ ×ˢ B) ∪ (N ∩ {_ω | x₀ ∈ B}) := by
      ext ω
      by_cases hω : ω ∈ N
      · simp only [mem_preimage, mem_union, mem_inter_iff, hω, true_and, mem_ofPred_eq]
        refine ⟨Or.inr, fun h2 => h2.elim ?_ id⟩
        rintro ⟨⟨ω', x⟩, ⟨-, h3, -⟩, rfl⟩
        exact absurd hω h3
      · simp only [mem_preimage, mem_union, mem_inter_iff, hω, false_and, or_false]
        constructor
        · exact fun h2 => ⟨(ω, f ω), ⟨(hgood ω hω _).2 rfl, hω, h2⟩, rfl⟩
        · rintro ⟨⟨ω', x⟩, ⟨h2, h3, h4⟩, rfl⟩
          rw [← (hgood _ h3 x).1 h2]; exact h4
    rw [e]
    exact h1.union (hNm.inter (MeasurableSet.const _))
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω
    exact (ite_eq_right hω).symm

/-- The pairs of times of a subarc. -/
def Tri : Set (ℝ × ℝ) := {w | 0 ≤ w.1 ∧ w.1 ≤ w.2 ∧ w.2 ≤ 1}

theorem tri_compact : IsCompact Tri := by
  refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  · exact fun w hw => ⟨⟨hw.1, hw.2.1.trans hw.2.2⟩, hw.1.trans hw.2.1, hw.2.2⟩

instance : Nonempty Tri := ⟨⟨(0, 0), le_rfl, le_rfl, zero_le_one⟩⟩

theorem part_cont (c : Curve) : Continuous fun w : ℝ × ℝ => c.part w.1 w.2 :=
  continuous_iff_continuousAt.2 fun _ => N47_3Fin.tendsto_parts c continuousAt_fst continuousAt_snd

theorem subarc_iff (a b : Curve) : a.subarc b ↔ ∀ k : ℕ, ∃ n : ℕ,
    dist (b.part (TopologicalSpace.denseSeq Tri n).1.1 (TopologicalSpace.denseSeq Tri n).1.2) a < 1 / ((k : ℝ) + 1) := by
  have hc : Continuous fun w : ℝ × ℝ => dist (b.part w.1 w.2) a := (part_cont b).dist continuous_const
  constructor
  · rintro ⟨p, hp, q, hq, e⟩ k
    have h1 : IsOpen {w : Tri | dist (b.part w.1.1 w.1.2) a < 1 / ((k : ℝ) + 1)} := isOpen_lt (hc.comp continuous_subtype_val) continuous_const
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq Tri).exists_mem_open h1 ⟨⟨(p, q), hp.1, hq.1, hq.2⟩, by
      show dist (b.part p q) a < _
      rw [e, dist_self]; positivity⟩
    exact ⟨n, hn⟩
  · intro h
    obtain ⟨w, hw, hmin⟩ := tri_compact.exists_isMinOn ⟨(0, 0), le_rfl, le_rfl, zero_le_one⟩ hc.continuousOn
    refine ⟨w.1, ⟨hw.1, hw.2.1.trans hw.2.2⟩, w.2, ⟨hw.2.1, hw.2.2⟩, ?_⟩
    by_contra hne
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
    obtain ⟨n, hn⟩ := h k
    exact absurd (hmin (TopologicalSpace.denseSeq Tri n).2) (not_le.2 (hn.trans hk))

/-- **Subarcs.** -/
theorem meas_subarc : MeasurableSet {z : Curve × Curve | z.1.subarc z.2} := by
  simp only [subarc_iff, ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n => measurableSet_lt ?_ measurable_const
  exact (CurveMeas.measurable_part.comp (f := fun z : Curve × Curve => (z.2, _)) (measurable_snd.prodMk measurable_const)).dist measurable_fst

/-- **Missing a closed set.** -/
theorem meas_miss {C : Set ℝ} (hC : IsCompact C) {K : Set Sph} (hK : IsClosed K) : MeasurableSet {A : Curve | ∀ t ∈ C, A.run t ∉ K} := by
  rcases K.eq_empty_or_nonempty with rfl | hKn
  · simp
  rcases C.eq_empty_or_nonempty with rfl | hCn
  · simp
  have := hCn.to_subtype
  have e : {A : Curve | ∀ t ∈ C, A.run t ∉ K} =
      ⋃ k : ℕ, ⋂ n : ℕ, {A : Curve | A.run (TopologicalSpace.denseSeq C n) ∈ {x : Sph | 1 / ((k : ℝ) + 1) ≤ Metric.infDist x K}} := by
    ext A
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    have hf : Continuous fun t : ℝ => Metric.infDist (A.run t) K := (Metric.continuous_infDist_pt K).comp (N17_2Window.continuous_run A)
    constructor
    · intro h
      obtain ⟨t, ht, hmin⟩ := hC.exists_isMinOn hCn hf.continuousOn
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt ((hK.notMem_iff_infDist_pos hKn).1 (h t ht))
      exact ⟨k, fun n => hk.le.trans (hmin (TopologicalSpace.denseSeq C n).2)⟩
    · rintro ⟨k, hk⟩ t ht hmem
      have h1 : IsClosed {s : C | 1 / ((k : ℝ) + 1) ≤ Metric.infDist (A.run s) K} := isClosed_le continuous_const (hf.comp continuous_subtype_val)
      have h2 := h1.closure_subset_iff.2 (range_subset_iff.2 hk) (TopologicalSpace.denseRange_denseSeq C ⟨t, ht⟩)
      have h3 : 1 / ((k : ℝ) + 1) ≤ Metric.infDist (A.run t) K := h2
      rw [Metric.infDist_zero_of_mem hmem] at h3
      exact absurd h3 (not_le.2 (by positivity))
  rw [e]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
    N1_1.measurable_run _ (isClosed_le continuous_const (Metric.continuous_infDist_pt K)).measurableSet

/-- **Covered times.** -/
theorem meas_cover {Y J : Type} [MeasurableSpace Y] [Countable J] {L : Y → Curve} (hL : Measurable L) {O : J → Set ℝ} (hO : ∀ j, IsOpen (O j))
    {S : J → Set Y} (hS : ∀ j, MeasurableSet (S j)) {V : Set Sph} {K : ℕ → Set Sph} (hK : ∀ n, IsClosed (K n)) (hV : ⋃ n, K n = V)
    {T : Set ℝ} {C : ℕ → Set ℝ} (hC : ∀ m, IsCompact (C m)) (hT : ⋃ m, C m = T) :
    MeasurableSet {y | ∀ t ∈ T, (L y).run t ∈ V → ∃ j, y ∈ S j ∧ t ∈ O j} := by
  have e : {y | ∀ t ∈ T, (L y).run t ∈ V → ∃ j, y ∈ S j ∧ t ∈ O j} = ⋂ m : ℕ, ⋂ n : ℕ, ⋃ F : Finset J,
      (⋂ j ∈ F, S j) ∩ L ⁻¹' {A : Curve | ∀ t ∈ C m \ ⋃ j ∈ F, O j, A.run t ∉ K n} := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · intro h m n
      have h1 : IsCompact (C m ∩ (L y).run ⁻¹' K n) := (hC m).inter_right ((hK n).preimage (N17_2Window.continuous_run _))
      obtain ⟨F, hF⟩ := h1.elim_finite_subcover (fun j : {j // y ∈ S j} => O j.1) (fun j => hO j.1) fun t ht => by
        obtain ⟨j, hj, h2⟩ := h t (hT ▸ mem_iUnion.2 ⟨m, ht.1⟩) (hV ▸ mem_iUnion.2 ⟨n, ht.2⟩)
        exact mem_iUnion.2 ⟨⟨j, hj⟩, h2⟩
      refine ⟨F.map (Function.Embedding.subtype _), fun j hj => ?_, fun t ht hk => ht.2 ?_⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
        exact i.2
      · obtain ⟨i, hi, h2⟩ := mem_iUnion₂.1 (hF ⟨ht.1, hk⟩)
        exact mem_iUnion₂.2 ⟨i.1, Finset.mem_map.2 ⟨i, hi, rfl⟩, h2⟩
    · intro h t ht hr
      rw [← hT] at ht
      rw [← hV] at hr
      obtain ⟨m, hm⟩ := mem_iUnion.1 ht
      obtain ⟨n, hn⟩ := mem_iUnion.1 hr
      obtain ⟨F, h1, h2⟩ := h m n
      by_contra hc
      refine h2 t ⟨hm, fun h3 => ?_⟩ hn
      obtain ⟨j, hj, h4⟩ := mem_iUnion₂.1 h3
      exact hc ⟨j, h1 j hj, h4⟩
  rw [e]
  refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun F => ?_
  exact (F.measurableSet_biInter fun j _ => hS j).inter
    (hL (meas_miss ((hC m).diff (isOpen_biUnion fun j _ => hO j)) (hK n)))

/-- The open unit interval as a union of compact sets. -/
theorem unit_cover : ⋃ m : ℕ, Icc (1 / ((m : ℝ) + 1)) (1 - 1 / ((m : ℝ) + 1)) = Ioo (0 : ℝ) 1 := by
  ext t
  simp only [mem_iUnion]
  constructor
  · rintro ⟨m, h1, h2⟩
    have : 0 < 1 / ((m : ℝ) + 1) := by positivity
    exact ⟨this.trans_le h1, by linarith⟩
  · intro ht
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min ht.1 (sub_pos.2 ht.2))
    exact ⟨m, (hm.trans_le (min_le_left _ _)).le, by linarith [hm.trans_le (min_le_right t (1 - t))]⟩

end IGBlueprint.Lib.N79_1RulPst.Mov
