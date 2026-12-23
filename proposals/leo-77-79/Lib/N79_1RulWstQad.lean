import IGBlueprint.Lib.N79_1RulWstLab

/-!
# Step 1b of 79.1, part B: the driving function is adapted

`Pack.qv`: the value at the stop is measurable, as a limit from the left. `Pack.adapted`: the value at the capacity `u` is known at `u`, as a limit
from the right of the values at the observed times. `Pack.seenV`: it is known at `u` whether the stop has passed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1RulWst
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin N79_1RulWll
open IGBlueprint.Lib.N44_2Fin (Lab labF lim_meas nx_right nx_mem past Seen)
open IGBlueprint.Lib.N29_8Fin (cap_strict)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω} {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath}
  {c : Ω → ℝ≥0} {q : ℝ} {w : Word} {f : Ω → HField} {W : ℕ → Ω → ℝ} {N : Set Ω} {V : Ω → ℝ≥0} {Q : ℝ≥0 → Ω → ℝ} {r : ℕ → ℝ≥0}
  (h : Pack P 𝒢 B τ X c q w f W N V Q)
include h

theorem Pack.wq {i : ℕ} {ω : Ω} (hω : ω ∈ B i \ N) (r : ℕ → ℝ≥0) : W i ω = Q (ss B τ X N V r (.inl i) ω) ω := by
  rw [ss_l hω]; exact h.drive ω hω.2 i hω.1

theorem Pack.vpos {ω : Ω} (hω : ω ∉ N) : 0 < V ω := by
  have := h.mono ω (h.pos ω hω)
  rwa [cap_zero (h.val ω), ← h.cap ω hω] at this

theorem Pack.wl (i : ℕ) : Measurable[𝒢 i] ((B i \ N).indicator (W i)) := by
  convert (h.past.drive i).indicator (h.bl i) using 1
  funext ω
  by_cases hω : ω ∈ B i \ N
  · rw [indicator_of_mem hω, indicator_of_mem hω, indicator_of_mem hω.1]
  · rw [indicator_of_notMem hω, indicator_of_notMem hω]

/-- **The value at the stop is measurable.** -/
theorem Pack.qv : Measurable fun ω => Q (V ω) ω := by
  refine measurable_of_Ioi fun a => ?_
  set S : ℕ → Ω → ℝ≥0 := fun i => (B i \ N).indicator fun ω => (X ω).cap (τ i ω) with hS
  have hSm : ∀ i, Measurable (S i) := fun i => (h.tl i).mono (h.past.le i) le_rfl
  have hWm : ∀ i, Measurable ((B i \ N).indicator (W i)) := fun i => (h.wl i).mono (h.past.le i) le_rfl
  have hss : ∀ i ω, S i ω = ss B τ X N V (fun _ => 0) (.inl i) ω := fun _ _ => rfl
  have e : (fun ω => Q (V ω) ω) ⁻¹' Ioi a = (N ∩ {_ω | a < 0}) ∪ (Nᶜ ∩ ⋃ m : ℕ, ⋂ i, ((B i \ N) ∩ {ω | (V ω : ℝ) < S i ω + 1 / ((m : ℝ) + 1)} ∩
      {ω | (B i \ N).indicator (W i) ω < a + 1 / ((m : ℝ) + 1)})ᶜ) := by
    ext ω
    by_cases hN : ω ∈ N
    · have : Q (V ω) ω = 0 := by rw [h.onN ω hN, h.start]
      simp only [mem_preimage, mem_Ioi, this, mem_union, mem_inter_iff, hN, true_and, mem_ofPred_eq, mem_compl_iff, not_true, false_and, or_false]
    simp only [mem_preimage, mem_Ioi, mem_union, mem_inter_iff, hN, false_and, false_or, mem_compl_iff, not_false_eq_true, true_and, mem_iUnion,
      mem_iInter, mem_ofPred_eq, not_and, not_lt]
    constructor
    · intro h1
      have h2 : ∀ᶠ s in 𝓝 (V ω), (a + Q (V ω) ω) / 2 < Q s ω := ((h.cont ω).tendsto _).eventually (lt_mem_nhds (by linarith))
      obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h2
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hδ (show 0 < (Q (V ω) ω - a) / 2 by linarith))
      refine ⟨m, fun i ⟨hi, h4⟩ => ?_⟩
      have h5 : S i ω < V ω := h.lt (r := fun _ => 0) hi
      have h6 : dist (S i ω) (V ω) < δ := by
        rw [NNReal.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 h5))]
        linarith [hm.trans_le (min_le_left _ _)]
      have h7 := h3 h6
      rw [indicator_of_mem hi, h.wq hi fun _ => 0, ← hss]
      linarith [hm.trans_le (min_le_right _ _)]
    · rintro ⟨m, h1⟩
      have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      by_contra h2
      have h3 : ∀ᶠ s in 𝓝 (V ω), Q s ω < a + 1 / ((m : ℝ) + 1) := ((h.cont ω).tendsto _).eventually (gt_mem_nhds (by linarith))
      obtain ⟨l, hl, h4⟩ := exists_Ioc_subset_of_mem_nhds h3 ⟨0, h.vpos hN⟩
      have h5 : V ω - Real.toNNReal (1 / ((m : ℝ) + 1)) < V ω := tsub_lt_self (h.vpos hN) (Real.toNNReal_pos.2 hp)
      obtain ⟨i, hi, h6, h7⟩ := h.near (max_lt hl h5) le_rfl fun _ => 0
      have h8 := h1 i ⟨hi, (by
        have h9 := (le_max_right l (V ω - Real.toNNReal (1 / ((m : ℝ) + 1)))).trans_lt h6
        have h10 : V ω < ss B τ X N V (fun _ => 0) (.inl i) ω + Real.toNNReal (1 / ((m : ℝ) + 1)) :=
          (le_tsub_add).trans_lt (add_lt_add_left h9 _)
        have h11 := NNReal.coe_lt_coe.2 h10
        rwa [NNReal.coe_add, Real.coe_toNNReal _ hp.le] at h11)⟩
      rw [indicator_of_mem hi, h.wq hi fun _ => 0] at h8
      exact absurd (h4 ⟨(le_max_left _ _).trans_lt h6, h7.le⟩) (not_lt.2 h8)
  rw [e]
  refine (h.meas.inter (.const _)).union (h.meas.compl.inter (.iUnion fun m => .iInter fun i => .compl ?_))
  exact ((h.past.le i _ (h.bl i)).inter (measurableSet_lt (measurable_coe_nnreal_real.comp h.vm) ((measurable_coe_nnreal_real.comp (hSm i)).add_const _))).inter
    (measurableSet_lt (hWm i) measurable_const)

variable (h1 : Function.Injective r) (h3 : ∀ a b : ℝ≥0, a < b → ∃ k, a < r k ∧ r k < b)

/-- **The driving function is adapted.** -/
theorem Pack.adapted : StronglyAdapted (labF (h.lab h1 h3)) Q := fun u => by
  set g : ℕ ⊕ ℕ → Ω → ℝ := Sum.elim W fun _ ω => Q (V ω) ω with hg
  have hgm : ∀ j, Measurable[gg 𝒢 j] ((bb B N j).indicator (g j)) := by
    rintro (i | k)
    · exact h.wl i
    · exact h.qv.indicator MeasurableSet.univ
  obtain ⟨g', a1, a2⟩ := lim_meas (h.lab h1 h3) ((h.lab h1 h3).const u) (g := fun n => g (ee n)) fun n => hgm _
  have e : Q u = g' := funext fun ω => by
    refine (a2 ω _ ?_).symm
    refine ((((h.cont ω).tendsto u).mono_left nhdsWithin_le_nhds).comp (nx_right (B := fun n => bb B N (ee n))
      (τ := fun n => ss B τ X N V r (ee n)) (fun _ => u) ω)).congr' ?_
    filter_upwards [nx_mem (B := fun n => bb B N (ee n)) (τ := fun n => ss B τ X N V r (ee n)) (fun _ => u) ω] with n hn
    simp only [Function.comp_apply]
    generalize ee n = j at hn ⊢
    rcases j with i | k
    · exact (h.wq hn r).symm
    · exact h.stay ω _ le_self_add
  rw [e]
  exact Measurable.stronglyMeasurable a1

/-- **The stop is a stopping time.** -/
theorem Pack.seenV (u : ℝ≥0) : MeasurableSet[labF (h.lab h1 h3) u] {ω | (V ω : ℝ≥0∞) ≤ u} := fun n => by
  show MeasurableSet[gg 𝒢 (ee n)] ({ω | (V ω : ℝ≥0∞) ≤ u} ∩ (bb B N (ee n) ∩ {ω | u < ss B τ X N V r (ee n) ω}))
  generalize ee n = j
  rcases j with i | k
  · have e : {ω | (V ω : ℝ≥0∞) ≤ u} ∩ (bb B N (.inl i) ∩ {ω | u < ss B τ X N V r (.inl i) ω}) = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro ω ⟨a1, a2, a3⟩
      have a1' : V ω ≤ u := ENNReal.coe_le_coe.1 a1
      exact absurd (a1'.trans_lt a3) (not_lt.2 (h.lt a2).le)
    rw [e]; exact @MeasurableSet.empty _ (𝒢 i)
  · have a1 : MeasurableSet {ω | (V ω : ℝ≥0∞) ≤ u} := measurableSet_le (measurable_coe_nnreal_ennreal.comp h.vm) measurable_const
    exact a1.inter (MeasurableSet.univ.inter (measurableSet_lt measurable_const (h.vm.add_const _)))

end IGBlueprint.Lib.N79_1RulWst
