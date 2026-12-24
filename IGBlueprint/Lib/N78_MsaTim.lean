import IGBlueprint.Lib.N78_MsaTrp
import IGBlueprint.Lib.N78_MsaBrn
import IGBlueprint.Lib.N61_4FinBrs

/-!
# Node 78.1, the Markov step: a path near the complement of `U₂`, at a fixed time

`fixed_time`: at the time `r` the path is in `U₁ ∩ U₂`, much nearer to a point `p ∉ U₂` than to the complement of `U₁`. Then it leaves `U₁ ∩ U₂` outside
`U₁` with conditional probability at most `1/4`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mse

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open InteractingSLE (IsPlanarBrownian exitTime exitPoint exitTime_mono exitPoint_mem_closure mem_of_lt_exitTime exitTime_le_of_not_mem exitPoint_not_mem)

/-- The proportion of a trap. -/
def kap : ℝ := Real.exp (-8)

theorem kap_pos : 0 < kap := Real.exp_pos _

theorem kap_lt : kap < 1 := (Real.exp_lt_exp.2 (by norm_num : (-8 : ℝ) < 0)).trans_eq Real.exp_zero

/-- After the time `r` the exit from `U₂ ∩ ball p ρ` is in `U₂`, if the exit from `U₁ ∩ U₂` is not in `U₁`. -/
theorem exit_after {U₁ U₂ : Set ℂ} (o₁ : IsOpen U₁) (o₂ : IsOpen U₂) {p : ℂ} {ρ : ℝ} (hb : closedBall p ρ ⊆ U₁) {γ : ℝ≥0 → ℂ} (hγ : Continuous γ)
    {r : ℝ≥0} (hr : (r : ℝ≥0∞) < exitTime (U₁ ∩ U₂) γ) (hf : exitTime (U₁ ∩ U₂) γ ≠ ⊤) (hE : exitPoint (U₁ ∩ U₂) γ ∉ U₁) (hp : γ r ∈ U₂ ∩ ball p ρ) :
    exitTime (U₂ ∩ ball p ρ) (fun t => γ (r + t)) ≠ ⊤ ∧ exitPoint (U₂ ∩ ball p ρ) (fun t => γ (r + t)) ∈ U₂ ∧
      ‖exitPoint (U₂ ∩ ball p ρ) (fun t => γ (r + t)) - p‖ = ρ := by
  set V := U₂ ∩ ball p ρ with hV
  have oV : IsOpen V := o₂.inter isOpen_ball
  have hVA : V ⊆ U₁ ∩ U₂ := fun z hz => ⟨hb (ball_subset_closedBall hz.2), hz.1⟩
  have hγ' : Continuous fun t => γ (r + t) := hγ.comp (continuous_const.add continuous_id)
  set τ := (exitTime (U₁ ∩ U₂) γ).toNNReal with hτ
  have cτ : (τ : ℝ≥0∞) = exitTime (U₁ ∩ U₂) γ := ENNReal.coe_toNNReal hf
  have hrτ : r < τ := ENNReal.coe_lt_coe.1 (by rw [cτ]; exact hr)
  have hyA : γ τ ∉ U₁ ∩ U₂ := exitPoint_not_mem (o₁.inter o₂) hγ hf
  have h1 : exitTime V (fun t => γ (r + t)) ≤ ((τ - r : ℝ≥0) : ℝ≥0∞) := exitTime_le_of_not_mem fun h => hyA (hVA (by
    have h' : γ (r + (τ - r)) ∈ V := h
    rwa [add_tsub_cancel_of_le hrτ.le] at h'))
  have hfV : exitTime V (fun t => γ (r + t)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h1
  set s := (exitTime V (fun t => γ (r + t))).toNNReal with hs
  have cs : (s : ℝ≥0∞) = exitTime V (fun t => γ (r + t)) := ENNReal.coe_toNNReal hfV
  have hsτ : r + s ≤ τ := by
    have : s ≤ τ - r := ENNReal.coe_le_coe.1 (by rw [cs]; exact h1)
    exact (add_le_add_right this r).trans (add_tsub_cancel_of_le hrτ.le).le
  have hyV : γ (r + s) ∉ V := exitPoint_not_mem oV hγ' hfV
  have hcl : γ (r + s) ∈ closure V := exitPoint_mem_closure oV hγ' (by show γ (r + 0) ∈ V; rw [add_zero]; exact hp) hfV
  have hcb : γ (r + s) ∈ closedBall p ρ := closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall hcl
  have h2 : γ (r + s) ∈ U₂ := by
    by_contra hc
    have h3 : τ ≤ r + s := ENNReal.coe_le_coe.1 (by rw [cτ]; exact exitTime_le_of_not_mem fun h => hc h.2)
    have h4 : γ τ ∉ U₁ := hE
    rw [le_antisymm h3 hsτ] at h4
    exact h4 (hb hcb)
  refine ⟨hfV, h2, ?_⟩
  show ‖γ (r + s) - p‖ = ρ
  rw [← dist_eq_norm]
  exact le_antisymm hcb (not_lt.1 fun h => hyV ⟨h2, h⟩)

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {W : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℂ}

/-- **One trap at a fixed time.** -/
theorem fixed_time {U₁ U₂ : Set ℂ} (o₁ : IsOpen U₁) (o₂ : IsOpen U₂) (s₂ : U₂ ⊆ H) (a₂ : Att U₂) (hZ : IsPlanarBrownian 𝓕 Z W) {p : ℂ} (hp : p ∉ U₂)
    {ρ : ℝ} (hρ : 0 < ρ) (hb : closedBall p ρ ⊆ U₁) {E : Set Ω}
    (hE : ∀ ω ∈ E, exitTime (U₁ ∩ U₂) (Z · ω) ≠ ⊤ ∧ exitPoint (U₁ ∩ U₂) (Z · ω) ∉ U₁) (r : ℝ≥0) (G : Set Ω) (hG : MeasurableSet[𝓕 r] G)
    (hGr : ∀ ω ∈ G, (r : ℝ≥0∞) < exitTime (U₁ ∩ U₂) (Z · ω) ∧ Z r ω ∈ ball p (kap * ρ)) : W (E ∩ G) ≤ ENNReal.ofReal (1 / 4) * W G := by
  obtain ⟨f, f1, f2, f3⟩ := trap_fun o₂ a₂ hp hρ
  have hZ' := N61_4Fin.planar_shift hZ r
  have hsub : ball p (kap * ρ) ⊆ ball p ρ := ball_subset_ball (by nlinarith [kap_lt])
  have hin : ∀ ω ∈ G, Z r ω ∈ U₂ ∩ ball p ρ := fun ω h => ⟨(mem_of_lt_exitTime (hGr ω h).1).2, hsub (hGr ω h).2⟩
  refine trap_prob hZ' (V := U₂ ∩ ball p ρ) (o₂.inter isOpen_ball) (inter_subset_left.trans s₂) f1 (fun w hw => (f2 w hw).1) (G := G) (E := E ∩ G)
    (by show MeasurableSet[𝓕 (r + 0)] G; rw [add_zero]; exact hG) (by norm_num) (fun ω h => ?_) inter_subset_right fun ω h => ?_
  · show Z (r + 0) ω ∈ _ ∧ f (Z (r + 0) ω) ≤ 1 / 4
    rw [add_zero]
    refine ⟨hin ω h, ((f2 _ (hin ω h)).2).trans ?_⟩
    have hpos : 0 < ‖Z r ω - p‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => hp (e ▸ (hin ω h).1))
    have h1 : ‖Z r ω - p‖ < kap * ρ := by rw [← dist_eq_norm]; exact (hGr ω h).2
    have h2 : 8 ≤ Real.log (ρ / ‖Z r ω - p‖) := by
      rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hpos]
      have h3 : Real.exp 8 * (kap * ρ) = ρ := by
        unfold kap
        rw [← mul_assoc, ← Real.exp_add]; norm_num
      calc Real.exp 8 * ‖Z r ω - p‖ ≤ Real.exp 8 * (kap * ρ) := mul_le_mul_of_nonneg_left h1.le (Real.exp_pos _).le
        _ = ρ := h3
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · obtain ⟨h1, h2, h3⟩ := exit_after o₁ o₂ hb (hZ.continuous ω) (hGr ω h.2).1 (hE ω h.1).1 (hE ω h.1).2 (hin ω h.2)
    exact ⟨h1, f3 _ h2 h3⟩

/-- **Countably many traps.** -/
theorem fixed_times {U₁ U₂ : Set ℂ} (o₁ : IsOpen U₁) (o₂ : IsOpen U₂) (s₂ : U₂ ⊆ H) (a₂ : Att U₂) (hZ : IsPlanarBrownian 𝓕 Z W) {ι : Type} [Countable ι]
    {p : ι → ℂ} (hp : ∀ i, p i ∉ U₂) {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i) (hb : ∀ i, closedBall (p i) (ρ i) ⊆ U₁) {E : Set Ω}
    (hE : ∀ ω ∈ E, exitTime (U₁ ∩ U₂) (Z · ω) ≠ ⊤ ∧ exitPoint (U₁ ∩ U₂) (Z · ω) ∉ U₁) (r : ℝ≥0) (G : Set Ω) (hG : MeasurableSet[𝓕 r] G)
    (hGr : ∀ ω ∈ G, (r : ℝ≥0∞) < exitTime (U₁ ∩ U₂) (Z · ω) ∧ Z r ω ∈ ⋃ i, ball (p i) (kap * ρ i)) : W (E ∩ G) ≤ ENNReal.ofReal (1 / 4) * W G := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : G = ∅ := eq_empty_of_forall_notMem fun ω h => by simpa using (hGr ω h).2
    simp [this]
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let S : ℕ → Set Ω := fun n => {ω | Z r ω ∈ ball (p (e n)) (kap * ρ (e n))}
  have mS : ∀ n, MeasurableSet[𝓕 r] (S n) := fun n => (hZ.measurable r) measurableSet_ball
  have mD : ∀ n, MeasurableSet[𝓕 r] (G ∩ disjointed S n) := fun n => hG.inter (MeasurableSet.disjointed mS n)
  have hU : G = ⋃ n, G ∩ disjointed S n := by
    rw [← inter_iUnion, iUnion_disjointed]
    refine (inter_eq_left.2 fun ω h => ?_).symm
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hGr ω h).2
    obtain ⟨n, rfl⟩ := he i
    exact mem_iUnion.2 ⟨n, hi⟩
  have hdis : Pairwise (Function.onFun Disjoint fun n => G ∩ disjointed S n) := fun i j hij =>
    (disjoint_disjointed S hij).mono inter_subset_right inter_subset_right
  calc W (E ∩ G) = W (⋃ n, E ∩ (G ∩ disjointed S n)) := by rw [← inter_iUnion, ← hU]
    _ ≤ ∑' n, W (E ∩ (G ∩ disjointed S n)) := measure_iUnion_le _
    _ ≤ ∑' n, ENNReal.ofReal (1 / 4) * W (G ∩ disjointed S n) := ENNReal.tsum_le_tsum fun n =>
      fixed_time o₁ o₂ s₂ a₂ hZ (hp (e n)) (hρ (e n)) (hb (e n)) hE r _ (mD n) fun ω h => ⟨(hGr ω h.1).1, disjointed_subset S n h.2⟩
    _ = ENNReal.ofReal (1 / 4) * W G := by
      rw [ENNReal.tsum_mul_left, ← measure_iUnion hdis fun n => 𝓕.le r _ (mD n), ← hU]

end IGBlueprint.Lib.N78_Mse
