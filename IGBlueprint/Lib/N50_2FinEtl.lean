import IGBlueprint.Lib.N50_2FinElw
import IGBlueprint.Lib.N50_2FinEtc
import IGBlueprint.Lib.N49_5FinGeo
import IGBlueprint.Lib.N50_2FinStp

/-!
# Node 50.2, `TailStep`: almost surely the banks of the late labels have a common tail

`tails_ae`: there is a rate `ρ n` which depends on `K` and `u` only, such that for each sequence of labels with `‖v n - u‖` small for the rate the banks of
the late labels, seen below, have a common tail (`Tails`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N50_2Fin.TailE

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N49_5Fin
open IGBlueprint.Lib.N51_1Fin
open IGBlueprint.Lib.N57_2Fin (rI)

variable {K : ℝ} {u : ℂ}

/-- The banks of the late labels end, seen below, with one pair of curves, and are in the half-plane before. -/
def Tails (K : ℝ) (v : ℕ → ℂ) (g : HField) (R : BankPair) : Prop := ∀ᶠ n in atTop, ∀ s : Side, ∃ q ∈ Ioo (0 : ℝ) 1,
  ((N56_9Fin.geometricBanks K .bare (v n) g s).map (coverOut (v n))).part q 1 = R s ∧
    (((N56_9Fin.geometricBanks K .bare (v n) g s).map (coverOut (v n))).part 0 q).trace ⊆ half

theorem tails_ae (h35 : N36_2Fin.Open35_3) (hK : narrow K) {z : SeedList} (hz : inHalf z) (hu : u ∈ H) (hn : u ∉ range z)
    (hE : ∀ i, N57_2Fin.earlyBanks K .bare (z i)) : ∃ ρ : ℕ → ℝ, (∀ n, 0 < ρ n) ∧ ∀ j : ℕ → ℕ, (∀ n, ‖z (j n) - u‖ < ρ n) →
      Tendsto (fun n => z (j n)) atTop (𝓝 u) ∧ ∀ᵐ g ∂Word.bare.field K, ∃ R, Tails K (fun n => z (j n)) g R := by
  have hwb : Word.bare.branching K := branching_of hK (Or.inl rfl)
  have hδ : ∀ n : ℕ, 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 := fun n =>
    ⟨by positivity, (div_lt_one (by positivity)).2 (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)⟩
  have hp : ∀ n : ℕ, (0 : ℝ≥0∞) < (1 / 2) ^ n := fun n => ENNReal.pow_pos (by norm_num) n
  choose κ hκ hs using fun n : ℕ => rt_small h35 hK (hδ n).1 (hp n)
  set κ' : ℕ → ℝ := fun n => κ n / ((n : ℝ) + 1) / 2 with hκ'
  have hκ1 : ∀ n, 0 < κ' n ∧ κ' n < 1 := fun n => by
    have h1 := (hκ n).1
    have h2 : κ n / ((n : ℝ) + 1) ≤ κ n := div_le_self h1.le (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
    exact ⟨by positivity, by have := (hκ n).2; show κ n / ((n : ℝ) + 1) / 2 < 1; linarith⟩
  have hκ0 : Tendsto κ' atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (hκ1 n).1.le) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 := hκ n
    have : κ n / ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := div_le_div_of_nonneg_right h1.2.le (by positivity)
    have h2 : 0 ≤ κ n / ((n : ℝ) + 1) := div_nonneg h1.1.le (by positivity)
    show κ n / ((n : ℝ) + 1) / 2 ≤ _
    linarith
  -- the rate
  have hr : ∀ n : ℕ, ∃ ρ > 0, ρ ≤ 1 / ((n : ℝ) + 1) ∧ ∀ v, ‖v - u‖ < ρ → Near u v (κ' n) := fun n => by
    have h1 := near_ev (l := 𝓝 u) (v := fun v => v) hu tendsto_id (hκ1 n).1 (hκ1 n).2.le
    obtain ⟨ρ, h2, h3⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨min ρ (1 / ((n : ℝ) + 1)), lt_min h2 (by positivity), min_le_right _ _, fun v hv =>
      (h3 (by rw [dist_eq_norm]; exact hv.trans_le (min_le_left _ _))).1⟩
  choose ρ hρ0 hρ1 hρ2 using hr
  refine ⟨ρ, hρ0, fun j hj => ?_⟩
  set v : ℕ → ℂ := fun n => z (j n) with hvdef
  have hv : ∀ n, v n ∈ H ∧ v n ≠ u := fun n => ⟨hz.1.1 (mem_range_self _), fun e => hn ⟨_, e⟩⟩
  have hl : Tendsto v atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hj n).le.trans (hρ1 n)) tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨hl, ?_⟩
  filter_upwards [N49_5Fin.pathStep h35 K .bare hK hwb u hu v hv, cutStep h35 K .bare hK hwb z hz hE u hu v hv hl,
    ae_all_iff.2 fun n => lab_ae (hE (j n)), noret_ae h35 hK hwb hu (fun n => (hv n).1) hl hκ hδ hs] with g hP hW hL hR
  obtain ⟨U, eU, -⟩ := up_of_path hu hP.whole hP.gen hP.start
  have hU' := fun n => up_of_path (hv n).1 (hP.wholes n) (hP.gens n) (hP.starts n)
  have hδ0 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h2 := h1.const_mul 2
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp, Nat.cast_add, Nat.cast_one]; ring_nf
  obtain ⟨d, hd, hd'⟩ := hW (1 / 16) (by norm_num)
  exact common_tail (B := fun n => N56_9Fin.geometricBanks K .bare (v n) g) U (fun n => (hU' n).1) (fun n => by rw [eU, (hU' n).2.1]; exact hP.split n) hl
    hκ1 hκ0 hδ0 (Eventually.of_forall fun n => hρ2 n _ (hj n))
    (hR.mono fun n h => by rw [show 2 * κ' n = κ n / ((n : ℝ) + 1) by show 2 * (κ n / ((n : ℝ) + 1) / 2) = _; ring]; exact h) ⟨d, hd, hd'⟩
    (fun n => ⟨(hL n).ord, (hL n).shape.2.2.2.2.1.2.2.1, (hL n).shape.2.2.2.2.1.2.2.2, (hU' n).1.start, (hU' n).1.finish⟩)
    fun n s => (toOut_cont (hv n).1).comp_continuousOn ((hL n).shape.2.2.2.2.2.1.mono (N47_2Fin.walk_closed s))

end IGBlueprint.Lib.N50_2Fin.TailE
