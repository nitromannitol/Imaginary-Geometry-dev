import IGBlueprint.Lib.N47_4FinInh

/-!
# Node 47.4, the last cell: convergence of the means along the changes of the charts
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_5Fin (value_bd)

variable {K : ℝ} {w : Word} {u : ℂ} {R : RoundCell} {Q : ℕ → RoundCell} {φ : ℕ → ℂ → ℂ} {ρ : ℕ → ℝ}

theorem cln_bd (hK4 : 4 < K) {d : RoundCell} (h : d.inherits K w u) (x : ℝ) : |cln d.b x| ≤ lam K * (crit K + 3) := by
  have hK : 0 < K := by linarith
  have hl : 0 < lam K := N17_1Fin.lam_pos hK
  have hc : 1 < crit K + 3 := by unfold crit; linarith
  have hb : ∀ y : ℝ, y ≠ 0 → y ∉ d.b.changes → |d.b.value y| ≤ lam K * (crit K + 3) := fun y hy hn => by
    obtain ⟨s, hs⟩ : ∃ s : Side, y ∈ s.ray := N9_3Fin.sign_pos_or hy
    obtain ⟨h1, h2⟩ := value_bd hK h.1 h.2.1 h.2.2.1 hs hn
    have h3 : |d.b.value y| = |s.sign * d.b.value y| := by
      rw [abs_mul]; cases s <;> simp [Side.sign]
    rw [h3, abs_le]
    exact ⟨h1.le, by nlinarith⟩
  by_cases hx : x ∈ d.b.changes
  · rw [cln_on hx, abs_zero]; positivity
  · rw [cln_off hx]
    by_cases h0 : x = 0
    · have h1 := h.1 x fun hh => hx (Finset.mem_coe.1 hh)
      have h2 : ∀ᶠ y in 𝓝[≠] x, d.b.value y = d.b.value x ∧ y ∉ d.b.changes := by
        refine nhdsWithin_le_nhds ?_
        filter_upwards [h1, d.b.changes.finite_toSet.isClosed.isOpen_compl.mem_nhds fun hh => hx (Finset.mem_coe.1 hh)] with y a b
        exact ⟨a, fun hh => b (Finset.mem_coe.2 hh)⟩
      obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := (h2.and self_mem_nhdsWithin).exists
      rw [← hy1]
      exact hb y (fun e => hy3 (e.trans h0.symm)) hy2
    · exact hb x h0 hx

/-- **The values converge.** -/
theorem val_conv (h : ∀ n, Tail R (Q n) u (φ n) (ρ n)) (hρ : Tendsto ρ atTop (𝓝 0)) (hφ : ∀ x : ℝ, x ≠ 0 → Tendsto (fun n => φ n x) atTop (𝓝 x))
    (hi : R.inherits K w u) (hi' : ∀ n, (Q n).inherits K w u) (hp : ∀ x : ℝ, R.chart u (realPt x) ≠ pole) {x : ℝ}
    (hx : x ∉ insert (0 : ℝ) (R.b.changes : Set ℝ)) : ∀ᶠ n in atTop, x ∉ (Q n).b.changes → (Q n).b.value x = R.b.value x := by
  simp only [mem_insert_iff, not_or] at hx
  obtain ⟨h0, h1⟩ := hx
  have h2 : ∀ᶠ y in 𝓝 x, R.b.value y = R.b.value x ∧ y ∉ R.b.changes ∧ |x| / 2 < |y| := by
    filter_upwards [hi.1 x h1, R.b.changes.finite_toSet.isClosed.isOpen_compl.mem_nhds h1,
      continuous_abs.continuousAt.eventually (lt_mem_nhds (show |x| / 2 < |x| by have := abs_pos.2 h0; linarith))] with y a b c
    exact ⟨a, fun hh => b (Finset.mem_coe.2 hh), c⟩
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h2
  have h3' : ∀ y ∈ Icc (x - δ / 2) (x + δ / 2), R.b.value y = R.b.value x ∧ y ∉ R.b.changes ∧ |x| / 2 < |y| := fun y hy => h3 (by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hle : x - δ / 2 ≤ x + δ / 2 := by linarith
  have hn : ∀ y ∈ Icc (x - δ / 2) (x + δ / 2), y ≠ 0 := fun y hy e => by
    have h4 := (h3' y hy).2.2
    rw [e, abs_zero] at h4; linarith [abs_nonneg x]
  have hre : ∀ y ∈ Icc (x - δ / 2) (x + δ / 2), Tendsto (fun n => (φ n y).re) atTop (𝓝 y) := fun y hy => by
    have := (Complex.continuous_re.tendsto _).comp (hφ y (hn y hy))
    rwa [Complex.ofReal_re] at this
  filter_upwards [(hre _ (left_mem_Icc.2 hle)).eventually (gt_mem_nhds (show x - δ / 2 < x by linarith)),
    (hre _ (right_mem_Icc.2 hle)).eventually (lt_mem_nhds (show x < x + δ / 2 by linarith)),
    hρ.eventually (gt_mem_nhds (show 0 < |x| / 2 by have := abs_pos.2 h0; linarith))] with n a1 a2 a3 hx
  have hO : Icc (x - δ / 2) (x + δ / 2) ⊆ Out (ρ n) := fun y hy => a3.trans (h3' y hy).2.2
  obtain ⟨y, hy, hyx⟩ := intermediate_value_Icc hle ((h n).cont.mono hO) ⟨a1.le, a2.le⟩
  have hyx' : (φ n y).re = x := hyx
  have h5 := (h n).same_val hi (hi' n) (hO hy) (h3' y hy).2.1 (by rw [hyx']; exact hx) (hp y)
  rw [hyx'] at h5
  exact h5.trans (h3' y hy).1

/-- The mean in a cell, in the coordinate of the chart. -/
def cellMean (K : ℝ) (R : RoundCell) (ξ : ℂ) : ℝ := R.b.mean ξ + chi (dual K) * R.arg ξ

variable {z₀ : ℂ}

/-- **The means converge**, and they are bounded off half-discs. -/
theorem cell_conv (hK4 : 4 < K) (h : ∀ n, Tail R (Q n) u (φ n) (ρ n)) (hF : Fac (localCoord (R.chart u)) (fun n => localCoord ((Q n).chart u)) φ ρ (fun n => (Q n).turn) z₀)
    (hL : PairLift (closure H) (localCoord (R.chart u)) R.turn)
    (hT : ∀ s : ℝ, 0 < s → ∀ᶠ n in atTop, ρ n < s ∧ ∀ z ∈ Ann s, ∀ w ∈ Ann s, z ≠ w →
      φ n z ≠ φ n w ∧ R.turn z w = (Q n).turn (φ n z) (φ n w) + (quo (φ n) z w).arg)
    (hi : R.inherits K w u) (hi' : ∀ n, (Q n).inherits K w u) (hp : ∀ x : ℝ, R.chart u (realPt x) ≠ pole) :
    (∀ ξ ∈ H, Tendsto (fun n => cellMean K (Q n) (φ n ξ)) atTop (𝓝 (cellMean K R ξ))) ∧
      ∀ s : ℝ, 0 < s → ∀ᶠ n in atTop, ∀ ξ ∈ H, s < ‖ξ‖ →
        |cellMean K (Q n) (φ n ξ) - cellMean K R ξ| ≤ 2 * (lam K * (crit K + 3)) + |chi (dual K)| := by
  have hφ : ∀ {z : ℂ}, z ∈ closure H → z ≠ 0 → Tendsto (fun n => φ n z) atTop (𝓝 z) := fun hz h0 =>
    Trans.near_pt hF.tr hF.lim hF.mem hF.one hF.keep hz h0
  have hx : ∀ x : ℝ, (x : ℂ) ∈ closure H := fun x => clH.2 (by simp)
  have harg : ∀ {s η : ℝ}, 0 < s → 0 < η → ∀ᶠ n in atTop, ∀ z ∈ H, s < ‖z‖ → |R.arg z - (Q n).arg (φ n z)| ≤ η := fun hs hη => hF.arg_conv hL hT hs hη
  refine ⟨fun ξ hξ => ?_, fun s hs => ?_⟩
  · have h0 : ξ ≠ 0 := fun e => by rw [e] at hξ; exact lt_irrefl (0 : ℝ) hξ
    have h1 : Tendsto (fun n => (Q n).b.mean (φ n ξ)) atTop (𝓝 (R.b.mean ξ)) :=
      mean_conv hi.1 (fun n => (hi' n).1) (fun n x => cln_bd hK4 (hi' n) x) (S := insert (0 : ℝ) (R.b.changes : Set ℝ))
        ((R.b.changes.countable_toSet).insert 0) (fun x hx' => val_conv h hF.lim (fun x h0 => hφ (hx x) (by exact_mod_cast h0)) hi hi' hp hx') hξ
        (hφ (subset_closure hξ) h0)
    have h2 : Tendsto (fun n => (Q n).arg (φ n ξ)) atTop (𝓝 (R.arg ξ)) := by
      rw [Metric.tendsto_atTop']
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.1 (harg (half_pos (norm_pos_iff.2 h0)) (half_pos hε))
      refine ⟨N, fun n hn => ?_⟩
      have h3 := hN n hn.le ξ hξ (by linarith [norm_pos_iff.2 h0])
      rw [dist_comm, Real.dist_eq]; linarith
    exact h1.add (h2.const_mul _)
  · filter_upwards [harg hs one_pos, (hF.lim).eventually (gt_mem_nhds hs)] with n h1 h2 ξ hξ hs'
    have h3 := h1 ξ hξ hs'
    have a1 := mean_le hi.1 (cln_bd hK4 hi) hξ
    have a2 := mean_le (hi' n).1 (cln_bd hK4 (hi' n)) ((hF.tr n).up ξ hξ (h2.trans hs'))
    have e : cellMean K (Q n) (φ n ξ) - cellMean K R ξ = (Q n).b.mean (φ n ξ) - R.b.mean ξ - chi (dual K) * (R.arg ξ - (Q n).arg (φ n ξ)) := by
      unfold cellMean; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have a3 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (chi (dual K)))
    have a4 := abs_sub ((Q n).b.mean (φ n ξ)) (R.b.mean ξ)
    linarith

end IGBlueprint.Lib.N47_4Fin
