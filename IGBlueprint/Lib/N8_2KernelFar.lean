import QuantumZipper.Proofs.Complex.KernelBasic

/-! # 8.2 row 15 (C3): kernel convergence under a change near one boundary point

In the disk picture of a pocket, the far change of 8.2 alters the domain only near the image of
infinity, a boundary point `p`. If the changed domains agree with `D` outside balls around `p`
whose radii tend to `0`, and `p` is a limit of other frontier points of `D`, then the changed
domains converge to `D` in Carathéodory's kernel sense (`QuantumZipper.CA.Kernel.KernelConvergesTo`,
the hypothesis `hker` of Lib `N8_2Kernel.kernel_uniform`).

* `mem_frontier_of_local`: frontier membership only depends on the set near the point.
* `kernelConvergesTo_of_agree_far`: the kernel convergence. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N8_2KernelFar

/-- Frontier membership is local. -/
theorem mem_frontier_of_local {X : Type*} [TopologicalSpace X] {s t U : Set X} (hU : IsOpen U)
    {w : X} (hw : w ∈ U) (hst : ∀ z ∈ U, z ∈ s ↔ z ∈ t) (ht : w ∈ frontier t) :
    w ∈ frontier s := by
  rw [frontier, Set.mem_sdiff] at ht ⊢
  obtain ⟨hcl, hint⟩ := ht
  constructor
  · rw [mem_closure_iff_nhds] at hcl ⊢
    intro V hV
    obtain ⟨z, hzVU, hzt⟩ := hcl (V ∩ U) (inter_mem hV (hU.mem_nhds hw))
    exact ⟨z, hzVU.1, (hst z hzVU.2).2 hzt⟩
  · intro hs
    apply hint
    rw [mem_interior_iff_mem_nhds] at hs ⊢
    filter_upwards [hs, hU.mem_nhds hw] with z hzs hzU
    exact (hst z hzU).1 hzs

/-- **Kernel convergence for a change near one boundary point.** -/
theorem kernelConvergesTo_of_agree_far {G : ℕ → Set ℂ} {D : Set ℂ} {w₀ p : ℂ} {r : ℕ → ℝ}
    (hDo : IsOpen D) (hDc : IsConnected D) (hDu : D ≠ univ) (hw₀ : w₀ ∈ D)
    (hp : p ∈ closure (frontier D \ {p})) (hr : Tendsto r atTop (𝓝 0))
    (hagree : ∀ n z, r n < dist z p → (z ∈ G n ↔ z ∈ D))
    (hfr : ∀ n, (frontier (G n)).Nonempty) :
    QuantumZipper.CA.Kernel.KernelConvergesTo G D w₀ := by
  have hpf : p ∈ frontier D := (isClosed_frontier.closure_subset_iff.2 Set.sdiff_subset) hp
  have hpD : p ∉ D := by
    have h := hpf
    rw [hDo.frontier_eq] at h
    exact h.2
  have hev : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, r n < c := fun c hc => (tendsto_order.1 hr).2 c hc
  have hloc : ∀ n w, r n < dist w p → w ∈ frontier D → w ∈ frontier (G n) := fun n w hw hwD =>
    mem_frontier_of_local (U := {z | r n < dist z p})
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)) hw
      (fun z hz => hagree n z hz) hwD
  unfold QuantumZipper.CA.Kernel.KernelConvergesTo
  refine ⟨Or.inr ⟨hDo, hDc, hDu, hw₀, fun w hw => ?_⟩, fun w hw => ?_⟩
  · have hwp : 0 < dist w p := dist_pos.2 fun h => hpD (h ▸ hw)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hDo w hw
    refine ⟨ball w (min ε (dist w p / 2)), ball_mem_nhds w (lt_min hε (half_pos hwp)), ?_⟩
    filter_upwards [hev (dist w p / 2) (half_pos hwp)] with n hn z hz
    have hz1 : z ∈ ball w ε := ball_subset_ball (min_le_left _ _) hz
    have hz2 : dist z w < dist w p / 2 := lt_of_lt_of_le (mem_ball.1 hz) (min_le_right _ _)
    have hzp : r n < dist z p := by
      have h3 := dist_triangle w z p
      rw [dist_comm w z] at h3
      linarith
    exact (hagree n z hzp).2 (hball hz1)
  · have hnear : ∀ ε > 0, ∀ᶠ n in atTop, ∃ y ∈ frontier (G n), dist w y < ε := by
      intro ε hε
      obtain ⟨w', hw'D, hw'p, hww'⟩ : ∃ w' ∈ frontier D, w' ≠ p ∧ dist w w' < ε := by
        by_cases hwp : w = p
        · rw [hwp]
          obtain ⟨w', hw', hd⟩ := Metric.mem_closure_iff.1 hp ε hε
          exact ⟨w', hw'.1, hw'.2, hd⟩
        · exact ⟨w, hw, hwp, by simpa using hε⟩
      have hw'pos : 0 < dist w' p := dist_pos.2 hw'p
      filter_upwards [hev (dist w' p) hw'pos] with n hn
      exact ⟨w', hloc n w' hn hw'D, hww'⟩
    have hex : ∀ n : ℕ, ∃ y ∈ frontier (G n),
        dist w y < infDist w (frontier (G n)) + 1 / ((n : ℝ) + 1) := fun n =>
      (infDist_lt_iff (hfr n)).1 (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
    choose u hu hlt using hex
    refine ⟨u, hu, ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := (tendsto_order.1 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).2 (ε / 2)
      (half_pos hε)
    filter_upwards [hnear (ε / 2) (half_pos hε), h1] with n hn hn1
    obtain ⟨y, hy, hwy⟩ := hn
    have hinf : infDist w (frontier (G n)) ≤ dist w y := infDist_le_dist_of_mem hy
    have hl := hlt n
    rw [dist_comm]
    linarith

end IGBlueprint.Lib.N8_2KernelFar
