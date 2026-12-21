import IGBlueprint.Lib.N21_1DiskRestartTestApprox
import IGBlueprint.Lib.N21_1DiskCovLinear

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory InteractingSLE
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair
open LQGMetric

/-- The Green energy is measurable for any pointwise measurable smooth test family. -/
theorem measurable_diskTestEnergy {Ω : Type} [MeasurableSpace Ω] {ψ : Ω → DiskTest}
    (hψ : ∀ z,Measurable fun ω => ψ ω z) : Measurable fun ω => greenCov D (ψ ω) (ψ ω) := by
  obtain ⟨A,hAm,hA⟩ := exists_diskTest_approx hψ
  apply measurable_of_tendsto_metrizable (f := fun n ω => greenCov D (distGen dWin (A n ω)) (distGen dWin (A n ω)))
  · intro n
    exact (measurable_of_countable (fun i : ℕ×ℕ => greenCov D (distGen dWin i) (distGen dWin i))).comp (hAm n)
  · rw [tendsto_pi_nhds]
    exact fun ω => tendsto_disk_greenCov (hA ω (ψ ω) fun _ => rfl)

/-- A test family with bounded Green energy has countably valued measurable
approximants with a uniform Green energy bound and smooth convergence. -/
theorem exists_diskTest_boundedApprox {Ω : Type} [MeasurableSpace Ω] {ψ : Ω → DiskTest}
    (hψ : ∀ z,Measurable fun ω => ψ ω z) {K : ℝ} (hK : 0≤K)
    (hBound : ∀ ω,greenCov D (ψ ω) (ψ ω)≤K) :
    ∃ (d : Option (ℕ×ℕ) → DiskTest) (A : ℕ → Ω → Option (ℕ×ℕ)),(∀ n,Measurable (A n)) ∧
      (∀ n ω,greenCov D (d (A n ω)) (d (A n ω))≤K+1) ∧
      ∀ ω,Tendsto (fun n => d (A n ω)) atTop (𝓝 (ψ ω)) := by
  obtain ⟨B,hBm,hB⟩ := exists_diskTest_approx hψ
  let d (i : Option (ℕ×ℕ)) : DiskTest := i.elim 0 (distGen dWin)
  let A (n : ℕ) (ω : Ω) : Option (ℕ×ℕ) := if greenCov D (distGen dWin (B n ω)) (distGen dWin (B n ω))≤K+1 then some (B n ω) else none
  have h0 : greenCov D (0:DiskTest) (0:DiskTest)=0 := by
    simpa using disk_greenCov_smul_left RadGen.isOpen_D subset_rfl 0 (0:DiskTest) (0:DiskTest)
  refine ⟨d,A,?_,?_,?_⟩
  · intro n
    exact ((measurable_of_countable (fun i : ℕ×ℕ => some i)).comp (hBm n)).ite
      (measurableSet_le ((measurable_of_countable (fun i : ℕ×ℕ => greenCov D (distGen dWin i) (distGen dWin i))).comp (hBm n)) measurable_const) measurable_const
  · intro n ω
    by_cases h : greenCov D (distGen dWin (B n ω)) (distGen dWin (B n ω))≤K+1
    · simpa [A,d,h] using h
    · simp only [A,h,if_false,d,Option.elim_none]
      change greenCov D (0:DiskTest) (0:DiskTest)≤K+1
      rw [h0]
      linarith
  · intro ω
    have ht := hB ω (ψ ω) (fun _ => rfl)
    have hE := tendsto_disk_greenCov ht
    apply ht.congr'
    filter_upwards [hE.eventually (gt_mem_nhds (show greenCov D (ψ ω) (ψ ω)<K+1 by linarith [hBound ω]))] with n hn
    simp [A,d,hn.le]

end IGBlueprint.Lib.N21_1Pair
