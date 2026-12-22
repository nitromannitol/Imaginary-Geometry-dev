import IGBlueprint.Lib.N27_4PocketCut

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar)

theorem landing_mark {e : Side} {Q : Stage} {P f : ℂ → ℂ} {a b : ℝ → ℂ}
    {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ}
    (h : PocketCut e.opp.sign Q P f a b X φ s₁ t₀)
    (hb : ContinuousOn b (Icc 0 1))
    {t : ℝ} (ht : t ∈ Ioo t₀ 1)
    (h₀ : b t ≠ a 0) (h₁ : b t ≠ a 1)
    {r : ℝ≥0} (hr : r < φ t) (hg : ∀ w ∈ Ioo r (φ t), (Q.η w).im ≠ 0) :
    ∃ q : ℚ, (q : ℝ) ∈ Ioo t₀ t ∧ r < φ q ∧
      ∀ u ∈ Ico (q : ℝ) t, b u ∉ a '' Icc 0 1 := by
  have htm : t ∈ Ico t₀ 1 := ⟨ht.1.le, ht.2⟩
  have hφ : ContinuousAt φ t :=
    h.φ_cont.continuousAt (Ico_mem_nhds ht.1 ht.2)
  have hbt : ContinuousAt b t :=
    hb.continuousAt (Icc_mem_nhds (h.t_mem.1.trans_lt ht.1) ht.2)
  have hev : ∀ᶠ x in 𝓝 t, r < φ x ∧ b x ≠ a 0 ∧ b x ≠ a 1 ∧ x ∈ Ioo t₀ 1 :=
    (hφ.eventually_const_lt hr).and ((hbt.eventually_ne h₀).and
      ((hbt.eventually_ne h₁).and (Ioo_mem_nhds ht.1 ht.2)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - ε < t by linarith)
  have hmem : ∀ u ∈ Ico (q : ℝ) t, u ∈ ball t ε := fun u hu => by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  have hq := hball q (hmem q ⟨le_rfl, hq2⟩)
  refine ⟨q, ⟨hq.2.2.2.1, hq2⟩, hq.1, fun u hu => ?_⟩
  rintro ⟨v, hv, hvu⟩
  obtain ⟨-, hu0, hu1, huI⟩ := hball u (hmem u hu)
  have hv0 : v ≠ 0 := fun h' => hu0 (by rw [← hvu, h'])
  have hv1 : v ≠ 1 := fun h' => hu1 (by rw [← hvu, h'])
  have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hv.1 hv0.symm, lt_of_le_of_ne hv.2 hv1⟩
  have hum : u ∈ Ico t₀ 1 := ⟨huI.1.le, huI.2⟩
  have hqm : (q : ℝ) ∈ Ico t₀ 1 := ⟨hq.2.2.2.1.le, hq.2.2.2.2⟩
  refine hg (φ u) ⟨?_, h.φ_mono hum htm hu.2⟩ (h.im_eq_zero hv' huI hvu)
  exact hq.1.trans_le (h.φ_mono.monotoneOn hqm hum hu.1)

end IGBlueprint.Lib.N27_4
