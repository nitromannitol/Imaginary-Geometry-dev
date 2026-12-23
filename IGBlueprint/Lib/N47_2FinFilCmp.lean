import IGBlueprint.Lib.N17_1FinCond
import IGBlueprint.Lib.N19_1CorRead
import InteractingSLE.Spec.Supplement.GW4SafeRConnLaw

/-!
# Node 47.2, FillStep: one component between the two walks

`comp_bounds`: the data of a component between the walks lie between the two bounds of a filling word, because on a connector of a walk
the old data are beyond the critical height. `trav_fill`: if the relative path fills the half-plane, the counterflow visits every point of
the component.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N47_2Fin.Fil

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Theorem14
open IGBlueprint.Lib.N16_1Fin (Nice)
open IGBlueprint.Lib.N17_1Fin (lam_pos dual_dual)

variable {K : ℝ} {b : Steps}

/-- The data of a legal word: the bounds away from the critical heights. -/
def Safe (K : ℝ) (b : Steps) : Prop :=
  (∀ ξ < 0, ξ ∉ b.changes → b.value ξ < sleLambda K * (crit K + 3)) ∧
    ∀ ξ > 0, ξ ∉ b.changes → -(sleLambda K * (crit K + 3)) < b.value ξ

/-- **The data of a component are data of a filling word.** -/
theorem comp_bounds (hK : 4 < K) (hl : Safe K b) {wR wL : ExplSpec} (hR0 : wR.1 = 0) (hL0 : wL.1 = 0)
    {DR DL : ℕ → (ℝ≥0 → ℝ) × ℝ≥0∞} (hR : GW4Fix.WalkConnectorHeightBounds (dual K) b.value b.changes wR DR true)
    (hL : GW4Fix.WalkConnectorHeightBounds (dual K) b.value b.changes wL DL false)
    (sR : ∀ a ∈ (ExplState.run (dual K) b.value b.changes wR DR wR.2.2.length).2.1, a ⊆ Ici 0)
    (sL : ∀ a ∈ (ExplState.run (dual K) b.value b.changes wL DL wL.2.2.length).2.1, a ⊆ Iic 0)
    {V : Set ℂ} {c : InteractingSLE.Chart} (hch : IsComponentChart (ExplState.physSet (dual K) b.value b.changes wR DR)
      (ExplState.physSet (dual K) b.value b.changes wL DL) V c) (hVo : IsOpen V) {bC : ℝ → ℝ} {JC : Finset ℝ}
    (hpc : IsPiecewiseConstantBoundaryData bC JC)
    (hbd : IsComponentBoundaryData (dual K) b.value (ExplState.ordinarySet (dual K) b.value b.changes wR DR)
      (ExplState.ordinarySet (dual K) b.value b.changes wL DL) c.2.1 bC JC) :
    (N19_1Cor.cfW K ⟨bC, JC⟩).filling K := by
  have hK0 : 0 < K := by linarith
  have hlp := lam_pos hK0
  have hc : -2 < crit K := by unfold crit; linarith
  have hΛ := N17_1Fin.lam_shift hK0
  have hbig : sleLambda K < sleLambda K * (crit K + 3) := by nlinarith
  have key : ∀ y, y ≠ 0 → y ∉ JC → ∃ x : ℝ, bC x = bC y ∧ x ∉ JC ∧ (0 < y → 0 < x) ∧ (y < 0 → x < 0) ∧
      ∃ p : ℂ, Tendsto c.2.1 (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 p) ∧
        (0 < x → p ∈ ExplState.physSet (dual K) b.value b.changes wR DR) ∧
        (x < 0 → p ∈ ExplState.physSet (dual K) b.value b.changes wL DL) ∧ ∀ t ∈ insert 0 b.changes, p ≠ (t : ℂ) := by
    intro y hy0 hyJ
    obtain ⟨ε, hε, hloc⟩ := Metric.eventually_nhds_iff.1 (hpc y hyJ)
    have hδ : 0 < min ε |y| / 2 := half_pos (lt_min hε (abs_pos.2 hy0))
    have hδε : min ε |y| / 2 < ε := by linarith [min_le_left ε |y|]
    have hδy : min ε |y| / 2 < |y| := by linarith [min_le_right ε |y|, abs_pos.2 hy0]
    obtain ⟨x, hx, hxJ, p, hp, hpR, hpL, hpE⟩ :=
      GW3Word.exists_generic hch hVo (by linarith : y - min ε |y| / 2 < y + min ε |y| / 2) JC (insert 0 b.changes)
    have hdist : dist x y < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    refine ⟨x, hloc hdist, hxJ, fun hy => ?_, fun hy => ?_, p, hp, hpR, hpL, hpE⟩
    · rw [abs_of_pos hy] at hx hδy; linarith [hx.1]
    · rw [abs_of_neg hy] at hx hδy; linarith [hx.2]
  refine N19_1Cor.fill_of_bounds hK0 hpc JC.finite_toSet (fun y hy hyJ => ?_) fun y hy hyJ => ?_
  · obtain ⟨x, he, hxJ, -, hxneg, p, hp, -, hpL, hpE⟩ := key y hy.ne hyJ
    have hx := hxneg hy
    show sleLambda K ≤ bC y ∧ bC y < _
    rw [← he, (hbd x hxJ p hp).2 hx]
    split_ifs with hpo
    · rw [hΛ]; exact ⟨le_rfl, hbig⟩
    · rcases GW3Word.mem_physSet_cases (hpL hx) hpo with h0 | ⟨a, ha, t, ht, rfl⟩
      · exact absurd (by rw [h0, hL0]) (hpE 0 (Finset.mem_insert_self _ _))
      · have ht0 : t ≠ 0 := fun he => hpE 0 (Finset.mem_insert_self _ _) (by rw [he])
        have htJ : t ∉ b.changes := fun htJ => hpE t (Finset.mem_insert_of_mem htJ) rfl
        have h1 := hL a ha t ht (by rw [hL0]; exact ht0) htJ
        rw [dual_dual hK0] at h1
        exact ⟨h1, hl.1 t (lt_of_le_of_ne (sL a ha ht) ht0) htJ⟩
  · obtain ⟨x, he, hxJ, hxpos, -, p, hp, hpR, -, hpE⟩ := key y hy.ne' hyJ
    have hx := hxpos hy
    show _ < bC y ∧ bC y ≤ _
    rw [← he, (hbd x hxJ p hp).1 hx]
    split_ifs with hpo
    · rw [hΛ]; exact ⟨neg_lt_neg hbig, le_rfl⟩
    · rcases GW3Word.mem_physSet_cases (hpR hx) hpo with h0 | ⟨a, ha, t, ht, rfl⟩
      · exact absurd (by rw [h0, hR0]) (hpE 0 (Finset.mem_insert_self _ _))
      · have ht0 : t ≠ 0 := fun he => hpE 0 (Finset.mem_insert_self _ _) (by rw [he])
        have htJ : t ∉ b.changes := fun htJ => hpE t (Finset.mem_insert_of_mem htJ) rfl
        have h1 := hR a ha t ht (by rw [hR0]; exact ht0) htJ
        rw [dual_dual hK0] at h1
        exact ⟨hl.2 t (lt_of_le_of_ne (sR a ha ht) ht0.symm) htJ, h1⟩

/-- **A filled component is visited.** -/
theorem trav_fill {R L V : Set ℂ} (hVo : IsOpen V) {c : InteractingSLE.Chart} (hch : IsComponentChart R L V c) {a : Stage}
    (ha : Nice a) (hne : ∀ t : ℝ≥0, 0 < t → a.η t ≠ 0) (hfull : a.path.trace = closure half) {W : ℝ≥0 → ℝ}
    (ht : IsComponentTraversal c.2.1 W a.W) : V ⊆ counterflowCompletedRange W := by
  intro z hz
  have hζ : c.1 z ∈ QuantumZipper.H := hch.2.1 hz
  have hζ0 : c.1 z ≠ 0 := fun h => by
    have : (0 : ℝ) < (c.1 z).im := hζ
    rw [h] at this; simp at this
  have hξ : -(c.1 z)⁻¹ ∈ QuantumZipper.H := by
    show 0 < (-(c.1 z)⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hζ (Complex.normSq_pos.2 hζ0)
  have hm : pt (-(c.1 z)⁻¹) ∈ a.path.trace := by rw [hfull]; exact subset_closure ⟨_, hξ, rfl⟩
  rw [N9_2Path.trace_path ha.1] at hm
  obtain ⟨u, -, hu⟩ := hm
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, a.η s = -(c.1 z)⁻¹ := by
    unfold Stage.fromTime at hu
    split_ifs at hu with h1
    · exact ⟨_, OnePoint.coe_injective hu⟩
    · unfold Stage.endPoint at hu
      rw [ite_eq_left ha.2.1] at hu
      exact absurd hu.symm (OnePoint.coe_ne_infty _)
  have hs0 : 0 < s := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, ha.trace.1] at hs
    rw [← hs] at hξ
    exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hξ)
  obtain ⟨T, -, -, -, hpost⟩ := ht
  obtain ⟨p, hp1, hp2⟩ := hpost s hs0
  have e : -(a.η s)⁻¹ = c.1 z := by rw [hs, inv_neg, neg_neg, inv_inv]
  have h1 : Tendsto (fun y : ℝ => infinitySourceChart.2.1
      (QuantumZipper.fwdMapInv (fun r : ℝ => a.W r.toNNReal) s (y * Complex.I))) (𝓝[>] 0) (𝓝 (c.1 z)) := by
    have h2 := CounterflowRange.tendsto_radial_of_le ha.trace ha.2.2.1 ha.2.2.2 (t := s) le_top
    rw [← e]
    exact ((h2.inv₀ (hne s hs0)).neg)
  have h3 : ContinuousAt c.2.1 (c.1 z) :=
    ((GW3Word.differentiableOn_inv_of_isComponentChart hch hVo).continuousOn).continuousAt (QuantumZipper.isOpen_H.mem_nhds hζ)
  have h4 := tendsto_nhds_unique hp2 (h3.tendsto.comp h1)
  rw [hch.2.2.2.1.1 hz] at h4
  exact Or.inl ⟨T s, le_top, h4 ▸ hp1⟩

end IGBlueprint.Lib.N47_2Fin.Fil
