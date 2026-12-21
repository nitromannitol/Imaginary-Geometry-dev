import IGBlueprint.Lib.N3_2PhysicalPrefixCapacity
import IGBlueprint.Lib.N3_2ActualColumnTrace

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE QuantumZipper InteractingSLE.Zhan.Retarget

/-- Borel inverse of a sampled physical capacity clock. The
restriction to rational times strictly before the actual source stop
avoids assigning a capacity at a terminal-contact endpoint. -/
def sampledCapacityInverse (C : ℝ≥0→ℝ≥0∞) (S u : ℝ≥0) : ℝ≥0 :=
  (⨆ q : ℚ,if 0≤(q:ℝ) ∧ (q:ℝ).toNNReal<S ∧ C (q:ℝ).toNNReal<ENNReal.ofReal (2*u)
    then ((q:ℝ).toNNReal:ℝ≥0∞) else 0).toNNReal

theorem measurable_sampledCapacityInverse {Ω : Type} [MeasurableSpace Ω]
    {C : Ω→ℝ≥0→ℝ≥0∞} {S u : Ω→ℝ≥0}
    (hC : ∀ t,Measurable (fun ω=>C ω t)) (hS : Measurable S) (hu : Measurable u) :
    Measurable (fun ω=>sampledCapacityInverse (C ω) (S ω) (u ω)) := by
  unfold sampledCapacityInverse
  apply ENNReal.measurable_toNNReal.comp
  apply Measurable.iSup
  intro q
  by_cases hq : 0≤(q:ℝ)
  · simp only [hq,true_and]
    exact Measurable.ite ((measurableSet_lt measurable_const hS).inter
      (measurableSet_lt (hC _) (ENNReal.measurable_ofReal.comp
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp hu))))) measurable_const measurable_const
  · simp [hq,measurable_const]

/-- When the sampled clock is the actual capacity of the protected
image hull, the Borel read equals its genuine inverse at every
strictly interior capacity time. -/
theorem sampledCapacityInverse_eq {v : ℝ→ℝ} {S u : ℝ≥0} (hv : IsRate v S)
    (hu : (u:ℝ)<clk v S)
    {C : ℝ≥0→ℝ≥0∞} (hC : ∀ t<S,C t=ENNReal.ofReal (2*clk v t)) :
    (sampledCapacityInverse C S u:ℝ)=invClk v u := by
  let t := invClk v u
  have ht := hv.invClk_mem ⟨u.coe_nonneg,hu.le⟩
  have hclk : clk v t=u := hv.clk_invClk ⟨u.coe_nonneg,hu.le⟩
  have htS : t<S := by
    rcases ht.2.eq_or_lt with he|he
    · rw [he] at hclk;linarith
    · exact he
  let c q := if 0≤(q:ℝ) ∧ (q:ℝ).toNNReal<S ∧ C (q:ℝ).toNNReal<ENNReal.ofReal (2*u)
    then ((q:ℝ).toNNReal:ℝ≥0∞) else 0
  have hUpper : (⨆ q : ℚ,c q)≤ENNReal.ofReal t := by
    apply iSup_le
    intro q
    dsimp [c]
    split_ifs with hh
    · rw [hC _ hh.2.1] at hh
      have hqi : ((q:ℝ).toNNReal:ℝ)∈Icc 0 S := ⟨(q:ℝ).toNNReal.coe_nonneg,NNReal.coe_le_coe.2 hh.2.1.le⟩
      have hclkq : clk v (q:ℝ).toNNReal<u := by
        have he := (ENNReal.ofReal_lt_ofReal_iff' (by positivity : 0≤2*(u:ℝ))).1 hh.2.2
        linarith
      have hqle : ((q:ℝ).toNNReal:ℝ)≤t := by
        by_contra! hn
        have hf := hv.clk_lt ht hqi hn
        rw [hclk] at hf
        linarith
      rw [←ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hqle
    · exact bot_le
  have hLower : ENNReal.ofReal t≤⨆ q : ℚ,c q := by
    apply ENNReal.le_of_forall_pos_lt_add
    intro ε hε _
    by_cases hεt : t≤ε
    · exact (ENNReal.ofReal_le_ofReal hεt).trans (le_add_of_nonneg_left bot_le)
    · obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (show max 0 (t-ε)<t by
        exact max_lt (by linarith) (by linarith))
      have hq : 0≤(q:ℝ) := (le_max_left _ _).trans hq₁.le
      have hqi : ((q:ℝ).toNNReal:ℝ)∈Icc 0 S := by rw [Real.coe_toNNReal _ hq];exact ⟨hq,(hq₂.trans htS).le⟩
      have hqS : (q:ℝ).toNNReal<S := by rw [←NNReal.coe_lt_coe,Real.coe_toNNReal _ hq];exact hq₂.trans htS
      have hqclk : clk v (q:ℝ).toNNReal<clk v t := hv.clk_lt hqi ht (by rwa [Real.coe_toNNReal _ hq])
      have hqt : C (q:ℝ).toNNReal<ENNReal.ofReal (2*u) := by
        rw [hC _ hqS,←hclk]
        exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith,by linarith [hv.clk_nonneg ht]⟩
      have hqmem : c q=((q:ℝ).toNNReal:ℝ≥0∞) := by simp [c,hq,hqS,hqt]
      have he : t<(q:ℝ)+ε := by linarith [(le_max_right 0 (t-ε)).trans_lt hq₁]
      have herr := (ENNReal.ofReal_le_ofReal he.le)
      rw [ENNReal.ofReal_add hq hε.le,ENNReal.ofReal_eq_coe_nnreal,←hqmem] at herr
      exact herr.trans (add_le_add_right (le_iSup c q) _)
  have hEq := le_antisymm hUpper hLower
  change ((⨆ q : ℚ,c q).toNNReal:ℝ)=t
  rw [hEq,ENNReal.toNNReal_ofReal,Real.coe_toNNReal t ht.1]

end IGBlueprint.Lib.N3_2
