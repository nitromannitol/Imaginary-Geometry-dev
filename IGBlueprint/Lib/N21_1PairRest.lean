import IGBlueprint.Lib.N21_1PairCutWord

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Restricting the frozen radial path at a time through its lifetime
preserves the frozen continuation condition. -/
theorem radial_rest_frozen {a : CircleWord} {R : Radial} (hs : R.frozen a)
    {s : ℝ≥0} (hsl : (s:ℝ≥0∞) ≤ R.life) : (R.rest s).frozen (R.atCut a s) := by
  refine ⟨hs.1.comp (continuous_const.add continuous_id),
    fun i => (hs.2.1 i).comp (continuous_const.add continuous_id),?_,?_⟩
  · intro i hi
    funext t
    change R.V i (s+t) = 0
    rw [hs.2.2.1 i (by simpa only [cutWord_length] using hi)]
  · intro t ht
    have hl : R.life ≤ ((s+t:ℝ≥0):ℝ≥0∞) := by
      rw [ENNReal.coe_add,← add_tsub_cancel_of_le hsl]
      exact add_le_add (le_refl _) ht
    have hfin := ne_top_of_le_ne_top ENNReal.coe_ne_top hl
    have hsl' : s ≤ R.life.toNNReal := by
      rw [← ENNReal.coe_le_coe,ENNReal.coe_toNNReal hfin]
      exact hsl
    have htime : s+(R.life-s).toNNReal = R.life.toNNReal := by
      rw [ENNReal.toNNReal_sub ENNReal.coe_ne_top,ENNReal.toNNReal_coe,add_tsub_cancel_of_le hsl']
    simpa only [Radial.rest,htime] using hs.2.2.2 (s+t) hl

/-- Translating time to a cut preserves the frozen integrated radial
SDE, its labels, its killing convention and both zero-occupation
conditions. No stochastic restart law is used here. -/
theorem radial_rest_solves {q μ : ℝ} {a : CircleWord} {R : Radial} {B : Angle}
    (hs : R.solves q μ a B) {s : ℝ≥0} (hsl : (s:ℝ≥0∞) ≤ R.life) :
    (R.rest s).solves q μ (R.atCut a s) (fun t => B (s+t)-B s) := by
  refine ⟨radial_rest_frozen hs.1 hsl,?_⟩
  intro t ht
  have ht' : ((s+t:ℝ≥0):ℝ≥0∞) ≤ R.life := by
    rw [ENNReal.coe_add,← add_tsub_cancel_of_le hsl]
    exact add_le_add (le_refl _) ht
  have heq : (t:ℝ≥0∞) = (R.rest s).life ↔ ((s+t:ℝ≥0):ℝ≥0∞) = R.life := by
    constructor
    · intro h
      rw [ENNReal.coe_add,h]
      exact add_tsub_cancel_of_le hsl
    · intro h
      change (t:ℝ≥0∞) = R.life-s
      rw [← h,ENNReal.coe_add,ENNReal.add_sub_cancel_left ENNReal.coe_ne_top]
  have hst := hs.2 (s+t) ht'
  have hss := hs.2 s hsl
  have hsplit (i : a.Idx) : cotInt (R.gap a i) (s+t) = cotInt (R.gap a i) s+
      cotInt ((R.rest s).gap (R.atCut a s) (cutLabel R a s i)) t := by
    have hc : Continuous (R.gap a i) := ((hs.1.2.1 _).add continuous_const).sub hs.1.1
    have hi := GapContraction.intervalIntegrable_cot hc ((hst.2.2.1 i).1)
    rw [rest_gap_cutLabel]
    exact integral_split_shift (f := fun u => Real.cot (R.gap a i u/2)) hi
  refine ⟨?_,?_,?_,?_⟩
  · rw [rest_atCut]
    exact hst.1
  · rw [rest_atCut,heq]
    exact hst.2.1
  · intro j
    obtain ⟨i,rfl⟩ := (cutLabel R a s).surjective j
    refine ⟨?_,?_⟩
    · rw [rest_gap_cutLabel]
      exact noCollisionTime_cut ((hst.2.2.1 i).1)
    · have hVt := (hst.2.2.1 i).2
      have hVs := (hss.2.2.1 i).2
      rw [hsplit i] at hVt
      change R.V i.val (s+t) = (R.atCut a s).v (cutLabel R a s i)+cotInt ((R.rest s).gap (R.atCut a s) (cutLabel R a s i)) t
      rw [cutLabel_v,hVt,hVs]
      ring
  · have hsum : (∑ i : a.Idx, a.ρ i*cotInt (R.gap a i) (s+t)) =
        (∑ i : a.Idx, a.ρ i*cotInt (R.gap a i) s)+
        ∑ j : (R.atCut a s).Idx, (R.atCut a s).ρ j*cotInt ((R.rest s).gap (R.atCut a s) j) t := by
      rw [← Equiv.sum_comp (cutLabel R a s),← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hsplit i,cutLabel_ρ,mul_add]
    have hWt := hst.2.2.2
    have hWs := hss.2.2.2
    rw [hsum,NNReal.coe_add] at hWt
    change R.W (s+t) = R.W s + Real.sqrt q*(B (s+t)-B s)+q*μ*t-
      (∑ j : (R.atCut a s).Idx, (R.atCut a s).ρ j*cotInt ((R.rest s).gap (R.atCut a s) j) t)/2
    rw [hWt,hWs]
    ring

end IGBlueprint.Lib.N21_1Pair
