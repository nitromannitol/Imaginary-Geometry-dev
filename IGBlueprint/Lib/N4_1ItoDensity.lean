import IGBlueprint.Lib.N4_1ItoTime
import IGBlueprint.Lib.N4_1ItoOscillation

/-! Identification of the compensation increment by time and space
derivatives. The three integrators may be stopped at a sample-dependent
time. Their densities may be singular on a null set of times. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

def chartComp (D H : ℝ≥0 → ℝ) (R : ℝ≥0 × ℝ≥0 → ℝ) (ρ b a : ℝ → ℝ) (r : ℝ) : ℝ :=
  R (r.toNNReal,r.toNNReal)*ρ r + D r.toNNReal*b r + H r.toNNReal*a r

structure ChartDensities (A B J L D H : ℝ≥0 → ℝ) (R : ℝ≥0 × ℝ≥0 → ℝ)
    (Z : ℝ≥0 → ℝ≥0 → ℝ) (ρ b a : ℝ → ℝ) : Prop where
  clock : ∀ u v : ℝ≥0, IntervalIntegrable ρ volume u v
  drift : ∀ u v : ℝ≥0, IntervalIntegrable b volume u v
  bracket : ∀ u v : ℝ≥0, IntervalIntegrable a volume u v
  temporal : ∀ u v : ℝ≥0, IntervalIntegrable (fun r : ℝ => R (r.toNNReal,v)*ρ r) volume u v
  total : ∀ u v : ℝ≥0, IntervalIntegrable (chartComp D H R ρ b a) volume u v
  intB : ∀ u v : ℝ≥0, B v-B u = ∫ r in (u:ℝ)..v, b r
  intA : ∀ u v : ℝ≥0, A v-A u = ∫ r in (u:ℝ)..v, a r
  intZ : ∀ u v : ℝ≥0, Z v v-Z u v = ∫ r in (u:ℝ)..v, R (r.toNNReal,v)*ρ r
  intJ : ∀ u v : ℝ≥0, J v-J u = ∫ r in (u:ℝ)..v, chartComp D H R ρ b a r
  intL : ∀ u v : ℝ≥0, L v-L u = ∫ r in (u:ℝ)..v, |ρ r|+|b r|+|a r|

variable {X M A B J L D H : ℝ≥0 → ℝ} {R : ℝ≥0 × ℝ≥0 → ℝ} {Z : ℝ≥0 → ℝ≥0 → ℝ}
  {ρ b a : ℝ → ℝ}

theorem ChartDensities.drift_le (h : ChartDensities A B J L D H R Z ρ b a)
    {u v : ℝ≥0} (huv : u ≤ v) : |B v-B u| ≤ L v-L u := by
  rw [h.intB,h.intL]
  exact drift_control (NNReal.coe_le_coe.2 huv) (h.clock u v) (h.drift u v) (h.bracket u v)

theorem ChartDensities.estimate (h : ChartDensities A B J L D H R Z ρ b a)
    {e : ℝ} {u v : ℝ≥0} (huv : u ≤ v) (hc : CellBounds X M B D H R e u v) :
    VariationEstimate X M B A D H J L Z e u v := by
  refine ⟨hc.1,hc.2.1,hc.2.2.1,?_⟩
  rw [h.intZ,h.intB,h.intA,h.intJ,h.intL]
  refine temporal_remainder (NNReal.coe_le_coe.2 huv) (h.clock u v) (h.drift u v)
    (h.bracket u v) (h.temporal u v) (h.total u v) ?_
  intro r hr
  have hm : r.toNNReal ∈ Icc u v := by
    rw [mem_Icc,← NNReal.coe_le_coe,← NNReal.coe_le_coe,
      Real.coe_toNNReal _ (u.coe_nonneg.trans hr.1)]
    exact hr
  obtain ⟨hr',hd,hh⟩ := hc.2.2.2 r.toNNReal hm
  refine le_trans (le_of_eq ?_) (abs_weighted_three (a := ρ r) (b := b r) (c := a r) hr' hd hh)
  unfold chartComp
  congr 1
  ring

end IGBlueprint.Lib.N4_1
