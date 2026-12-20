import IGBlueprint.Lib.N1_1InteriorTests
import IGBlueprint.Lib.N1_1PhysicalTail

/-! Interior tests on the raw gap, in a form stable under changing the
conull set on which the observations were represented. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff

open IGBlueprint
open scoped ENNReal

def InteriorData (P : Measure Curve) (y m σ : ℝ) : Prop :=
  ∃ (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Curve)) (Y : ℝ≥0 → Curve → ℝ),
    StronglyAdapted F Y ∧ (∀ c, Continuous (Y · c)) ∧ (∀ c, Y 0 c = 0) ∧
    (∀ᵐ c ∂P, ∀ r : ℝ, 0 ≤ r →
      gapR univ y c (physT (sGap Y y c) r) = sGap Y y c r) ∧
    ∀ (n : ℕ) (k : ℝ≥0),
      Martingale (fun s c => logM Y n y m σ (min s (exitT Y k c)) c) F P ∧
      Martingale (fun s c => logM Y n y m σ (min s (exitT Y k c)) c ^ 2 -
        logA Y n y σ (min s (exitT Y k c)) c) F P

theorem interior_data {G : ℝ → Measure Curve}
    (hdil : ∀ x, 0 ≤ x → ∀ a : ℝ, 0 < a → inChart (dilation a) (G x) = G (a * x))
    (hR : ∀ x, 0 ≤ x → RestartU (G x) (MarkQ G x)) :
    ∃ m σ : ℝ, 0 ≤ σ ∧ ∀ y, 0 < y → InteriorData (G y) y m σ := by
  obtain ⟨m,σ,hσ,h⟩ := interior_tests hdil hR
  refine ⟨m,σ,hσ,fun y hy => ?_⟩
  obtain ⟨E,hE,he,hg⟩ := exists_measurable_ae (ae_goodD_family hdil hR y hy.le)
  obtain ⟨S,Ψ,hv,-,hS,hsub,hC,-,ha,hc,hm⟩ := h y hy E hE hg (mem_ae_iff.2 he)
  refine ⟨_,procY E S y,ha,hc,?_,?_,fun n k => (hm n k).1⟩
  · intro c
    by_cases hs : c ∈ S
    · simp only [procY,indicator_of_mem hs,ENNReal.coe_zero]
      exact logGap_zero hy (hsub hs) (hg _ (hsub hs))
    · simp only [procY,indicator_of_notMem hs]
  · filter_upwards [hS] with c hs
    rw [← gapR_congr (hsub hs) (mem_univ c) y]
    exact fun _ hr => gap_phys_eq hy hs (hC c hs) hr

end IGBlueprint.Lib.N1_1.GapCutoff
