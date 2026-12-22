import IGBlueprint.Lib.N38_6FinDefs
import IGBlueprint.Lib.N23_1FinGen
import IGBlueprint.Lib.N23_1SeedAvoid
import IGBlueprint.S20

/-!
# Node 38.6: the assembly

`n38_6_of`: the frozen statement, with the definitions of its own file written out, from the steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {q ρ μ : ℝ}

/-- The law of the stationary ray. -/
theorem wp_law' (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) : PlaneLaw q ρ μ (wpLaw q ρ μ) :=
  Classical.epsilon_spec (N20_0.exists_planeLaw hq hρ)

/-- The stationary ray is generated, goes to infinity and never returns to the origin. -/
theorem wp_reg (μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) : ∀ᵐ e ∂wpLaw q ρ μ,
    e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ) ∧ ∀ t, e.η t ≠ 0 := by
  have hP := wp_law' μ hq hρ
  have := hP.1
  have hgen : ∀ᵐ e ∂wpLaw q ρ μ, e.generated := hP.2.1.mono fun _ h => h.1
  have htr : ∀ᵐ e ∂wpLaw q ρ μ, Tendsto e.η atTop (Bornology.cobounded ℂ) :=
    (n20_1 q ρ μ hq hρ).2.mono fun e he => N24_5.tendsto_cobounded_of_pt he
  have hne : ∀ᵐ e ∂wpLaw q ρ μ, ∀ t, e.η t ≠ 0 :=
    N23_1.ae_nonzero_of_stationary_transient (hgen.mono fun e he => N24_5.continuous_η_of_generated he) htr
      fun s => (hP.2.2 s).1
  filter_upwards [hgen, htr, hne] with e h1 h2 h3 using ⟨h1, h2, h3⟩

/-- **The frozen statement from the steps.** -/
theorem n38_6_of (fresh : FreshStep) (acc : AccessStep) (dc : DiskCount) (pc : PlaneCount) (inw : InwardStep)
    (gap : GapStep) (start : StartStep) (back : BackStep)
    (K ρ μ : ℝ) (M : ℕ) (hK : 4 < K) (hr : crit K < ρ) (hm : ∀ᵐ a ∂wpLaw K ρ μ, PlaneMul a M) :
    (∀ w, ∀ v ∈ Icc (0 : ℝ) fullTurn, ∀ᵐ r ∂OneRadial K ρ (-μ) w v, DiskMul r M) ∧
    ∀ s, ∀ᵐ a ∂wpLaw K ρ μ,
      (a.η s ≠ 0 ∧ a.η s ∉ a.η '' Iio s) ∧ accesses (a.inv s) (pt (a.η s)) = {cpt (a.w s)} := by
  have hK0 : 0 < K := by linarith
  have hρ : -2 < ρ := by unfold crit at hr; linarith
  have hreg := wp_reg μ hK0 hρ
  have := (wp_law' μ hK0 hρ).1
  refine ⟨fun w v hv => ?_, fun s => ?_⟩
  · have h1 : ∀ᵐ a ∂wpLaw K ρ μ, ∃ m, M = m + 1 ∧ MulP a m := by
      filter_upwards [hreg, hm] with a ha hma using pc a ha.1 ha.2.1 ha.2.2 M hma
    obtain ⟨a, m, rfl, -⟩ := h1.exists
    have h2 : ∀ᵐ a ∂wpLaw K ρ μ, MulP a m := h1.mono fun a ⟨m', he, h⟩ => by
      rwa [Nat.succ_injective he] 
    have h3 := gap K ρ μ m hK0 hρ (inw K ρ μ m hK0 hρ h2)
    filter_upwards [start K ρ (-μ) m hK0 hρ h3 w v hv, N23_1Fin.ae_allGen (w := w) (μ := -μ) hK0 hρ hv,
      (n20_1 K ρ (-μ) hK0 hρ).1 w v hv] with r h4 hA h5
    exact dc r hA h5.1 m (back r.W hA m h4)
  · filter_upwards [fresh K ρ μ hK0 hρ s, hreg] with a h1 h2
    exact ⟨h1, acc a h2.1 s h1.1 h1.2⟩

end IGBlueprint.Lib.N38_6Fin
