import IGBlueprint.Lib.N27_1_TubePoints
import IGBlueprint.Lib.N27_1_DirectInside
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N3_2ChartGraph
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N27_1_HitSphOpen

/-! 27.1: staying in a route window before a time is Borel. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

def staysTube (p : HitCode) (c : C(ℝ, Sph)) (t : ℝ) :=
  c '' Ioo (0 : ℝ) t ⊆ pt '' points (hitObs p)

theorem StayGraph  :
    MeasurableSet {x : HitCode × C(ℝ, Sph) × ℝ | staysTube x.1 x.2.1 x.2.2} := by
  have hK : ∀ n : ℕ, MeasurableSet {x : HitCode × C(ℝ, Sph) × ℝ | ∀ u : ℝ,
      u < 1 / (n + 1 : ℝ) ∨ x.2.2 - 1 / (n + 1 : ℝ) < u ∨ x.2.1 u ∈ pt '' points (hitObs x.1)} := by
    intro n
    refine N3_2.all_open (p := fun (x : HitCode × C(ℝ, Sph) × ℝ) (u : ℝ) =>
      u < 1 / (n + 1 : ℝ) ∨ x.2.2 - 1 / (n + 1 : ℝ) < u ∨ x.2.1 u ∈ pt '' points (hitObs x.1)) ?_
    have hc : Continuous (fun z : (HitCode × C(ℝ, Sph) × ℝ) × ℝ => (z.1.1, z.1.2.1 z.2)) :=
      (continuous_fst.comp continuous_fst).prodMk (continuous_eval.comp
        ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
    exact (isOpen_lt continuous_snd continuous_const).union
      ((isOpen_lt (by fun_prop) continuous_snd).union (HitSphOpen.preimage hc))
  have e : {x : HitCode × C(ℝ, Sph) × ℝ | staysTube x.1 x.2.1 x.2.2} =
      ⋂ n : ℕ, {x : HitCode × C(ℝ, Sph) × ℝ | ∀ u : ℝ, u < 1 / (n + 1 : ℝ) ∨
        x.2.2 - 1 / (n + 1 : ℝ) < u ∨ x.2.1 u ∈ pt '' points (hitObs x.1)} := by
    ext ⟨p, c, t⟩
    simp only [mem_setOf_eq, mem_iInter, staysTube]
    constructor
    · intro h n u
      by_cases h1 : u < 1 / (n + 1 : ℝ)
      · exact Or.inl h1
      by_cases h2 : t - 1 / (n + 1 : ℝ) < u
      · exact Or.inr (Or.inl h2)
      have hp : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      exact Or.inr (Or.inr (h ⟨u, ⟨by linarith, by linarith⟩, rfl⟩))
    · rintro h _ ⟨u, hu, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hu.1 (sub_pos.2 hu.2))
      rcases h n u with h1 | h1 | h1
      · exact absurd h1 (not_lt.2 (hn.le.trans (min_le_left _ _)))
      · have := min_le_right u (t - u)
        linarith
      · exact h1
  rw [e]
  exact MeasurableSet.iInter hK

end IGBlueprint.Lib.N27_1
