import IGBlueprint.Lib.N27_1_KeyDefs
import IGBlueprint.Lib.N27_1_RegionSet

/-! 27.1: curves that stay outside the key region near time zero form a Borel set. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N3_2

theorem EdgeOutside :
    MeasurableSet {x : BankKey × C(ℝ, ℂ) | ∀ᶠ t : ℝ in 𝓝 0, x.2 t ∉ keyRegion x.1} := by
  have e : {x : BankKey × C(ℝ, ℂ) | ∀ᶠ t : ℝ in 𝓝 0, x.2 t ∉ keyRegion x.1} =
      ⋃ n : ℕ, ⋂ t ∈ ball (0 : ℝ) (1 / (n + 1)),
        {x : BankKey × C(ℝ, ℂ) | x.2 t ∉ keyRegion x.1} := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨d, hd, hb⟩ := Metric.eventually_nhds_iff_ball.1 h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
      exact ⟨n, fun t ht => hb t (ball_subset_ball hn.le ht)⟩
    · rintro ⟨n, h⟩
      exact Filter.mem_of_superset (ball_mem_nhds _ (by positivity)) h
  rw [e]
  refine MeasurableSet.iUnion fun n => IsClosed.measurableSet (isClosed_biInter fun t _ => ?_)
  have hv : Continuous (fun x : BankKey × C(ℝ, ℂ) => x.2 t) :=
    (continuous_eval_const t).comp continuous_snd
  have hk : Continuous (fun x : BankKey × C(ℝ, ℂ) => x.1.1 (x.2 t)) :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk hv)
  have ho : IsOpen {x : BankKey × C(ℝ, ℂ) | x.2 t ∈ keyRegion x.1} :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp hv)).inter
      (isOpen_ne_fun hk continuous_const)
  exact ho.isClosed_compl

end IGBlueprint.Lib.N27_1
