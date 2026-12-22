import IGBlueprint.Lib.N27_1Hyp

/-! Node 27.1 (board draft, igc-c2), step A1: identify the law in `WallTrial` from 22.1.
`maximal p U m` is the epsilon of `Maximal p U m (exhauster U)`, and `exhauster U` is the epsilon
of `Exhausts U`. Under `H22` both epsilons are attained, so the stopped coordinates of the maximal
law are the exit joints. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem flow_good' {k : ℝ} (hk : flowing k) : (Seed.flow k 0 0).good := by
  refine ⟨hk.1, ?_⟩
  simp only [Seed.flow, mul_zero, zero_div, add_zero]
  linarith [hk.2]

theorem exhausts_exhauster (h22 : H22) {p : Seed} {U : Window} {m : ℂ → ℝ} (hp : p.good)
    (hU : properData U m) : Exhausts U (exhauster U) := by
  obtain ⟨-, hex, -, -⟩ := h22 p U m hp hU
  exact Classical.epsilon_spec hex

theorem maximal_spec (h22 : H22) {p : Seed} {U : Window} {m : ℂ → ℝ} (hp : p.good)
    (hU : properData U m) : Maximal p U m (exhauster U) (maximal p U m) := by
  obtain ⟨-, -, huniq, -⟩ := h22 p U m hp hU
  exact Classical.epsilon_spec (huniq _ (exhausts_exhauster h22 hp hU)).exists

/-- The maximal law is a probability measure. -/
theorem isProb_maximal (h22 : H22) {p : Seed} {U : Window} {m : ℂ → ℝ} (hp : p.good)
    (hU : properData U m) : IsProbabilityMeasure (maximal p U m) :=
  (maximal_spec h22 hp hU).1

/-- Each stopped coordinate of the maximal law has the exit joint as its law. -/
theorem hasLawOn_maximal (h22 : H22) {p : Seed} {U : Window} {m : ℂ → ℝ} (hp : p.good)
    (hU : properData U m) (i : ℕ) :
    HasLawOn (maximal p U m) (fun x => (x.1 i, x.2)) (exitJoint p m (exhauster U i) U) :=
  (maximal_spec h22 hp hU).2.2 i

/-- **(e4) index decoder** (premise 26.1, clause 2). On the divergent event, the exit indices of the
maximal ray are a measurable function of its prefix code. The decoded prefix event can therefore
carry the terminal index. -/
theorem exists_index_decoder (h22 : H22) (h26 : H26) {k : ℝ} (hk : flowing k) {U : Window}
    {m : ℂ → ℝ} (hU : properData U m) :
    ∃ ι : OpenPath → (ℕ → ℤ), Measurable ι ∧
      ∀ᵐ y ∂maximal (.flow k 0 0) U m, divergent U (Ray.code U y.1) →
        ι (Ray.code U y.1) = Ray.indices U y.1 := by
  have hp := flow_good' hk
  obtain ⟨-, hrec⟩ := h26 k hk U m hU
  obtain ⟨-, ι, hι, hae⟩ :=
    hrec (exhauster U) (exhausts_exhauster h22 hp hU) _ (maximal_spec h22 hp hU)
  exact ⟨ι, hι, ae_imp_of_ae_restrict hae⟩

end IGBlueprint.Lib.N27_1
