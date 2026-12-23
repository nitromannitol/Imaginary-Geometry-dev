import IGBlueprint.Lib.N78_MvmTxt

/-!
# Node 78.1, `OnceStep`: its parts

`OnceStep` (Lib/N78_MvmTxt) has three clauses: the merge time `t` is positive, the merge point is visited once by the seed line, and the seed line
is injective from `t` on. The parts:

* `SeedOffStep`: the boundary line misses the seed point (all `0 < q < 4`; from 35.4). Proved: `N78_Mvs.seedOff`.
* `SeedSimpleStep`: for `q ≤ 8/3` the seed line is simple. Proved: `N78_Mvs.seedSimple`.
* `AfterInjStep` (`8/3 < q`): a part of the seed line which lies in the boundary line has no double point. Deterministic, from the injective
  logarithm of the seed line (62.7) and the simplicity of the boundary line.
* `NoDoubleStep` (`8/3 < q`): the merge point is not an earlier point of the seed line. The probabilistic part.

`onceStep_of` puts them together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_Mvs

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mvm

/-- **The boundary line misses the seed point.** -/
def SeedOffStep : Prop :=
  ∀ (q : ℝ) (w : Word) (z : ℂ), flowing q → w.legal → z ∈ H →
    ∀ᵐ h ∂w.field q, (seedCurve q w z 0 h).run 0 ∉ (graphPath q w h).trace

/-- **Below `8/3` the seed line is simple.** -/
def SeedSimpleStep : Prop :=
  ∀ (q : ℝ) (w : Word) (z : ℂ), flowing q → q ≤ 8 / 3 → z ∈ H → ∀ᵐ h ∂w.field q, (seedCurve q w z 0 h).Simple

/-- **Open.** A last part of the seed line which lies in the boundary line has no double point. -/
def AfterInjStep : Prop :=
  ∀ (q : ℝ) (w : Word) (z : ℂ), flowing q → 8 / 3 < q → w.legal → z ∈ H → ∀ᵐ h ∂w.field q, ∀ t ∈ Ioo (0 : ℝ) 1,
    (seedCurve q w z 0 h).run '' Icc t 1 ⊆ (graphPath q w h).trace → InjOn (seedCurve q w z 0 h).run (Icc t 1)

/-- **Open.** The boundary line does not merge with the seed line at an earlier point of the seed line. -/
def NoDoubleStep : Prop :=
  ∀ (q : ℝ) (w : Word) (z : ℂ), flowing q → 8 / 3 < q → w.legal → z ∈ H → ∀ᵐ h ∂w.field q, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
    (graphPath q w h).run s = (seedCurve q w z 0 h).run t → (∀ v ∈ Ico 0 s, (graphPath q w h).run v ∉ (seedCurve q w z 0 h).trace) →
    (seedCurve q w z 0 h).run t ≠ (seedCurve q w z 0 h).finish → (seedCurve q w z 0 h).run '' Icc t 1 ⊆ (graphPath q w h).trace →
      ∀ v ∈ Ioo 0 t, (seedCurve q w z 0 h).run v ≠ (seedCurve q w z 0 h).run t

/-- **`OnceStep`** from its parts. -/
theorem onceStep_of (h1 : SeedOffStep) (h2 : SeedSimpleStep) (h3 : AfterInjStep) (h4 : NoDoubleStep) : OnceStep := by
  intro q w z hq hw hz
  by_cases hq' : q ≤ 8 / 3
  · filter_upwards [h1 q w z hq hw hz, h2 q w z hq hq' hz] with h a b s hs t ht he hoff hne hsub
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun e => a ⟨s, hs, by rw [he, ← e]⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    exact ⟨ht0, fun v hv e => b hv htI e, b.mono (Icc_subset_Icc ht.1 le_rfl)⟩
  · have hq'' : 8 / 3 < q := not_le.1 hq'
    filter_upwards [h1 q w z hq hw hz, h3 q w z hq hq'' hw hz, h4 q w z hq hq'' hw hz] with h a c d s hs t ht he hoff hne hsub
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun e => a ⟨s, hs, by rw [he, ← e]⟩
    have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, ht.2⟩
    have ci := c t htI hsub
    refine ⟨ht0, fun v hv e => ?_, ci⟩
    rcases lt_or_ge v t with hvt | hvt
    · rcases hv.1.eq_or_lt with h0 | h0
      · exact absurd ⟨s, hs, by rw [he, ← e, ← h0]⟩ a
      · exact absurd e (d s hs t htI he hoff hne hsub v ⟨h0, hvt⟩)
    · exact ci ⟨hvt, hv.2⟩ ⟨le_rfl, ht.2.le⟩ e

end IGBlueprint.Lib.N78_Mvs
