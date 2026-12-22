import IGBlueprint.Lib.N4_1Cut
import IGBlueprint.Lib.N4_1PartsDefs

/-! # Node 11.1: paths cut at a level -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_1FinCur

open IGBlueprint IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.N4_1Cut
open IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric

open scoped Classical in
/-- The path cut at the level `S`, which may be infinite. -/
def cutE (a : Stage) (S : ℝ≥0∞) : Curve := if S = ⊤ then a.path else (cutSt a S.toNNReal).path

theorem cutE_coe (a : Stage) (S : ℝ≥0) : cutE a S = (cutSt a S).path := by
  rw [cutE, ite_eq_right ENNReal.coe_ne_top, ENNReal.toNNReal_coe]

theorem cutE_life {a : Stage} (ha : a.generated) : cutE a a.life = a.path := by
  unfold cutE
  split_ifs with h
  · rfl
  · exact path_stopSt_life ha h

theorem cut_top {a : Stage} (ha : a.generated) (hl : a.life = ⊤) {σ : ℕ → ℝ≥0}
    (hσ : Tendsto σ atTop atTop) :
    Tendsto (fun n => (cutSt a (σ n)).path) atTop (𝓝 a.path) := by
  have hf : Continuous a.η := N4_3Start.eta_continuous ha
  have hg : a ∈ good := good_of_generated ha
  have hp : ∀ n, (cutSt a (σ n)).path = Curve.ofRaw (raw (cutSt a (σ n))) := fun n =>
    path_stopSt hf (σ n)
  simp only [hp, path_eq_raw hg]
  refine continuous_ofRaw.continuousAt.tendsto.comp ?_
  refine (ContinuousMap.tendsto_iff_tendstoUniformly (α := unitInterval) (β := Sph)).2 ?_
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h1 := ha.2.2.2 hl
  obtain ⟨T, hT⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h1 (ε / 2) (half_pos hε))
  filter_upwards [hσ.eventually_ge_atTop T] with n hn
  have key : ∀ x : ℝ≥0, dist (pt (a.η x)) (pt (a.η (min (σ n) x))) < ε := by
    intro x
    rcases le_total x (σ n) with hx | hx
    · rw [min_eq_right hx, dist_self]
      exact hε
    · rw [min_eq_left hx]
      have h2 := hT x (hn.trans hx)
      have h3 := hT (σ n) hn
      have h4 := dist_triangle_right (pt (a.η x)) (pt (a.η (σ n))) pole
      simp only [Function.comp_apply] at h2 h3
      linarith
  intro u
  show dist (raw a u) (raw (stopSt (stopF a.η (σ n)) (σ n)) u) < ε
  rw [raw_apply, raw_apply, ite_eq_left hg, ite_eq_left (good_stopSt hf (σ n)), fromTime_stopSt]
  unfold Stage.fromTime
  split_ifs with hu
  · exact key _
  · have h3 := hT (σ n) hn
    rw [Stage.endPoint, ite_eq_left hl, dist_comm]
    simp only [Function.comp_apply] at h3
    linarith

theorem tendsto_cutE {a : Stage} (ha : a.generated) {S : ℝ≥0∞} (hS : S ≤ a.life) :
    Tendsto (fun n : ℕ => (cutSt a (min S (n : ℝ≥0∞)).toNNReal).path) atTop (𝓝 (cutE a S)) := by
  by_cases h : S = ⊤
  · subst h
    rw [cutE, ite_eq_left rfl]
    refine cut_top ha (top_le_iff.1 hS) ?_
    have e : (fun n : ℕ => (min (⊤ : ℝ≥0∞) (n : ℝ≥0∞)).toNNReal) = fun n : ℕ => (n : ℝ≥0) := by
      funext n
      rw [min_eq_right le_top, ENNReal.toNNReal_natCast]
    rw [e]
    exact tendsto_natCast_atTop_atTop
  · rw [cutE, ite_eq_right h]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨n, hn⟩ := exists_nat_ge S.toNNReal
    filter_upwards [eventually_ge_atTop n] with m hm
    have : S ≤ (m : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal h, ← ENNReal.coe_natCast, ENNReal.coe_le_coe]
      exact hn.trans (by exact_mod_cast hm)
    rw [min_eq_left this]

theorem measurable_limU : Measurable fun x : ℕ → Curve => limUnder atTop x :=
  (StronglyMeasurable.limUnder fun n => (measurable_pi_apply n).stronglyMeasurable).measurable

end IGBlueprint.Lib.N11_1FinCur
