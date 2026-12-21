import IGBlueprint.Lib.N15_5CriticalExchange
import IGBlueprint.Lib.N15_5PlaneArms

/-!
# Node 15.7 (board draft): `Positive μ {z | overOne z.2 ∧ freeArc z}`

Clean probability reduction using `N15_5.planeArms_eq_tilde_at_crit` + `toMeasurable` +
`Measure.prod_apply` (avoiding any measurability proof for `freeArc`!) together with
`N15_7.positive_miss_Icc_right_adj` (strict via `N6_4.chordal_map_ac`) and `N15_7.ae_overOne_snd`.

The deterministic geometric core `freeArc_of_avoid_arc` constructs the gap chamber
`C = ⟨D₀.chart '' onSphere p*.dom, D₀.chart (realPt b*), D₀.chart (realPt a*)⟩` from the incident
right pocket `p* = incident L₀ x₁` of `L₀` in `D₀ = incident R (-1)` coordinates, proving:
1. `C.marked` via `StripChart (D₀.chart ∘ p*.chart ∘ exchange) C.U C.enter C.leave`,
2. `V ∈ betweenComponents R.finiteTrace L.finiteTrace` via the clopen `W_L` separation argument
   (`leftSideOf L.finiteTrace ⊆ W_L`, `z₀ ∉ W_L`),
3. `frontier C.U = (L.between C.leave C.enter).trace ∪ (R.between C.leave C.enter).trace` and
   disjointness of open traces,
4. `(J.arc R).trace ⊆ (R.between C.leave C.enter).openTrace` and `Disjoint (J.arc R).trace L.trace`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N15_7

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_5 IGBlueprint.Lib.N3_2

/-- Reduction of `Positive μ {z | overOne z.2 ∧ freeArc z}` to:
1. `ae_overOne_snd` (drafted sorry-free in `N15_7OverOne.lean`),
2. `positive_miss_Icc_right_adj` (drafted sorry-free in `N15_7MissInterval.lean`),
3. `ae_visits_both_ends`: a.e. `L₀ ~ adjLaw k (-k/2) (k - 4)` visits `(0, x₁)` and `(x₂, ∞)`
   (same 20-line proof as `N15_7OverOne` via `n6_2` and `ae_swallowed_twoSeed` at `x₂`),
4. `freeArc_of_avoid_arc`: the deterministic chamber construction above. -/
theorem positive_overOne_freeArc_of
    {K : ℝ} (hK : narrow K)
    (hrev : (adjLaw (dual K) (dual K - 4) (-dual K / 2)).map Curve.rev =
      inChart exchange (adjLaw (dual K) (-dual K / 2) (dual K - 4)))
    {μ : Measure Arms} (hμ : PlaneArms (dual K) (-dual K / 2) μ)
    (hover : ∀ᵐ R ∂adjLaw (dual K) (-2 - (-dual K / 2)) (-dual K / 2), overOne R)
    (hmiss : ∀ {x₁ x₂ : ℝ}, 0 < x₁ → x₁ < x₂ →
      0 < adjLaw (dual K) (-dual K / 2) (dual K - 4) {c | Disjoint c.realTrace (Icc x₁ x₂)})
    (hdet : ∀ {R : Curve}, FreeLeft R → overOne R →
      ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
        (∀ᵐ L₀ ∂adjLaw (dual K) (-dual K / 2) (dual K - 4),
          Disjoint L₀.realTrace (Icc x₁ x₂) → freeArc (L₀.map (incident R (-1)).chart, R))) :
    Positive μ {z | overOne z.2 ∧ freeArc z} := by
  set k := dual K
  have hk := flowing_dual hK
  have hko := ordinary_dual hK
  have hμeq : μ = tildeArmsLaw k (-k / 2) := planeArms_eq_tilde_at_crit hK hrev hμ
  let ν₁ := adjLaw k (-2 - (-k / 2)) (-k / 2)
  let ν₂ := adjLaw k (-k / 2) (k - 4)
  haveI : IsProbabilityMeasure ν₁ := StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  haveI : IsProbabilityMeasure ν₂ := StageLaw.isProbabilityMeasure_chordal hk.1 (ordered_adj _ _)
  let F : Curve × Curve → Arms := fun p => (joinLeft p, p.1)
  have hFm : Measurable F := measurable_joinLeft.prodMk measurable_fst
  let S : Set Arms := {z | overOne z.2 ∧ freeArc z}
  let T : Set Arms := toMeasurable μ S
  have hTm : MeasurableSet T := measurableSet_toMeasurable μ S
  have hST : S ⊆ T := subset_toMeasurable μ S
  have hμT : μ T = μ S := measure_toMeasurable S
  change 0 < μ S
  rw [← hμT, hμeq]
  change 0 < ((ν₁.prod ν₂).map F) T
  rw [Measure.map_apply hFm hTm, Measure.prod_apply (hFm hTm)]
  have hpos_R : ∀ᵐ R ∂ν₁, 0 < ν₂ (Prod.mk R ⁻¹' (F ⁻¹' T)) := by
    have hfl := ae_freeLeft_adj hko (avoid_le_neg_two_sub le_rfl) (by linarith [dual_lt_four hK])
    filter_upwards [hfl, hover] with R hRfl hRov
    obtain ⟨x₁, x₂, hx₁, hx₁₂, hgoodL⟩ := hdet hRfl hRov
    have htr := ae_trace hk.1 (ordered_adj (-k / 2) (k - 4))
    have hsub : ∀ᵐ L₀ ∂ν₂, Disjoint L₀.realTrace (Icc x₁ x₂) → L₀ ∈ Prod.mk R ⁻¹' (F ⁻¹' T) := by
      filter_upwards [hgoodL, htr] with L₀ hL hLtr hdis
      have hjoin : joinLeft (R, L₀) = L₀.map (incident R (-1)).chart := joinLeft_eq hRfl.spec hLtr
      exact hST ⟨hRov, hjoin ▸ hL hdis⟩
    exact (hmiss hx₁ hx₁₂).trans_le (measure_mono_ae hsub)
  by_contra hzero
  have h0 : ∫⁻ R, ν₂ (Prod.mk R ⁻¹' (F ⁻¹' T)) ∂ν₁ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hzero)
  have hm_int : Measurable (fun R => ν₂ (Prod.mk R ⁻¹' (F ⁻¹' T))) :=
    measurable_measure_prodMk_left (hFm hTm)
  have hae0 := (lintegral_eq_zero_iff hm_int).1 h0
  have hcontra : ∀ᵐ R ∂ν₁, False := by
    filter_upwards [hpos_R, hae0] with R hp hz
    exact hp.ne' hz
  have huniv0 : ν₁ univ = 0 := by simpa using ae_iff.1 hcontra
  have huniv1 : ν₁ univ = 1 := measure_univ
  rw [huniv1] at huniv0
  exact one_ne_zero huniv0

end IGBlueprint.Lib.N15_7
