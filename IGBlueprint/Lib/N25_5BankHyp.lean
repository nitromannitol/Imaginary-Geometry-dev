import IGBlueprint.S24WindowData
import IGBlueprint.Gauges

/-! The two bank predicates are written out as scoped notation for use by
upstream lemmas. Their actual frozen definitions remain in S25Bank; this
notation introduces no duplicate constants. -/

open Set Filter Topology
open IGBlueprint

set_option quotPrecheck false in
scoped[N25Bank] notation "BankChartHyp[" A ", " r ", " f "]" =>
  (0 < r ∧ DifferentiableOn ℂ f (halfDisk r) ∧
    InjOn f (halfDisk r) ∧ MapsTo f (halfDisk r) A ∧
    ∀ x ∈ Ioo (-r) r, ∀ L ⊆ A, IsCompact L →
      ∀ᶠ w in 𝓝[halfDisk r] (x : ℂ), f w ∉ L)

set_option quotPrecheck false in
scoped[N25Bank] notation "OddAcrossHyp[" r ", " g "]" =>
  (∃ u, Harmonic (Metric.ball (0 : ℂ) r) u ∧ EqOn u g (halfDisk r) ∧
    ∀ w ∈ Metric.ball (0 : ℂ) r, u (star w) = -u w)
