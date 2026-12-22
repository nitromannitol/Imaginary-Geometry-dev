import IGBlueprint.Lib.N27_4Secant
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.N29_1Secants

/-!
# Node 27.4: one root angle fixes the transported secant angles

Two lifted secant systems related by a chart and an increasing clock agree everywhere as soon as they
agree on one pair of times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)
open Sec2.Assembly Exist.Param12

theorem root_lift {K : Set ℂ} {F : ℂ → ℂ} {L : ℂ → ℂ → ℝ}
    {u v : ℝ → ℂ} {a b : ℝ → ℝ → ℝ}
    {τ : ℝ → ℝ} (hp : PairLift K F L)
    (hc : ContinuousOn u (Ico 0 1)) (hu : MapsTo u (Ico 0 1) K)
    (ha : liftedSecants (Ico 0 1) u a) (hb : liftedSecants (Ico 0 1) v b)
    (ht : ContinuousOn τ (Ico 0 1)) (hm : StrictMonoOn τ (Ico 0 1))
    (hi : MapsTo τ (Ico 0 1) (Ioo 0 1))
    (he : ∀ t ∈ Ico (0 : ℝ) 1, F (u t) = v (τ t))
    (h0 : a 0 (1/2) + L (u 0) (u (1/2)) = b (τ 0) (τ (1/2))) :
    ∀ p ∈ secantDomain (Ico (0 : ℝ) 1),
      a p.1 p.2 + L (u p.1) (u p.2) = b (τ p.1) (τ p.2) := by
  let D : Set (ℝ × ℝ) := secantDomain (Ico (0 : ℝ) 1)
  have m1 : MapsTo (Prod.fst : ℝ × ℝ → ℝ) D (Ico 0 1) := fun p hp => hp.1
  have m2 : MapsTo (Prod.snd : ℝ × ℝ → ℝ) D (Ico 0 1) := fun p hp => hp.2.1
  have hne : ∀ p ∈ D, u p.2 - u p.1 ≠ 0 := fun p hpD => (ha.2 p hpD).1
  have hne' : ∀ p ∈ D, u p.1 ≠ u p.2 := fun p hpD h => hne p hpD (sub_eq_zero.2 h.symm)
  have cB : ContinuousOn (fun p : ℝ × ℝ => (τ p.1, τ p.2)) D :=
    (ht.comp continuousOn_fst m1).prodMk (ht.comp continuousOn_snd m2)
  have mB : MapsTo (fun p : ℝ × ℝ => (τ p.1, τ p.2)) D D := fun p hpD =>
    ⟨⟨(hi hpD.1).1.le, (hi hpD.1).2⟩, ⟨(hi hpD.2.1).1.le, (hi hpD.2.1).2⟩,
      hm hpD.1 hpD.2.1 hpD.2.2⟩
  have cC : ContinuousOn (fun p : ℝ × ℝ => (u p.1, u p.2)) D :=
    (hc.comp continuousOn_fst m1).prodMk (hc.comp continuousOn_snd m2)
  have c1 : ContinuousOn (fun p : ℝ × ℝ => a p.1 p.2 + L (u p.1) (u p.2)) D :=
    ha.1.add (hp.1.comp cC fun p hpD => ⟨hu hpD.1, hu hpD.2.1, hne' p hpD⟩)
  have c2 : ContinuousOn (fun p : ℝ × ℝ => b (τ p.1) (τ p.2)) D := hb.1.comp cB mB
  have a1 : ∀ p ∈ D, ArgOf (a p.1 p.2 + L (u p.1) (u p.2)) (v (τ p.2) - v (τ p.1)) := fun p hpD => by
    have h := N29_1.argOf_product (ha.2 p hpD) (hp.2 _ (hu hpD.1) _ (hu hpD.2.1) (hne' p hpD)).1
    rw [mul_div_cancel₀ _ (hne p hpD), he _ hpD.1, he _ hpD.2.1] at h
    exact h
  have a2 : ∀ p ∈ D, ArgOf (b (τ p.1) (τ p.2)) (v (τ p.2) - v (τ p.1)) := fun p hpD =>
    hb.2 _ (mB hpD)
  have hz : ((0 : ℝ), (1/2 : ℝ)) ∈ D :=
    ⟨⟨le_rfl, zero_lt_one⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  exact fun p hpD =>
    N5_3LiftBase.arg_lifts_eqOn secantDomain_Ico_convex.isPreconnected c1 c2 a1 a2 hz h0 hpD

end IGBlueprint.Lib.N27_4
