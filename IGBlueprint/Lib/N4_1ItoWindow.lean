import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! Integrals on a live interval, followed by a frozen path. The
integrand only needs to be in L¹ up to the endpoint. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem integrable_live {r : ℝ≥0} {b : ℝ → ℝ}
    (hb : IntervalIntegrable b volume 0 r) :
    Integrable ((Ioc (0 : ℝ) r).indicator b) := by
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le r.2).mp hb

theorem integral_live (r t : ℝ≥0) (b : ℝ → ℝ) :
    (∫ u in (0 : ℝ)..t, (Ioc (0 : ℝ) r).indicator b u) =
    ∫ u in (0 : ℝ)..↑(min t r), b u := by
  rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ t from t.2),
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ ↑(min t r) from (min t r).2), setIntegral_indicator measurableSet_Ioc,
    Ioc_inter_Ioc, max_self, NNReal.coe_min]

theorem frozen_increments {r : ℝ≥0} {b : ℝ → ℝ} {X : ℝ≥0 → ℝ}
    (hb : IntervalIntegrable b volume 0 r)
    (hx : ∀ t, X (min t r) = X t)
    (he : ∀ t ≤ r, X t - X 0 = ∫ u in (0 : ℝ)..t, b u) (s t : ℝ≥0) :
    X t - X s = ∫ u in (s : ℝ)..t, (Ioc (0 : ℝ) r).indicator b u := by
  have h : ∀ v : ℝ≥0, X v - X 0 = ∫ u in (0 : ℝ)..v, (Ioc (0 : ℝ) r).indicator b u := by
    intro v
    rw [integral_live, ← he _ (min_le_right v r), hx]
  have hi := integrable_live hb
  rw [← intervalIntegral.integral_interval_sub_left (hi.intervalIntegrable (a := 0))
    (hi.intervalIntegrable (a := 0)), ← h t, ← h s]
  ring

theorem frozen_variation {r : ℝ≥0} {b : ℝ → ℝ} {K : ℝ}
    (hb : IntervalIntegrable b volume 0 r) (hk : (∫ u in (0 : ℝ)..r, 2 + |b u|) ≤ K)
    (s t : ℝ≥0) (hst : s ≤ t) :
    (∫ u in (s : ℝ)..t, (Ioc (0 : ℝ) r).indicator (fun u => 2 + |b u|) u) ≤ K := by
  let g := (Ioc (0 : ℝ) r).indicator (fun u => 2 + |b u|)
  have hi : Integrable g := integrable_live (intervalIntegrable_const.add hb.abs)
  have hp : 0 ≤ g := fun u => by
    unfold g
    unfold Set.indicator
    split <;> positivity
  have h : (∫ u in (s : ℝ)..t, g u) ≤ ∫ u, g u := by
    rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]
    exact setIntegral_le_integral hi (.of_forall hp)
  refine h.trans ?_
  unfold g
  rw [integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ r from r.2)]
  exact hk

theorem uniform_of_frozen {f : ℝ≥0 → ℝ} {r : ℝ≥0} (hc : Continuous f)
    (hf : ∀ t, f (min t r) = f t) : UniformContinuous f := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (0 : ℝ≥0) r) hc.continuousOn
  refine Metric.uniformContinuous_iff.2 fun ε hε => ?_
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨δ,hδ,fun x y hxy => ?_⟩
  rw [← hf x, ← hf y]
  apply h _ ⟨bot_le,min_le_right _ _⟩ _ ⟨bot_le,min_le_right _ _⟩
  simp only [NNReal.dist_eq, NNReal.coe_min] at *
  exact (abs_min_sub_min_le_max _ _ _ _).trans_lt (max_lt hxy (by simpa using hδ))

theorem uniform_of_frozen_pair {R : ℝ≥0 × ℝ≥0 → ℝ} {r : ℝ≥0} (hc : Continuous R)
    (hf : ∀ t v, R (min t r,min v r) = R (t,v)) : UniformContinuous R := by
  have hu := ((isCompact_Icc (a := (0 : ℝ≥0)) (b := r)).prod
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := r))).uniformContinuousOn_of_continuous hc.continuousOn
  have hmin (x y : ℝ≥0) : dist (min x r) (min y r) ≤ dist x y := by
    simp only [NNReal.dist_eq,NNReal.coe_min]
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl (by simp))
  let F (p : ℝ≥0 × ℝ≥0) := (min p.1 r,min p.2 r)
  have hm (p) : F p ∈ Icc (0 : ℝ≥0) r ×ˢ Icc 0 r :=
    ⟨⟨bot_le,min_le_right _ _⟩,⟨bot_le,min_le_right _ _⟩⟩
  have he (p) : R (F p) = R p := hf p.1 p.2
  refine Metric.uniformContinuous_iff.2 fun ε hε => ?_
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨δ,hδ,fun x y hxy => ?_⟩
  rw [← he x, ← he y]
  apply h _ (hm x) _ (hm y)
  refine lt_of_le_of_lt ?_ hxy
  rw [Prod.dist_eq, Prod.dist_eq]
  exact max_le_max (hmin _ _) (hmin _ _)

end IGBlueprint.Lib.N4_1
