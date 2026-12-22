import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1_InverseLimit
import IGBlueprint.Lib.N9_8D
import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.Lib.N27_1_KeepFoot

/-! Node 27.1, card 238: preimages of the future of the ray tend to the origin of the chart. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.SphereRiemann (HoloAt shiftH shiftH_pt)
open IGBlueprint.Lib.HydroBdry (mulH mulH_pt extended_comp isRegion_half' toPole_pt)
open IGBlueprint.Lib.SphereTopology (toPole)
open TipCut

theorem FuturePreimage {K : Set ℂ} {q : ℂ} {d : ℝ} {U : Set Sph} {F : SphereMap}
    (hu : IsComp (half \ pt '' cutSet K q d) U) (hf : Extended F half U)
    {a : PlaneRay} {s T : ℝ} (hst : s < T) (hc : Continuous a.η)
    (hs : F (realPt 0) = pt (above a s)) (hn : soleFiber F half (pt (above a s)))
    (ht : ∀ t ∈ Ioc s T, pt (above a t) ∈ U) :
    ∃ w : ℝ → ℂ, Tendsto w (𝓝[>] s) (𝓝[IGBlueprint.H] (0 : ℂ)) ∧
      ∀ᶠ t in 𝓝[>] s, localCoord F (w t) - Complex.I = a.η t := by
  have hca : Continuous (above a) := hc.add continuous_const
  set v : ℝ → Sph := fun t => pt (above a t) with hvdef
  have hv : Tendsto v (𝓝[>] s) (𝓝 (F (realPt 0))) := by
    rw [hs]
    exact ((OnePoint.continuous_coe.comp hca).tendsto s).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] s, v t ∈ U := by
    filter_upwards [Ioc_mem_nhdsGT hst] with t htm
    exact ht t htm
  have hlim := InverseLimit hf (x := realPt 0) (N9_8.realPt_mem_closure_half 0)
    (by rw [hs]; exact hn) hv hev
  have hinv : ∀ᶠ t in 𝓝[>] s, Function.invFunOn F half (v t) ∈ half ∧
      F (Function.invFunOn F half (v t)) = v t := by
    filter_upwards [hev] with t htm
    have h : ∃ x ∈ half, F x = v t := hf.1.2.2.1.surjOn htm
    exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  set w : ℝ → ℂ := fun t => value (Function.invFunOn F half (v t)) with hwdef
  have hw : ∀ᶠ t in 𝓝[>] s, w t ∈ IGBlueprint.H ∧ pt (w t) = Function.invFunOn F half (v t) := by
    filter_upwards [hinv] with t htm
    obtain ⟨⟨z, hz, e⟩, _⟩ := htm
    have e' : w t = z := by simp only [hwdef, ← e]; rfl
    exact ⟨e' ▸ hz, by rw [e', e]⟩
  refine ⟨w, tendsto_nhdsWithin_iff.2 ⟨?_, hw.mono fun t h => h.1⟩, ?_⟩
  · have h0 : ContinuousAt value (realPt 0) := SphereRiemann.continuousAt_value _
    have h := h0.tendsto.comp (hlim.mono_right nhdsWithin_le_nhds)
    exact h
  · filter_upwards [hw, hinv] with t h1 h2
    have e : localCoord F (w t) = above a t := by
      show value (F (pt (w t))) = above a t
      rw [h1.2, h2.2]
      rfl
    rw [e, above, add_sub_cancel_right]

end IGBlueprint.Lib.N27_1
