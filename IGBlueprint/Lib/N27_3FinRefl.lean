import IGBlueprint.Lib.N27_3FinRef
import InteractingSLE.Spec.Sec7.FlowReflectFlow

/-!
# Node 27.3: the reference rule for left arrivals

Reflection in the imaginary axis turns a left arrival into a right arrival.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint
open InteractingSLE
open InteractingSLE.LP (reflectC)

theorem reflectC_eq (z : ℂ) : reflectC z = -star z := rfl

theorem reflectC_inj {z w : ℂ} (h : reflectC z = reflectC w) : z = w := by
  rw [← LP.reflectC_reflectC z, h, LP.reflectC_reflectC]

/-- A straightening of the reflected picture, reflected back. -/
def reflH (F : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ := conjH ((Homeomorph.neg ℂ).trans F)

theorem reflH_apply (F : ℂ ≃ₜ ℂ) (z : ℂ) : reflH F z = star (F (reflectC z)) := rfl

theorem pairLift_reflH {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ} (h : PairLift univ F L) :
    ∃ L', PairLift univ (reflH F) L' := by
  have h1 : PairLift univ (F ∘ fun z => -z) fun z w => L (-z) (-w) + π := by
    refine ⟨((h.1.comp (f := fun p : ℂ × ℂ => (-p.1, -p.2)) (by fun_prop) ?_)).add continuousOn_const,
      fun z hz w hw hzw => ⟨?_, ?_⟩⟩
    · exact fun p hp => ⟨mem_univ _, mem_univ _, fun e => hp.2.2 (neg_injective e)⟩
    · have h2 := (h.2 (-z) (mem_univ _) (-w) (mem_univ _) fun e => hzw (neg_injective e)).1
      have h3 := argOf_neg h2
      have e : -((F (-w) - F (-z)) / (-w - -z)) =
          ((F ∘ fun z => -z) w - (F ∘ fun z => -z) z) / (w - z) := by
        rw [show -w - -z = -(w - z) by ring, div_neg, neg_neg]; rfl
      rwa [e] at h3
    · show L (-z) (-w) + π = L (-w) (-z) + π
      rw [(h.2 (-z) (mem_univ _) (-w) (mem_univ _) fun e => hzw (neg_injective e)).2]
  have h2 := pairLift_star h1
  have hu : star '' (univ : Set ℂ) = univ := image_univ_of_surjective star_involutive.surjective
  rw [hu] at h2
  exact ⟨_, h2⟩

/-- **The reference outcome of the reflected pair.** -/
theorem Ref.reflect {k : ℝ} {α β : ℝ → ℂ} {s s₁ t t₁ x : ℝ}
    (h : Ref k (reflectC ∘ α) (reflectC ∘ β) s s₁ t t₁ .right x) : Ref k α β s s₁ t t₁ .left x := by
  have hF : ∀ {p u q v : ℝ}, Follow α β p u q v → Follow (reflectC ∘ α) (reflectC ∘ β) p u q v :=
    fun ⟨σ, h1, h2, h3, h4, h5⟩ => ⟨σ, h1, h2, h3, h4, fun r hr => congrArg reflectC (h5 r hr)⟩
  have hF' : ∀ {p u q v : ℝ}, Follow (reflectC ∘ α) (reflectC ∘ β) p u q v → Follow α β p u q v :=
    fun ⟨σ, h1, h2, h3, h4, h5⟩ => ⟨σ, h1, h2, h3, h4, fun r hr => reflectC_inj (h5 r hr)⟩
  have hN : NoShare (reflectC ∘ α) (reflectC ∘ β) s t → NoShare α β s t :=
    fun ⟨ε, h1, h2⟩ => ⟨ε, h1, fun p hp q hq u hu v hv h3 => h2 p hp q hq u hu v hv (hF h3)⟩
  have hS : ∀ {F : ℂ ≃ₜ ℂ} {d : ℝ}, Straight F (reflectC ∘ α) s d → Straight (reflH F) α s d := by
    intro F d h1
    refine ⟨h1.pos, ?_, fun u hu v hv huv => ?_, fun u hu => ?_⟩
    · rw [reflH_apply]
      have := h1.zero
      simp only [Function.comp] at this
      rw [this, star_zero]
    · have h2 : (F (reflectC (α u))).re < (F (reflectC (α v))).re := h1.mono hu hv huv
      simpa only [reflH_apply, Complex.star_def, Complex.conj_re] using h2
    · rw [reflH_apply, Complex.star_def, Complex.conj_im, neg_eq_zero]
      exact h1.real u hu
  have him : ∀ (F : ℂ ≃ₜ ℂ) (z : ℂ), Side.left.sign * (reflH F z).im =
      Side.right.sign * (F (reflectC z)).im := fun F z => by
    rw [reflH_apply, Complex.star_def, Complex.conj_im, show Side.left.sign = -1 from rfl,
      show Side.right.sign = 1 from rfl]
    ring
  refine ⟨h.low, h.high, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · obtain ⟨h2, F, h3, ⟨d, h4⟩, h5⟩ := h.neg h1
    obtain ⟨L', hL⟩ := pairLift_reflH h3
    exact ⟨hN h2, ⟨reflH F.F, L'⟩, hL, ⟨d, hS h4⟩, h5.mono fun v hv => by
      show 0 < Side.left.sign * (reflH F.F (β v)).im
      rw [him]; exact hv⟩
  · obtain ⟨u, hu, v, hv, h2⟩ := h.zero h1
    exact ⟨u, hu, v, hv, hF' h2⟩
  · obtain ⟨h2, F, h3, ⟨d, h4⟩, h5⟩ := h.pos h1
    obtain ⟨L', hL⟩ := pairLift_reflH h3
    refine ⟨hN h2, ⟨reflH F.F, L'⟩, hL, ⟨d, hS h4⟩, h5.mono fun v hv => ?_⟩
    have h6 := him F.F (β v)
    simp only [neg_mul, Function.comp] at hv ⊢
    show 0 ≤ -(Side.left.sign * (reflH F.F (β v)).im)
    rw [h6]; exact hv

/-- **The reference rule for left arrivals.** The incoming line is the first one. -/
theorem ae_ref_left {k : ℝ} (hk : flowing k) {b : ℝ → ℝ} {J : Finset ℝ}
    (hb : IsPiecewiseConstantBoundaryData b J) {x₁ x₂ θ₁ θ₂ : ℝ} (hx : x₁ < x₂) (hθ : θ₂ < θ₁ + π)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens} (hh : IsGFFWithBoundaryData P h b J)
    {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞}
    (hη₁ : IsFlowLine k b J x₁ θ₁ P h η₁ ζ₁) (hη₂ : IsFlowLine k b J x₂ θ₂ P h η₂ ζ₂) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, IsInteriorAvailableContact (η₁ ω) (ζ₁ ω) (η₂ ω) (ζ₂ ω) s t →
      (∀ s' < s, ∀ t' ≤ t, η₁ ω s' ≠ η₂ ω t') → ∀ t₁ > (t : ℝ), ∀ s₁ > (s : ℝ),
        Ref k (realTime (η₂ ω)) (realTime (η₁ ω)) t t₁ s s₁ .left ((θ₁ - θ₂) * chi k) := by
  have key := ae_ref_right hk (Sec7.FlowReflect.isPiecewiseConstantBoundaryData_reflData hb)
    (x₁ := -x₁) (x₂ := -x₂) (θ₁ := -θ₁) (θ₂ := -θ₂) (by linarith) (by linarith)
    (Sec7.FlowReflect.IsGFFWithBoundaryData.reflect hh) (Sec7.FlowReflect.IsFlowLine.reflect hb hη₁)
    (Sec7.FlowReflect.IsFlowLine.reflect hb hη₂)
  filter_upwards [key] with ω hω s t hc hm t₁ ht₁ s₁ hs₁
  have h1 := hω s t ⟨hc.1, hc.2.1, congrArg reflectC hc.2.2.1, LP.reflectC_mem_H_iff.2 hc.2.2.2⟩
    (fun s' hs' t' ht' he => hm s' hs' t' ht' (reflectC_inj he)) t₁ ht₁ s₁ hs₁
  have e : (-θ₂ - -θ₁) * chi k = (θ₁ - θ₂) * chi k := by ring
  rw [e] at h1
  exact Ref.reflect h1

end IGBlueprint.Lib.N27_3Fin
