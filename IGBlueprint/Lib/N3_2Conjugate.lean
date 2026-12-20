import IGBlueprint.Lib.N3_2Star

/-! Inversion conjugates the normalized incident chart on either shore.
The normalization is interior to the real base, even for a short component. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N3_2
open IGBlueprint

variable {c : Curve} {s : Side} {f : SphereMap}

theorem Fit.upper (h : Fit c s f) {z : ℂ} (hz : z ∈ H) :
    localCoord f z ∈ H ∧ f (pt z) = pt (localCoord f z) := by
  obtain ⟨u,hu,e⟩ := (h.inside (mem_image_of_mem f (N6_6.pt_mem_half hz))).1
  have hv : localCoord f z = u := by
    change value (f (pt z)) = _
    rw [← e];rfl
  rw [hv]
  exact ⟨hu,e.symm⟩

theorem Fit.inverted (h : Fit c s f) :
    Fit (starPath c) s (antiExchange ∘ f ∘ antiExchange) := by
  have hi : InjOn (antiExchange ∘ f ∘ antiExchange) (closure half) :=
    fun _ hx _ hy he => anti_invol.injective (h.inj (mapsTo_antiExchange hx)
      (mapsTo_antiExchange hy) (anti_invol.injective he))
  have h₀ : realPt 0 = pt 0 := by simp [realPt]
  refine ⟨?_,hi,?_,?_,?_,?_,?_,?_⟩
  · let u : ℂ → ℂ := fun z => (conj (localCoord f (conj (z⁻¹))))⁻¹
    have hd : DifferentiableOn ℂ u H := by
      intro z hz
      have hu := h.upper (anti_upper hz)
      have he := h.ext.1.2.2.2.2 _ (N6_6.pt_mem_half (anti_upper hz))
        (by rw [hu.2];exact OnePoint.coe_ne_infty _)
      have hv : DifferentiableAt ℂ (conj ∘ localCoord f ∘ conj) z⁻¹ :=
        differentiableAt_conj_conj_iff.2 he
      have ha := hv.comp z (differentiableAt_id.inv (upper_ne_zero hz))
      exact (ha.inv (by simpa using upper_ne_zero hu.1)).differentiableWithinAt
    refine ext_of_upper hd ?_ (continuous_antiExchange.comp_continuousOn
      (h.ext.2.comp continuous_antiExchange.continuousOn mapsTo_antiExchange)) hi
    intro z hz
    have hu := h.upper (anti_upper hz)
    rw [Function.comp_apply,Function.comp_apply,anti_pt (upper_ne_zero hz),hu.2,
      anti_pt (upper_ne_zero hu.1)]
    simp [u]
  · rintro _ ⟨w,hw,rfl⟩
    have a := h.inside (mem_image_of_mem _ (anti_half hw))
    exact ⟨anti_half a.1,fun hx => a.2 (star_trace_iff.mp hx)⟩
  · intro x hx
    rw [Function.comp_apply,Function.comp_apply,anti_real (anti_ray hx).1]
    have a := h.shore _ (anti_ray hx).2
    exact ⟨fun hz => a.1 (by simpa only [anti_invol _] using anti_half hz),
      fun hz => a.2 (star_trace_iff.mp hz)⟩
  · intro x hx
    rw [Function.comp_apply,Function.comp_apply,anti_real (anti_ray hx).1,star_trace_iff]
    exact h.opposite _ (anti_ray hx).2
  · rw [Function.comp_apply,Function.comp_apply,h₀,anti_zero,star_trace_iff]
    exact h.exit
  · rw [Function.comp_apply,Function.comp_apply,anti_pole,← h₀,star_trace_iff]
    exact h.entry
  · have e : antiExchange (realPt s.sign) = realPt s.sign := by
      rw [anti_real (N6_6Pocket.sign_ne_zero _)]
      cases s <;> norm_num [Side.sign]
    rw [Function.comp_apply,Function.comp_apply,e,h.mark,e]

theorem conjugate_chart {p q : Pocket} (hp : N9_8.ispec c s.sign p)
    (hq : N9_8.ispec (starPath c) s.sign q) :
    EqOn q.chart (antiExchange ∘ p.chart ∘ antiExchange) (closure half) :=
  (wallChart_and_fit hq).2.unique (wallChart_and_fit hp).2.inverted

end IGBlueprint.Lib.N3_2
