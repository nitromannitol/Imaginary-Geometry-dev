import MoT.S09D2I
import MoT.AncBTest2
import MoT.S08GD

/-!
# Piece 9d2, part J: the ray seen in the scale `e^T`

The ray `a.viewedAt T` is `s ↦ e^{-T} a.η (s + T)`, so the slit plane of `a.viewedAt T` is `e^T` times that of `a`.

* `chart_view`: `e^T ψ` is a chart of the slit plane of `a.viewedAt T`; `chart_unique`: two charts differ by a horizontal translation.
* `read_view`: the slit plane of `a.viewedAt T` with the field `h - b` reads as that of `a` with the field `rescale γ e^T (-b) h`.
* `Thin`: the vertical sections of the slit plane are null; `thin_view`: the same for the other scale.
* `good_rescale`, `good_const`: the rescaled field is good for the area.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09D2

open Anc Anc6 Anc7 Anc8 Sk09 S08G

variable {γ : ℝ}

theorem ex_ne (T : ℝ) : ((Real.exp T : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos T).ne'

/-- The slit plane in the other scale. -/
theorem slit_view (a : PlaneRay) (T : ℝ) (z : ℂ) : ((Real.exp T : ℝ) : ℂ) * z ∈ slitPlane (a.viewedAt T) ↔ z ∈ slitPlane a := by
  have hT := ex_ne T
  have e : (((Real.exp T : ℝ) : ℂ) * z)⁻¹ ∈ range (a.viewedAt T).η ↔ z⁻¹ ∈ range a.η := by
    have h1 : ∀ s, (a.viewedAt T).η s = ((Real.exp T : ℝ) : ℂ)⁻¹ * a.η (s + T) := fun s => by
      show ((Real.exp (-T) : ℝ) : ℂ) * a.η (s + T) = _
      rw [Real.exp_neg, Complex.ofReal_inv]
    constructor
    · rintro ⟨s, hs⟩
      rw [h1, mul_inv] at hs
      exact ⟨s + T, mul_left_cancel₀ (inv_ne_zero hT) hs⟩
    · rintro ⟨s, hs⟩
      exact ⟨s - T, by rw [h1, sub_add_cancel, hs, mul_inv]⟩
  show (_ ≠ 0 ∧ _) ↔ (_ ≠ 0 ∧ _)
  rw [mul_ne_zero_iff, e]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hT, h.1⟩, h.2⟩⟩

theorem chart_view {a : PlaneRay} {ψ : ℂ → ℂ} (c : SlitChart a ψ) (T : ℝ) :
    SlitChart (a.viewedAt T) fun z => ((Real.exp T : ℝ) : ℂ) * ψ z := by
  have hT := ex_ne T
  refine ⟨c.diff.const_mul _, ⟨fun z hz => (slit_view a T _).2 (c.bij.mapsTo hz), fun z hz w hw h => c.bij.injOn hz hw (mul_left_cancel₀ hT h),
    fun z hz => ?_⟩, ?_, ?_⟩
  · have e : ((Real.exp T : ℝ) : ℂ) * (((Real.exp T : ℝ) : ℂ)⁻¹ * z) = z := mul_inv_cancel_left₀ hT z
    obtain ⟨u, hu, h⟩ := c.bij.surjOn ((slit_view a T _).1 (e.symm ▸ hz))
    exact ⟨u, hu, by show _ * ψ u = z; rw [h, e]⟩
  · simpa using c.neg.const_mul ((Real.exp T : ℝ) : ℂ)
  · exact (Homeomorph.mulLeft₀ _ hT).isClosedEmbedding.tendsto_cocompact.comp c.pos

/-- Two charts of one slit plane differ by a horizontal translation. -/
theorem chart_unique {a : PlaneRay} (h : Free a) {ψ ψ' : ℂ → ℂ} (c : SlitChart a ψ) (c' : SlitChart a ψ') :
    ∃ d : ℝ, ∀ z ∈ S, ψ' z = ψ (z + d) := by
  obtain ⟨ψ₀, g, x₁, x₂, b⟩ := h.exists_base
  obtain ⟨d, hd⟩ := translate_of_charts b.diff b.bij c.diff c.bij b.inv b.gneg b.gpos c.neg c.pos
  obtain ⟨d', hd'⟩ := translate_of_charts b.diff b.bij c'.diff c'.bij b.inv b.gneg b.gpos c'.neg c'.pos
  refine ⟨d' - d, fun z hz => ?_⟩
  have hz' : z + ((d' - d : ℝ) : ℂ) ∈ S := by
    have h1 := Sk08.mem_strip.1 hz
    refine Sk08.mem_strip.2 ?_
    rwa [Complex.add_im, Complex.ofReal_im, add_zero]
  rw [hd' z hz, hd _ hz']
  congr 1; push_cast; ring

/-! ## Constants and dilations of the plane field -/

theorem conf_dl_plane (T : ℝ) : Conf (mulChart ((Real.exp T : ℝ) : ℂ)) deletedPlane deletedPlane := by
  have h := conf_mul_plane (ex_ne T)
  exact ⟨h.diff.mono (subset_univ _), h.inj.mono (subset_univ _), fun z hz => mem_deleted.2 (mul_ne_zero (ex_ne T) (mem_deleted.1 hz))⟩

/-- The rescaled field in a chart. -/
theorem chg_rescale {V : Window} {ψ : ℂ → ℂ} (hψ : Conf ψ V ⊤) (T b : ℝ) (h : PlaneField) :
    chg γ V ψ (rescale γ (Real.exp T) (-b) h) = chg γ V (fun z => ((Real.exp T : ℝ) : ℂ) * ψ z) (shift h (-b)) := by
  have hC := conf_mul_plane (ex_ne T)
  unfold rescale
  rw [← Anc8.chg_shift hC, chg_comp γ hC hψ]
  rfl

theorem read_view {a : PlaneRay} {ψ : ℂ → ℂ} (c : SlitChart a ψ) (T b : ℝ) (h : PlaneField) :
    chg γ quantumStrip (fun z => ((Real.exp T : ℝ) : ℂ) * ψ z) (shift h (-b)) = chg γ quantumStrip ψ (rescale γ (Real.exp T) (-b) h) :=
  (chg_rescale ⟨c.diff, c.bij.injOn, fun _ _ => trivial⟩ T b h).symm

theorem rest_const (h : PlaneField) (t : ℝ) : restrictField deletedPlane (shift h t) = shift (restrictField deletedPlane h) t := by
  unfold shift
  rw [S03S2.rest_add le_top, S03S2.rest_reg le_top (S03S2.loc_cont continuousOn_const)]

/-- A constant keeps the field good and multiplies the area. -/
theorem good_const (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (H : Sk03.AreaGood γ (restrictField deletedPlane h)) (t : ℝ) :
    Sk03.AreaGood γ (restrictField deletedPlane (shift h t)) ∧
      ∀ B, planeArea γ (shift h t) B = ENNReal.ofReal (Real.exp (γ * t)) * planeArea γ h B := by
  obtain ⟨h1, h2⟩ := S03A2M.area_add hγ H (u := fun _ => t) continuousOn_const
  unfold planeArea
  rw [rest_const]
  refine ⟨h1, fun B => ?_⟩
  show qArea γ (restrictField deletedPlane h + regular deletedPlane fun _ => t) B = _
  rw [h2, withDensity_const]; rfl

theorem rest_rescale (T b : ℝ) (h : PlaneField) : restrictField deletedPlane (rescale γ (Real.exp T) (-b) h) =
    chg γ deletedPlane (mulChart ((Real.exp T : ℝ) : ℂ)) (restrictField deletedPlane (shift h (-b))) := by
  have hC := conf_mul_plane (ex_ne T)
  unfold rescale
  rw [S03S2.chg_rest γ (conf_dl_plane T) le_top, ← Anc8.chg_shift hC, S03S2.rest_chg γ hC le_top]

/-- The rescaled field is good, and its area is that of the dilated set up to a constant. -/
theorem good_rescale (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (H : Sk03.AreaGood γ (restrictField deletedPlane h)) (T b : ℝ) :
    Sk03.AreaGood γ (restrictField deletedPlane (rescale γ (Real.exp T) (-b) h)) ∧ ∀ B ⊆ points deletedPlane, MeasurableSet B →
      planeArea γ (rescale γ (Real.exp T) (-b) h) B =
        ENNReal.ofReal (Real.exp (γ * -b)) * planeArea γ h (mulChart ((Real.exp T : ℝ) : ℂ) '' B) := by
  obtain ⟨g1, g2⟩ := good_const hγ H (-b)
  obtain ⟨h1, h2⟩ := S03A4.area_chart hγ g1 (conf_dl_plane T)
  rw [← rest_rescale] at h1 h2
  exact ⟨h1, fun B hB hm => (h2 B hB hm).trans (g2 _)⟩

/-! ## Vertical sections -/

/-- In some chart of the slit plane all vertical sections have area zero. -/
def Thin (γ : ℝ) (h : PlaneField) (a : PlaneRay) : Prop :=
  ∃ ψ, SlitChart a ψ ∧ ∀ x : ℝ, planeArea γ h (ψ '' {z ∈ S | z.re = x}) = 0

/-- From the scale `e^T` back to the scale `1`, in every chart. -/
theorem thin_view (hγ : γ ∈ Ioo 0 2) {h : PlaneField} (H : Sk03.AreaGood γ (restrictField deletedPlane h)) {a : PlaneRay} {T : ℝ}
    (hf : Free (a.viewedAt T)) (ht : Thin γ h (a.viewedAt T)) {ψ : ℂ → ℂ} (c : SlitChart a ψ) (b x : ℝ) :
    planeArea γ (rescale γ (Real.exp T) (-b) h) (ψ '' {z ∈ S | z.re = x}) = 0 := by
  obtain ⟨ψ', c', h0⟩ := ht
  obtain ⟨d, hd⟩ := chart_unique hf c' (chart_view c T)
  have hm : MeasurableSet (ψ '' {z ∈ S | z.re = x}) :=
    (quantumStrip.isOpen.measurableSet.inter (Complex.measurable_re (measurableSet_singleton x))).image_of_continuousOn_injOn
      (c.diff.continuousOn.mono inter_subset_left) (c.bij.injOn.mono inter_subset_left)
  have hsub : ψ '' {z ∈ S | z.re = x} ⊆ points deletedPlane := by
    rintro _ ⟨z, hz, rfl⟩; exact (conf_slit c).maps hz.1
  rw [(good_rescale hγ H T b).2 _ hsub hm]
  refine mul_eq_zero.2 (Or.inr (measure_mono_null ?_ (h0 (x + d))))
  rintro _ ⟨_, ⟨z, ⟨h1, h2⟩, rfl⟩, rfl⟩
  refine ⟨z + d, ⟨?_, ?_⟩, (hd z h1).symm⟩
  · have h3 := Sk08.mem_strip.1 h1
    refine Sk08.mem_strip.2 ?_
    rwa [Complex.add_im, Complex.ofReal_im, add_zero]
  · rw [Complex.add_re, Complex.ofReal_re, h2]

end MoT.S09D2
