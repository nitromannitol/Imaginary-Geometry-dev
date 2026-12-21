import IGBlueprint.Lib.N62_4ExteriorGerm
import IGBlueprint.Lib.N4_6PositiveReal

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped ComplexOrder
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H)

/-- A real point lies in the exterior exactly when its absolute value
exceeds the reciprocal exterior radius. -/
theorem exterior_real_iff {δ : ℝ} (hδ : 0<δ) {x : ℝ} :
    (x:ℂ)∈exterior δ ↔ δ⁻¹ < |x| := by
  constructor
  · intro hx
    have hx0 : x≠0 := fun he=>hx.1 (by simp [he])
    have h := mem_ball_zero_iff.mp hx.2
    rw [←ofReal_inv,←ofReal_neg,norm_real,Real.norm_eq_abs,abs_neg,abs_inv] at h
    exact (inv_lt_comm₀ (abs_pos.mpr hx0) hδ).mp h
  · intro hx
    have hx0 : x≠0 := abs_pos.mp ((inv_pos.mpr hδ).trans hx)
    refine ⟨by exact_mod_cast hx0,?_⟩
    rw [mem_ball_zero_iff,←ofReal_inv,←ofReal_neg,norm_real,Real.norm_eq_abs,abs_neg,abs_inv]
    exact (inv_lt_comm₀ (abs_pos.mpr hx0) hδ).mpr hx

/-- Positive exterior derivative gives strict real order separately
on each of the two exterior rays. -/
theorem exterior_real_mono {δ : ℝ} (hδ : 0<δ) {P : ℂ→ℂ}
    (hPd : DifferentiableOn ℂ P (exterior δ))
    (hpos : ∀ z∈exterior δ,0<(deriv P z).re) :
    StrictMonoOn (fun x : ℝ=>(P x).re) (Iio (-δ⁻¹)) ∧
      StrictMonoOn (fun x : ℝ=>(P x).re) (Ioi δ⁻¹) := by
  have hder (x : ℝ) (hx : (x:ℂ)∈exterior δ) :
      HasDerivAt (fun x : ℝ=>(P x).re) (deriv P x).re x :=
    (hPd.differentiableAt ((exterior_open δ).mem_nhds hx)).hasDerivAt.real_of_complex
  have hL : MapsTo (ofReal : ℝ→ℂ) (Iio (-δ⁻¹)) (exterior δ) := by
    intro x hx
    apply (exterior_real_iff hδ).2
    rw [abs_of_neg (hx.trans (neg_neg_of_pos (inv_pos.mpr hδ)))]
    linarith [show x< -δ⁻¹ from hx]
  have hR : MapsTo (ofReal : ℝ→ℂ) (Ioi δ⁻¹) (exterior δ) := by
    intro x hx
    apply (exterior_real_iff hδ).2
    rw [abs_of_pos ((inv_pos.mpr hδ).trans hx)]
    exact hx
  refine ⟨strictMonoOn_of_deriv_pos (convex_Iio _) (fun x hx=>(hder x (hL hx)).continuousAt.continuousWithinAt) ?_,
    strictMonoOn_of_deriv_pos (convex_Ioi _) (fun x hx=>(hder x (hR hx)).continuousAt.continuousWithinAt) ?_⟩
  · intro x hx
    have hm := hL (interior_subset hx)
    rw [(hder x hm).deriv]
    exact hpos _ hm
  · intro x hx
    have hm := hR (interior_subset hx)
    rw [(hder x hm).deriv]
    exact hpos _ hm

/-- At sufficiently late real points, exchange of a normalized germ
preserves physical sign. -/
theorem exterior_preserves_real_sign {T : ℂ→ℂ} {δ : ℝ} (hδ : 0<δ)
    (hTd : DifferentiableOn ℂ T (ball 0 δ))
    (hTi : InjOn T (ball 0 δ)) (hT0 : T 0=0)
    (hTR : ∀ z∈ball (0:ℂ) δ,z.im=0 → (T z).im=0)
    (hTH : MapsTo T (ball 0 δ∩H) H) :
    ∃ ε>0,ε<δ ∧ ∀ x : ℝ,(x:ℂ)∈exterior ε → ∀ s : Side,
      x∈s.ray → (-(T (-(x:ℂ)⁻¹))⁻¹).re∈s.ray := by
  obtain ⟨ε,hε,hεδ,hm⟩ := N4_6PositiveReal.reflected_real_mono_near
    hδ hTd hTR hTH (hTi.mono inter_subset_left)
  refine ⟨ε,hε,hεδ,?_⟩
  intro x hx s hxs
  let q : ℝ := -x⁻¹
  have hq : q∈Icc (-ε) ε := by
    have h := mem_ball_zero_iff.mp hx.2
    rw [←ofReal_inv,←ofReal_neg,norm_real,Real.norm_eq_abs] at h
    exact abs_le.mp h.le
  have hqB : (q:ℂ)∈ball (0:ℂ) δ := by
    rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs]
    exact (abs_le.mpr hq).trans_lt hεδ
  have h00 : (0:ℝ)∈Icc (-ε) ε := ⟨by linarith,hε.le⟩
  have hreal : T q=((T q).re:ℂ) := Complex.ext rfl (by simp [hTR _ hqB (ofReal_im q)])
  have he : (-(T (-(x:ℂ)⁻¹))⁻¹).re = -((T q).re)⁻¹ := by
    rw [←ofReal_inv,←ofReal_neg,show -x⁻¹=q from rfl,hreal,←ofReal_inv,←ofReal_neg,ofReal_re]
    simp
  rw [he]
  cases s
  · have hx' : x<0 := by simpa [Side.ray,Side.sign] using hxs
    have hq' : 0<q := neg_pos.mpr (inv_lt_zero.mpr hx')
    have ht := hm h00 hq hq'
    change (T (0:ℂ)).re < (T q).re at ht
    rw [hT0,zero_re] at ht
    simpa [Side.ray,Side.sign] using inv_pos.mpr ht
  · have hx' : 0<x := by simpa [Side.ray,Side.sign] using hxs
    have hq' : q<0 := neg_neg_of_pos (inv_pos.mpr hx')
    have ht := hm hq h00 hq'
    change (T q).re < (T (0:ℂ)).re at ht
    rw [hT0,zero_re] at ht
    simpa [Side.ray,Side.sign] using neg_pos.mpr (inv_lt_zero.mpr ht)

/-- A physical exterior chart preserving the two real rays preserves
centered real order across the entire exterior. -/
theorem exterior_centered_order {δ : ℝ} (hδ : 0<δ) {P : ℂ→ℂ}
    (hL : StrictMonoOn (fun x : ℝ=>(P x).re) (Iio (-δ⁻¹)))
    (hR : StrictMonoOn (fun x : ℝ=>(P x).re) (Ioi δ⁻¹))
    (hSign : ∀ x : ℝ,(x:ℂ)∈exterior δ → ∀ s : Side,x∈s.ray → (P x).re∈s.ray) :
    StrictMonoOn (fun x : ℝ=>(P x).re) (ofReal ⁻¹' exterior δ) := by
  intro x hx y hy hxy
  have hx' := (exterior_real_iff hδ).mp hx
  have hy' := (exterior_real_iff hδ).mp hy
  have hsplit (v : ℝ) (hv : δ⁻¹ < |v|) : v< -δ⁻¹ ∨ δ⁻¹<v := by
    rcases le_or_gt 0 v with h|h
    · right
      simpa [abs_of_nonneg h] using hv
    · left
      rw [abs_of_neg h] at hv
      linarith
  rcases hsplit x hx' with hxL|hxR <;> rcases hsplit y hy' with hyL|hyR
  · exact hL hxL hyL hxy
  · have hxneg : x<0 := hxL.trans (neg_neg_of_pos (inv_pos.mpr hδ))
    have hypos : 0<y := (inv_pos.mpr hδ).trans hyR
    have h₁ := hSign x hx .left (by simpa [Side.ray,Side.sign] using hxneg)
    have h₂ := hSign y hy .right (by simpa [Side.ray,Side.sign] using hypos)
    exact (show (P x).re<0 by simpa [Side.ray,Side.sign] using h₁).trans
      (show 0<(P y).re by simpa [Side.ray,Side.sign] using h₂)
  · linarith [inv_pos.mpr hδ]
  · exact hR hxR hyR hxy

end IGBlueprint.Lib.N62_4
