import IGBlueprint.Lib.N5_4InverseChart
import IGBlueprint.Lib.N4_6PositiveReal
import IGBlueprint.S04Path

/-! The inverse corridor chart has the exact upper collars needed for
the two-endpoint derivative-lift comparison. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Filter
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N5_4

/-- The finite inverse collar has continuous and injective planar
coordinates on the entire closed upper half-plane. -/
theorem coord_on_closed_half {U : Set ℂ} {F : SphereMap}
    (hFc : ContinuousOn F (closure half)) (hFi : InjOn F (closure half))
    (hFim : F '' closure half = pt '' closure U) :
    (∀ z ∈ QuantumZipper.Hbar, F (pt z) = pt (localCoord F z)) ∧
      ContinuousOn (localCoord F) QuantumZipper.Hbar ∧
      InjOn (localCoord F) QuantumZipper.Hbar := by
  let f := localCoord F
  have hpa (z : ℂ) (hz : z ∈ QuantumZipper.Hbar) : pt z ∈ closure half :=
    N4_5.pt_mem_closure_half hz
  have hfin (z : ℂ) (hz : z ∈ QuantumZipper.Hbar) : F (pt z) = pt (f z) := by
    have hm : F (pt z) ∈ pt '' closure U := hFim ▸ mem_image_of_mem F (hpa z hz)
    obtain ⟨v,hv,he⟩ := hm
    change F (pt z) = pt (value (F (pt z)))
    rw [← he]
    rfl
  have hfc : ContinuousOn f QuantumZipper.Hbar := by
    intro z hz
    have hFz := (hFc _ (hpa z hz)).comp OnePoint.continuous_coe.continuousWithinAt hpa
    have hfin' := hfin z hz
    change ContinuousWithinAt (value ∘ F ∘ pt) QuantumZipper.Hbar z
    have hv : ContinuousAt value (F (pt z)) := hfin'.symm ▸ N1_1.continuousAt_value (f z)
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := F ∘ pt) hv hFz
  have hfi : InjOn f QuantumZipper.Hbar := fun z hz v hv he =>
    OnePoint.coe_injective (hFi (hpa z hz) (hpa v hv)
      ((hfin z hz).trans ((congrArg pt he).trans (hfin v hv).symm)))
  exact ⟨hfin,hfc,hfi⟩

theorem chart_upperCollar {U : Set ℂ} {F : SphereMap} {Ψ : ℂ → ℂ} {y : ℂ}
    {a b : ℝ} (hU : U ⊆ H) (hFc : ContinuousOn F (closure half))
    (hFi : InjOn F (closure half)) (hFim : F '' closure half = pt '' closure U)
    (hF : IsConformalBijection (localCoord F) H U)
    (hΨc : ContinuousOn Ψ (closure U \ {y}))
    (hΨ : MapsTo Ψ U H) (hInv : ∀ z ∈ closure U, z ≠ y → F (pt (Ψ z)) = pt z)
    (hyU : y ∉ U) (hy : 0 < y.im) (ha : Ψ (a : ℂ) = (b : ℂ))
    (haU : (a : ℂ) ∈ closure U) {r : ℝ} (hr : 0 < r)
    (hcol : ball (a : ℂ) r ∩ H ⊆ U) :
    UpperCollar H F b := by
  let f := localCoord F
  have hpa (z : ℂ) (hz : z ∈ QuantumZipper.Hbar) : pt z ∈ closure half :=
    N4_5.pt_mem_closure_half hz
  obtain ⟨hfin,hfc,hfi⟩ := coord_on_closed_half hFc hFi hFim
  have han : (a : ℂ) ≠ y := fun he => hy.ne' (by rw [← he,Complex.ofReal_im])
  have hFb : F (realPt b) = realPt a := by
    have h := hInv (a : ℂ) haU han
    rw [ha] at h
    exact h
  have hfb : f b = (a : ℂ) := congrArg value hFb
  have hclU (z : ℂ) (hz : z ∈ QuantumZipper.Hbar) : f z ∈ closure U := by
    have hm : F (pt z) ∈ pt '' closure U := hFim ▸ mem_image_of_mem F (hpa z hz)
    rw [hfin z hz] at hm
    obtain ⟨v,hv,he⟩ := hm
    change localCoord F z ∈ closure U
    exact (OnePoint.coe_injective he) ▸ hv
  have hbd (t : ℝ) : f t ∉ U := by
    intro ht
    obtain ⟨z,hz,he⟩ := hF.2.surjOn ht
    have he' := hfi (show z ∈ QuantumZipper.Hbar from (show 0 < z.im from hz).le)
      (show (t : ℂ) ∈ QuantumZipper.Hbar from by change 0 ≤ (t : ℂ).im; simp) he
    have : 0 < (t : ℂ).im := he' ▸ hz
    simp at this
  have hcont := (hfc (b:ℂ) (by change 0 ≤ (b:ℂ).im; simp)).tendsto
  have hnear : ∀ᶠ z in 𝓝[QuantumZipper.Hbar] (b : ℂ), f z ∈ ball (a : ℂ) r :=
    hcont.eventually (by change ball (a:ℂ) r ∈ 𝓝 (f b); rw [hfb]; exact ball_mem_nhds _ hr)
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hnear)
  have hreal (z : ℂ) (hz : z ∈ ball (b : ℂ) d) (him : z.im = 0) : (f z).im = 0 := by
    have hzH : z ∈ QuantumZipper.Hbar := him.symm.le
    have hmem := closure_mono hU (hclU z hzH)
    change f z ∈ closure QuantumZipper.H at hmem
    rw [InteractingSLE.closure_H] at hmem
    refine le_antisymm (le_of_not_gt fun h => ?_) hmem
    have he : (↑z.re : ℂ) = z := Complex.ext (by simp) (by simp [him])
    exact hbd z.re (he.symm ▸ hcol ⟨hd' hz hzH,h⟩)
  obtain ⟨G,hGd,hGeq,-⟩ := QuantumZipper.CA.exists_reflection_extension
    (g := f) (x := b) (r := d) (hF.1.mono inter_subset_left)
    (hfc.mono inter_subset_left) (fun z hz h => hreal z hz h)
  have hGreal (z : ℂ) (hz : z ∈ ball (b : ℂ) d) (him : z.im = 0) :
      (G z).im = 0 := by rw [hGeq ⟨him.symm.le,hz⟩]; exact hreal z hz him
  have hGmap : MapsTo G (ball (b : ℂ) d ∩ QuantumZipper.H) QuantumZipper.H :=
    fun z hz => (hGeq ⟨(show 0 < z.im from hz.2).le,hz.1⟩).symm ▸ hU (hF.2.mapsTo hz.2)
  have hGinj : InjOn G (ball (b : ℂ) d ∩ QuantumZipper.H) := fun z hz v hv he =>
    hF.2.injOn hz.2 hv.2 ((hGeq ⟨(show 0 < z.im from hz.2).le,hz.1⟩).symm.trans (he.trans (hGeq ⟨(show 0 < v.im from hv.2).le,hv.1⟩)))
  obtain ⟨l,hl,hl'⟩ := N4_6PositiveReal.reflected_deriv_positive hd hGd hGreal hGmap hGinj
  have hderc := ((hGd.analyticOnNhd isOpen_ball).deriv.continuousOn _ (mem_ball_self hd)).continuousAt (ball_mem_nhds _ hd)
  have hpos : ∀ᶠ z in 𝓝 (b : ℂ), 0 < (deriv G z).re :=
    (Complex.continuous_re.continuousAt.comp hderc).tendsto.eventually
      (Ioi_mem_nhds (by change 0 < (deriv G (b:ℂ)).re; rw [hl',Complex.ofReal_re]; exact hl))
  obtain ⟨e,he,he'⟩ := Metric.eventually_nhds_iff.1 hpos
  let δ := min d e / 2
  have hδ : 0 < δ := half_pos (lt_min hd he)
  have hδd : δ < d := by dsimp [δ]; linarith [min_le_left d e]
  have hδe : δ < e := by dsimp [δ]; linarith [min_le_right d e]
  have hball (t : ℝ) (ht : t ∈ Ioo (b-δ) (b+δ)) : (t : ℂ) ∈ ball (b : ℂ) δ := by
    rw [mem_ball,Complex.dist_eq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  have hmono : StrictMonoOn (fun t : ℝ => (f t).re) (Ioo (b-δ) (b+δ)) := by
    have hGmono : StrictMonoOn (fun t : ℝ => (G t).re) (Ioo (b-δ) (b+δ)) := by
      have hdiff (t : ℝ) (ht : t ∈ Ioo (b-δ) (b+δ)) :=
        ((hGd.differentiableAt (isOpen_ball.mem_nhds
          (ball_subset_ball hδd.le (hball t ht)))).hasDerivAt).real_of_complex
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt) ?_
      intro t ht
      rw [isOpen_Ioo.interior_eq] at ht
      rw [(hdiff t ht).deriv]
      exact he' (ball_subset_ball hδe.le (hball t ht))
    exact hGmono.congr fun t ht => congrArg Complex.re
      (hGeq ⟨by change 0 ≤ (t : ℂ).im; simp,ball_subset_ball hδd.le (hball t ht)⟩)
  have hnearΨ : ∀ᶠ z in 𝓝[closure U \ {y}] (a : ℂ), Ψ z ∈ ball (b : ℂ) δ :=
    (hΨc _ ⟨haU,han⟩).tendsto.eventually (by rw [ha]; exact ball_mem_nhds _ hδ)
  obtain ⟨s,hs,hs'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hnearΨ)
  refine ⟨δ,hδ,inter_subset_right,hFc.mono ?_,⟨min r s,lt_min hr hs,?_⟩,?_,hmono⟩
  · rintro _ ⟨z,hz,rfl⟩
    apply hpa
    have hh : z ∈ closure QuantumZipper.H := hz.2
    simpa only [InteractingSLE.closure_H] using hh
  · rintro z ⟨hz,hzH⟩
    rw [hFb] at hz
    change z ∈ ball (a:ℂ) (min r s) at hz
    have hzU := hcol ⟨ball_subset_ball (min_le_left _ _) hz,hzH⟩
    have hzy : z ≠ y := fun he => hyU (he ▸ hzU)
    refine ⟨Ψ z,⟨hs' (ball_subset_ball (min_le_right _ _) hz) ⟨subset_closure hzU,hzy⟩,
      hΨ hzU⟩,?_⟩
    exact congrArg value (hInv z (subset_closure hzU) hzy)
  · intro t ht
    have htH : (t : ℂ) ∈ QuantumZipper.Hbar := by change 0 ≤ (t : ℂ).im; simp
    rw [show realPt t = pt (t : ℂ) from rfl,hfin t htH]
    have hi := hreal t (ball_subset_ball hδd.le (hball t ht)) (by simp)
    change pt (f t) = pt (↑(f t).re : ℂ)
    exact congrArg pt (Complex.ext (by simp) (by simp [hi]))

end IGBlueprint.Lib.N5_4
