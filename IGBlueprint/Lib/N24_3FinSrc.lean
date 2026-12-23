import IGBlueprint.Lib.N24_3FinTrunc
import IGBlueprint.Lib.N37_3Carry
import IGBlueprint.Lib.N21_1DiskCovTransport
import IGBlueprint.Lib.N21_2FinGreen

/-! # Node 24.3: the Laplacian and the covariance in the two charts

`negLap_comp` is the covariance of the Laplacian at one point, `exists_src` the source of a
harmonic function cut off near a closed set, and `green_push` the covariance of the Green form
on the complement of a hull. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal Real
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N21_2Fin

local notation "sm" => ((⊤ : ℕ∞) : WithTop ℕ∞)

theorem negLap_comp {A : Window} {V : Set ℂ} (hV : IsOpen V) {w : ℂ → ℝ} (hw : ∀ z ∈ A, ContDiffAt ℝ sm w z)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g V) {z : ℂ} (hz : z ∈ V) (hgz : g z ∈ A) :
    negLap (fun x => w (g x)) z = ‖deriv g z‖^2 * negLap w (g z) := by
  obtain ⟨θ,hθ⟩ := N26_1Fin.exists_plateau (U := A) (isCompact_singleton (x := g z)) (singleton_subset_iff.2 hgz)
  obtain ⟨O,hO,hKO,hO1⟩ := hθ.2.2.2
  have hp := (zs_of_mul (zs_plateau hθ) hw).1
  have hcg : ContinuousAt g z := (hg.differentiableAt (hV.mem_nhds hz)).continuousAt
  have hO' : O ∈ 𝓝 (g z) := hO.mem_nhds (hKO rfl)
  have h2 : ContDiff ℝ 2 fun x => θ x*w x := hp.of_le (by simp)
  have e1 : (fun x => w (g x)) =ᶠ[𝓝 z] fun x => θ (g x)*w (g x) := by
    filter_upwards [hcg.preimage_mem_nhds hO'] with x hx
    rw [show θ (g x) = 1 from hO1 hx,one_mul]
  have e2 : w =ᶠ[𝓝 (g z)] fun x => θ x*w x := by
    filter_upwards [hO'] with x hx
    rw [show θ x = 1 from hO1 hx,one_mul]
  rw [N22_1Fin.negLap_congr e1,N22_1Fin.negLap_congr e2]
  have hga : AnalyticAt ℂ g z := hg.analyticAt (hV.mem_nhds hz)
  have hd2 : ∀ (F : ℂ → ℝ) (z : ℂ), ContDiffAt ℝ 2 F z → negLap F z = -(2*π)⁻¹*Laplacian.laplacian F z := fun F z hF => by
    have h1 : ∀ v : ℂ, d2 F v z = iteratedFDeriv ℝ 2 F z ![v, v] := fun v => by
      rw [iteratedFDeriv_two_apply]
      unfold d2
      rw [fderiv_clm_apply ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)) (differentiableAt_const v)]
      simp
    rw [negLap,InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,h1,h1]
    ring
  rw [hd2 (fun x => θ (g x)*w (g x)) z (h2.contDiffAt.comp z ((hga.contDiffAt (n := 2)).restrict_scalars ℝ)),hd2 _ _ h2.contDiffAt,N37_3Cy.laplacian_comp_holo_at hV h2 hg hz]
  ring

theorem smooth_cut {U : Window} {K : Set ℂ} {q ψ : ℂ → ℝ} (hq : Harmonic (points U \ K) q)
    (hψ : plateau K U ψ 1) {z : ℂ} (hz : z ∉ K) : ContDiffAt ℝ sm (ψ*q) z := by
  by_cases hzU : z ∈ points U
  · exact hψ.1.contDiffAt.mul ((HarmonicAt.analyticAt (hq z ⟨hzU,hz⟩)).contDiffAt)
  · have h0 : ψ*q =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hzU (hψ.2.2.1 h)] with w hw
      show ψ w*_ = 0
      rw [hw]; exact zero_mul _
    exact contDiffAt_const.congr_of_eventuallyEq h0

theorem exists_src {U : Window} {K : Set ℂ} (hK : IsClosed K) {q ψ : ℂ → ℝ} (hq : Harmonic (points U \ K) q)
    (hψ : plateau K U ψ 1) : ∃ S : Test U, ∀ z, S z = Kᶜ.indicator (fun z => -negLap (ψ*q) z) z := by
  have ho : IsOpen Kᶜ := hK.isOpen_compl
  obtain ⟨V,hV,hKV,hV1⟩ := hψ.2.2.2
  have hVU : V ⊆ points U := fun z hz => hψ.2.2.1 (subset_tsupport _ (by
    rw [Function.mem_support,hV1 hz]; exact one_ne_zero))
  have hz0 : ∀ z ∈ V, Kᶜ.indicator (fun z => -negLap (ψ*q) z) z = 0 := fun z hz => by
    by_cases hzo : z ∈ Kᶜ
    · rw [indicator_of_mem hzo,neg_eq_zero]
      have h1 : ψ*q =ᶠ[𝓝 z] q := by
        filter_upwards [hV.mem_nhds hz] with w hw
        show ψ w*_ = _
        rw [hV1 hw,one_mul]
      rw [N22_1Fin.negLap_congr h1]
      exact negLap_harmonic (hq z ⟨hVU hz,hzo⟩)
    · exact indicator_of_notMem hzo _
  have hsm : ContDiff ℝ sm (Kᶜ.indicator (fun z => -negLap (ψ*q) z)) := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ V
    · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (eventually_of_mem (hV.mem_nhds hz) hz0)
    · have hzo : z ∈ Kᶜ := fun h => hz (hKV h)
      refine (contDiffAt_negLap (smooth_cut hq hψ hzo)).neg.congr_of_eventuallyEq ?_
      filter_upwards [ho.mem_nhds hzo] with w hw
      exact indicator_of_mem hw _
  have hsupp : tsupport (Kᶜ.indicator (fun z => -negLap (ψ*q) z)) ⊆ tsupport ψ := by
    refine closure_minimal (fun z hz => ?_) (isClosed_tsupport _)
    by_contra h
    refine hz ?_
    by_cases hzo : z ∈ Kᶜ
    · rw [indicator_of_mem hzo,neg_eq_zero]
      have h0 : ψ*q =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with w hw
        show ψ w*_ = 0
        rw [hw]; exact zero_mul _
      rw [N22_1Fin.negLap_congr h0]
      exact negLap_harmonic (InnerProductSpace.harmonicOnNhd_const (0:ℝ) z (mem_univ z))
    · exact indicator_of_notMem hzo _
  exact ⟨⟨_,hsm,HasCompactSupport.intro hψ.2.1 fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hsupp h),hsupp.trans hψ.2.2.1⟩,fun _ => rfl⟩

/-- A chart between two windows. -/
theorem isConf {U V : Window} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (points V)) (hb : BijOn g (points V) (points U)) :
    SupercriticalConformalCovariance.IsConformalBijection g (V : Set ℂ) (U : Set ℂ) := ⟨hg,hb⟩

/-- The Green form off a closed set under a chart. -/
theorem green_push {U V : Window} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (points V)) (hb : BijOn g (points V) (points U))
    {K K' : Set ℂ} (hK : IsClosed K) (hK' : IsClosed K') (hKK : ∀ z ∈ points V, g z ∈ K ↔ z ∈ K')
    {φ₁ φ₂ : Test V} {ψ₁ ψ₂ : Test U} (h₁ : IsPush g V φ₁ ψ₁) (h₂ : IsPush g V φ₂ ψ₂) :
    greenCov (points U \ K) ψ₁ ψ₂ = greenCov (points V \ K') φ₁ φ₂ := by
  have hc := isConf hg hb
  have hb' : BijOn g (sv V K' hK' : Set ℂ) (sv U K hK : Set ℂ) := by
    refine ⟨fun z hz => ⟨hb.mapsTo hz.1,mt (hKK z hz.1).1 hz.2⟩,hb.injOn.mono (sv_le hK'),fun y hy => ?_⟩
    obtain ⟨z,hz,rfl⟩ := hb.surjOn hy.1
    exact ⟨z,⟨hz,mt (hKK z hz).2 hy.2⟩,rfl⟩
  have hc' := isConf (U := sv U K hK) (V := sv V K' hK') (hg.mono (sv_le hK')) hb'
  have h := N21_1Pair.covariance_conformal_subdomain hc (sv_le hK') hc' φ₁ φ₂
  rw [IsPush.unique hg hb.injOn h₁ (isPush_confPushTest hc φ₁),IsPush.unique hg hb.injOn h₂ (isPush_confPushTest hc φ₂)]
  exact h

end IGBlueprint.Lib.N24_3Fin
