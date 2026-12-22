import IGBlueprint.Lib.N13_1FinSlit
import IGBlueprint.Lib.N59_2FinStem
import IGBlueprint.Lib.N1_1Aut

/-!
# Node 43.3, the slit chart: normalization at infinity

`Nor E φ τ`: `φ` is a conformal map of the half-plane onto `E`, near infinity it is the identity up to a
vanishing term, and `τ` is the argument of the derivative that vanishes at infinity. `nor_of_stem`: the complement of
a simple arc has such a map. `exists_aff`: another conformal map onto `E` that fixes infinity is `φ` after a real affine map.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib

structure Nor (E : Set ℂ) (φ : ℂ → ℂ) (τ : ℂ → ℝ) : Prop where
  conf : IsConformalBijection φ H E
  near : Tendsto (fun z => φ z - z) (cobounded ℂ ⊓ 𝓟 H) (𝓝 0)
  lift : Lift H φ τ
  zero : Tendsto τ (cobounded ℂ ⊓ 𝓟 H) (𝓝 0)
  bdd : ∃ M : ℝ, ∀ z ∈ H, ‖φ z - z‖ ≤ M

/-- A map near the identity goes to infinity. -/
theorem tendsto_of_near {φ : ℂ → ℂ} {c : ℂ} (h : Tendsto (fun z => φ z - z) (cobounded ℂ ⊓ 𝓟 H) (𝓝 c)) :
    Tendsto φ (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have h1 : Tendsto (fun z : ℂ => ‖z‖ - (‖c‖ + 1)) (cobounded ℂ ⊓ 𝓟 H) atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_norm_cobounded_atTop.mono_left inf_le_left)
  refine tendsto_atTop_mono' _ ?_ h1
  have h2 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 H, ‖φ z - z‖ < ‖c‖ + 1 := h.norm.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h2] with z hz
  have h3 := norm_sub_norm_le z (φ z)
  rw [norm_sub_rev] at h3
  linarith

theorem nor_of_stem {B : Curve} (hB : N59_2Fin.Stem B) : ∃ φ τ, Nor (H \ B.finiteTrace) φ τ := by
  have hy := N59_2Fin.hydroAt_of hB.trace_sub hB.start_im
  have hE : QuantumZipper.H \ N29_4Fin.Kf B.halfCut 1 = H \ B.finiteTrace := by
    rw [← hB.ext_eq]; exact N59_2Fin.ext_eq hB.trace_sub
  have hc := N59_2Fin.conf_at hy
  have hnear : Tendsto (fun z => localCoord (B.halfCut.f 1) z - z) (cobounded ℂ ⊓ 𝓟 H) (𝓝 0) := by
    have h1 := hy.hydro.2.2
    rw [← Metric.cobounded_eq_cocompact] at h1
    have h2 : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ ⊓ 𝓟 H) (𝓝 0) := tendsto_inv₀_cobounded.mono_left inf_le_left
    have h3 := (h2.mul h1).neg
    rw [zero_mul, neg_zero] at h3
    refine h3.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
    have hz0 : z ≠ 0 := Hydro.ne_zero_of_mem hz
    field_simp
    ring
  refine ⟨localCoord (B.halfCut.f 1), B.hydroArg, by rw [← hE]; exact hc, hnear, hB.chart.lift, ?_, N59_2Fin.bdd_at hy⟩
  have h1 := N29_4Fin.canon_tendsto_zero hy.hull (N59_2Fin.mapOut_at hy) (N59_2Fin.canon_at hy)
  rw [← Metric.cobounded_eq_cocompact] at h1
  have h2 : Tendsto (localCoord (B.halfCut.f 1)) (cobounded ℂ ⊓ 𝓟 H)
      (cobounded ℂ ⊓ 𝓟 (QuantumZipper.H \ N29_4Fin.Kf B.halfCut 1)) :=
    tendsto_inf.2 ⟨tendsto_of_near hnear, tendsto_principal.2 (by
      filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz using hc.2.mapsTo hz)⟩
  have h3 := ((Complex.continuous_im.tendsto _).comp (h1.comp h2)).neg
  rw [Complex.zero_im, neg_zero] at h3
  refine h3.congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
  show -(N29_4Fin.Lf B.halfCut 1 (localCoord (B.halfCut.f 1) z)).im = -B.halfCut.argDeriv 1 (localCoord B.hydroChart z)
  rw [show localCoord B.hydroChart z = localCoord (B.halfCut.f 1) z from rfl,
    N59_2Fin.argDeriv_eq_at hy (hc.2.mapsTo hz)]

/-- **Two conformal maps onto one region, both fixing infinity**, differ by a real affine map. -/
theorem exists_aff {E : Set ℂ} {φ F : ℂ → ℂ} (hφ : IsConformalBijection φ H E)
    (hM : ∃ M : ℝ, ∀ z ∈ H, ‖φ z - z‖ ≤ M)
    (hF : IsConformalBijection F H E) (hi : Tendsto F (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ)) :
    ∃ α β : ℝ, 0 < α ∧ ∀ z ∈ H, φ (α * z + β) = F z ∧ (α * z + β : ℂ) ∈ H := by
  set g := Function.invFunOn φ H with hg
  have hgb : IsConformalBijection g E H := InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hφ
  have hgr : ∀ w ∈ E, φ (g w) = w := fun w hw => Function.invFunOn_eq (hφ.2.surjOn hw)
  have hθ : IsConformalBijection (g ∘ F) H H := InteractingSLE.isConformalBijection_comp hgb hF
  obtain ⟨M, hM⟩ := hM
  have hinf : Tendsto (g ∘ F) (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded] at hi ⊢
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-M) hi)
    filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz
    have h1 := hM _ (hθ.2.mapsTo hz)
    have h2 : φ ((g ∘ F) z) = F z := hgr _ (hF.2.mapsTo hz)
    rw [h2] at h1
    have h3 := norm_sub_norm_le (F z) ((g ∘ F) z)
    linarith
  obtain ⟨α, β, hα, h⟩ := N1_1.affine_of_aut_H hθ hinf
  refine ⟨α, β, hα, fun z hz => ?_⟩
  have h1 := h z hz
  rw [← h1]
  exact ⟨hgr _ (hF.2.mapsTo hz), hθ.2.mapsTo hz⟩

end IGBlueprint.Lib.N43_3Fin
