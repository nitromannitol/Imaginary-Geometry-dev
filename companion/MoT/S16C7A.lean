import IGBlueprint.Lib.N46_2FinMeaC
import MoT.SRO5A
import MoT.Anc12Def

/-!
# 16.C7, part A: a continuous map of the sphere which is conformal off a removable set is `z ↦ a z`

Text: `paper/parts/22-zip.tex`, lines 851-861 ("This gives a continuous map of spheres, univalent off the sampled seam ...
Hence it is a similarity fixing zero and infinity").
Proof: take `z₀` off the seam. Then `Φ` takes the value `Φ z₀ = v₀` only at `z₀`, so `1/(Φ - v₀)`, with the value `0` at the poles
of `Φ`, is finite and continuous off `z₀`. Removability makes it holomorphic and injective there. In the coordinate `1/(z - z₀)` it is an
injective entire map which keeps `0` and `∞`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint MoT.Anc
open IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann

namespace MoT.S16C7

theorem pt_value {x : Sph} (h : x ≠ pole) : pt (value x) = x := by
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h; rfl

theorem value_cont {x : Sph} (h : x ≠ pole) : ContinuousAt value x := by
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  exact OnePoint.continuousAt_coe.2 continuousAt_id

theorem value_inj {x y : Sph} (hx : x ≠ pole) (hy : y ≠ pole) (h : value x = value y) : x = y := by
  rw [← pt_value hx, h, pt_value hy]

theorem toPole_val {p w : ℂ} (h : w ≠ p) : toPole p (pt w) = pt (w - p)⁻¹ := Lib.HydroBdry.toPole_pt (sub_ne_zero.2 h)

theorem toPole_ne {p : ℂ} {x : Sph} (h : x ≠ pt p) : toPole p x ≠ pole := fun he =>
  h ((toPole p).injective (he.trans (toPole_self p).symm))

/-- **A continuous map of the sphere, conformal and injective off a removable closed set, is `z ↦ a z`,** if it keeps `0` and `∞` and
keeps the set and its complement apart. -/
theorem similarity {c : Set ℂ} (hcl : IsClosed c) (hr : LocRem univ c) {Φ : SphereMap} (hΦ : Continuous Φ) (h0 : Φ (pt 0) = pt 0) (hp : Φ pole = pole)
    (hi : ∀ z ∉ c, ∀ w, Φ (pt z) = Φ (pt w) → z = w) (hne : ∀ z ∉ c, Φ (pt z) ≠ pole)
    (hd : ∀ z ∉ c, DifferentiableAt ℂ (localCoord Φ) z) : ∃ a : ℂ, a ≠ 0 ∧ Φ = atInfinity (mulChart a) := by
  obtain ⟨z₀, hz₀⟩ : ∃ z, z ∉ c := by
    by_contra h
    push Not at h
    exact not_locRem_of_isOpen isOpen_univ univ_nonempty subset_rfl (hr.mono subset_rfl fun z _ => h z)
  set v₀ := value (Φ (pt z₀)) with hv
  have hv₀ : pt v₀ = Φ (pt z₀) := pt_value (hne z₀ hz₀)
  have only : ∀ x, x ≠ pt z₀ → Φ x ≠ pt v₀ := by
    intro x hx he
    induction x using OnePoint.rec with
    | infty => exact hne z₀ hz₀ (hv₀ ▸ he ▸ hp)
    | coe w => exact hx (congrArg pt (hi z₀ hz₀ w (hv₀.symm.trans he.symm)).symm)
  -- the reciprocal, finite off `z₀`
  let S : ℂ → ℂ := fun z => value (toPole v₀ (Φ (pt z)))
  have hfin : ∀ z, z ≠ z₀ → toPole v₀ (Φ (pt z)) ≠ pole := fun z hz => toPole_ne (only _ fun h => hz (OnePoint.coe_injective h))
  have hScont : ContinuousOn S {z₀}ᶜ := fun z hz => (ContinuousAt.comp (g := value)
    (f := fun w : ℂ => toPole v₀ (Φ (pt w))) (value_cont (hfin z hz))
    (((toPole v₀).continuous.comp hΦ).comp OnePoint.continuous_coe).continuousAt).continuousWithinAt
  have hSe : ∀ z ∉ c, z ≠ z₀ → S z = (localCoord Φ z - v₀)⁻¹ ∧ localCoord Φ z ≠ v₀ := fun z hz hzz => by
    have h1 : pt (localCoord Φ z) = Φ (pt z) := pt_value (hne z hz)
    have h2 : localCoord Φ z ≠ v₀ := fun h => only (pt z) (fun h => hzz (OnePoint.coe_injective h)) (by rw [← h1, h])
    refine ⟨?_, h2⟩
    show value (toPole v₀ (Φ (pt z))) = _
    rw [← h1, toPole_val h2]; rfl
  have hSd : DifferentiableOn ℂ S ({z₀}ᶜ \ c) := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun w => (localCoord Φ w - v₀)⁻¹) z :=
      ((hd z hz.2).sub_const v₀).inv (sub_ne_zero.2 (hSe z hz.2 hz.1).2)
    refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_compl_singleton.sdiff hcl).mem_nhds hz] with w hw
    exact (hSe w hw.2 hw.1).1
  have hSi : InjOn S ({z₀}ᶜ \ c) := fun z hz w hw h =>
    hi z hz.2 w ((toPole v₀).injective (value_inj (hfin z hz.1) (hfin w hw.1) h))
  obtain ⟨hSd', hSi'⟩ := hr {z₀}ᶜ (subset_univ _) isOpen_compl_singleton S hScont hSd hSi
  -- in the coordinate `1/(z - z₀)`
  let M : Sph → Sph := fun x => toPole v₀ (Φ ((toPole z₀).symm x))
  have hMc : Continuous M := (toPole v₀).continuous.comp (hΦ.comp (toPole z₀).symm.continuous)
  have hMp : M pole = pole := by
    show toPole v₀ (Φ ((toPole z₀).symm pole)) = pole
    rw [← toPole_self z₀, Homeomorph.symm_apply_apply, ← hv₀, toPole_self, toPole_self]
  have hM0 : M (pt 0) = pt 0 := by
    show toPole v₀ (Φ ((toPole z₀).symm (pt 0))) = pt 0
    rw [← toPole_pole z₀, Homeomorph.symm_apply_apply, hp, toPole_pole, toPole_pole]
  have hMn : ∀ ζ : ℂ, M (pt ζ) ≠ pole := fun ζ => toPole_ne (only _ fun h => by
    have := congrArg (toPole z₀) h
    rw [Homeomorph.apply_symm_apply, toPole_self] at this
    exact OnePoint.coe_ne_infty _ this)
  let R : ℂ → ℂ := fun ζ => value (M (pt ζ))
  have hR : ∀ ζ, pt (R ζ) = M (pt ζ) := fun ζ => pt_value (hMn ζ)
  have hRS : ∀ ζ, ζ ≠ 0 → R ζ = S (z₀ + ζ⁻¹) := fun ζ hζ => by
    have : (toPole z₀).symm (pt ζ) = pt (z₀ + ζ⁻¹) := by
      rw [Homeomorph.symm_apply_eq, toPole_val (by simpa using hζ)]; simp
    show value (toPole v₀ (Φ _)) = _
    rw [this]
  have hRc : Continuous R := continuous_iff_continuousAt.2 fun ζ =>
    ContinuousAt.comp (g := value) (value_cont (hMn ζ)) (hMc.comp OnePoint.continuous_coe).continuousAt
  have hm : MapsTo (fun ζ : ℂ => z₀ + ζ⁻¹) (univ \ {0}) {z₀}ᶜ := fun ζ hζ => by
    have : ζ ≠ 0 := hζ.2
    simpa using this
  obtain ⟨hRd, hRi⟩ := LocRem.point univ 0 univ subset_rfl isOpen_univ R hRc.continuousOn
    ((hSd'.comp (fun ζ hζ => ((differentiableAt_inv (show ζ ≠ 0 from hζ.2)).const_add z₀).differentiableWithinAt) hm).congr
      fun ζ hζ => hRS ζ hζ.2)
    (fun ζ hζ ξ hξ h => by
      rw [hRS ζ hζ.2, hRS ξ hξ.2] at h
      exact inv_injective (add_left_cancel (hSi' (hm hζ) (hm hξ) h)))
  have hRt : Tendsto R (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    have h1 : Tendsto (fun ζ : ℂ => pt ζ) (Bornology.cobounded ℂ) (𝓝 pole) := by
      rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
    have h2 : Tendsto (fun ζ => pt (R ζ)) (Bornology.cobounded ℂ) (𝓝 pole) := by
      simp only [hR]
      have := (hMc.tendsto pole).comp h1
      rwa [hMp] at this
    have h3 : Bornology.cobounded ℂ = (𝓝 pole).comap pt := by
      rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]; exact (OnePoint.comap_coe_nhds_infty (X := ℂ)).symm
    rw [h3, tendsto_comap_iff, ← h3]; exact h2
  obtain ⟨b, hb, hRb⟩ := SRO5.plane_auto (differentiableOn_univ.1 hRd) (injOn_univ.1 hRi)
    (by show value (M (pt 0)) = 0; rw [hM0]; rfl) hRt
  have hΦz : ∀ z, Φ (pt z) = pt (v₀ + b⁻¹ * (z - z₀)) := fun z => by
    by_cases hz : z = z₀
    · subst hz; simp [hv₀]
    have hz' := sub_ne_zero.2 hz
    apply (toPole v₀).injective
    rw [toPole_val (by simp [hb, hz'])]
    have h1 := hR (z - z₀)⁻¹
    rw [hRb] at h1
    have h2 : M (pt (z - z₀)⁻¹) = toPole v₀ (Φ (pt z)) := by
      show toPole v₀ (Φ _) = _
      rw [← toPole_val hz, Homeomorph.symm_apply_apply]
    rw [← h2, ← h1]
    congr 1
    simp [mulChart, mul_comm]
  have h00 : v₀ + b⁻¹ * (0 - z₀) = 0 := OnePoint.coe_injective ((hΦz 0).symm.trans h0)
  refine ⟨b⁻¹, inv_ne_zero hb, funext fun x => ?_⟩
  induction x using OnePoint.rec with
  | infty => exact hp
  | coe z =>
    refine (hΦz z).trans (congrArg pt ?_)
    show _ = b⁻¹ * z
    linear_combination h00

end MoT.S16C7
