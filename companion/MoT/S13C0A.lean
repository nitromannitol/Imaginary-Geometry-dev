import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76QuantumData

/-!
# 13.C0: two charts of one domain differ by a real Moebius map, also on the boundary
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint

namespace MoT.S13C0

variable {F F' : SphereMap} {U : Region} {x y x' y' : Sph}

theorem pt_mem {z : ℂ} : pt z ∈ half ↔ z ∈ H :=
  ⟨fun ⟨_, hw, e⟩ => OnePoint.coe_injective e ▸ hw, fun h => ⟨z, h, rfl⟩⟩

/-- A chart in finite coordinates. -/
theorem chart_fin (hF : ChordChart F U x y) (hU : pole ∉ U) :
    (∀ z ∈ H, F (pt z) = pt (localCoord F z)) ∧ DifferentiableOn ℂ (localCoord F) H ∧
      BijOn (localCoord F) H (pt ⁻¹' U) := by
  obtain ⟨⟨⟨-, -, hb, -, hd⟩, -⟩, -, -⟩ := hF
  have hm : ∀ z ∈ H, F (pt z) ∈ U := fun z hz => hb.mapsTo (pt_mem.2 hz)
  have hl : ∀ z ∈ H, F (pt z) = pt (localCoord F z) := fun z hz => by
    have h1 : F (pt z) ≠ pole := fun h => hU (h ▸ hm z hz)
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h1
    simp only [localCoord, Function.comp_apply, ← hw]; rfl
  refine ⟨hl, fun z hz => ?_, fun z hz => ?_, fun z hz w hw he => ?_, fun w hw => ?_⟩
  · exact (hd z (pt_mem.2 hz) (fun h => hU (h ▸ hm z hz))).differentiableWithinAt
  · show pt _ ∈ U
    rw [← hl z hz]; exact hm z hz
  · exact OnePoint.coe_injective (hb.injOn (pt_mem.2 hz) (pt_mem.2 hw)
      ((hl z hz).trans ((congrArg pt he).trans (hl w hw).symm)))
  · obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hb.surjOn hw
    exact ⟨z, hz, OnePoint.coe_injective ((hl z hz).symm.trans e)⟩

/-- **Two charts of one domain differ by a real Moebius map**, in the half-plane and on the real line. -/
theorem exists_mobius (hF : ChordChart F U x y) (hF' : ChordChart F' U x' y') (hU : pole ∉ U) :
    ∃ a b c d : ℝ, 0 < a * d - b * c ∧
      (∀ z ∈ H, F (pt z) = F' (pt ((a * z + b) / (c * z + d)))) ∧
      ∀ t : ℝ, c * t + d ≠ 0 → F (realPt t) = F' (realPt ((a * t + b) / (c * t + d))) := by
  obtain ⟨l1, d1, b1⟩ := chart_fin hF hU
  obtain ⟨l2, d2, b2⟩ := chart_fin hF' hU
  have hop : IsOpen H := QuantumZipper.isOpen_H
  have hi := IGBlueprint.Lib.N79_1Ring.differentiableOn_invFunOn hop d2 b2.injOn
  rw [b2.image_eq] at hi
  have hib : BijOn (Function.invFunOn (localCoord F') H) (pt ⁻¹' U) H := b2.symm b2.invOn_invFunOn.symm
  obtain ⟨a, b, c, d, hdet, hM⟩ :=
    QuantumZipper.CA.exists_realMobius_of_bijOn_H (hi.comp d1 b1.mapsTo) (hib.comp b1)
  have key : ∀ z ∈ H, F (pt z) = F' (pt (QuantumZipper.CA.realMobius a b c d z)) := fun z hz => by
    rw [← hM hz, l1 z hz, Function.comp_apply, l2 _ (hib.mapsTo (b1.mapsTo hz))]
    exact congrArg pt (b2.invOn_invFunOn.2 (b1.mapsTo hz)).symm
  refine ⟨a, b, c, d, hdet, key, fun t ht => ?_⟩
  have : (𝓝[H] (t : ℂ)).NeBot := Lib.N6_6.neBot_real t
  have hL : ∀ᶠ z in 𝓝[H] (t : ℂ), z ∈ H := self_mem_nhdsWithin
  have hne : (c : ℂ) * t + d ≠ 0 := by exact_mod_cast ht
  have h1 := Lib.N6_6.tendsto_chart hF.1.2 (tendsto_id.mono_left nhdsWithin_le_nhds) hL
  have h2 : Tendsto (QuantumZipper.CA.realMobius a b c d) (𝓝[H] (t : ℂ))
      (𝓝 (((a * t + b) / (c * t + d) : ℝ) : ℂ)) := by
    have h3 : ContinuousAt (QuantumZipper.CA.realMobius a b c d) (t : ℂ) :=
      ((continuous_const.mul continuous_id).add continuous_const).continuousAt.div
        ((continuous_const.mul continuous_id).add continuous_const).continuousAt hne
    have h4 := h3.tendsto.mono_left (nhdsWithin_le_nhds (s := H))
    rwa [show QuantumZipper.CA.realMobius a b c d t = (((a * t + b) / (c * t + d) : ℝ) : ℂ) by
      simp [QuantumZipper.CA.realMobius]] at h4
  have h5 := Lib.N6_6.tendsto_chart hF'.1.2 h2
    (hL.mono fun z hz => QuantumZipper.CA.realMobius_mem_H hdet hz)
  exact tendsto_nhds_unique (h1.congr' (hL.mono fun z hz => key z hz)) h5

/-- A real Moebius map which keeps each of the two rays is a dilation. -/
theorem mobius_dilation {a b c d : ℝ} (hdet : 0 < a * d - b * c)
    (h1 : ∀ t < 0, (a * t + b) * (c * t + d) ≤ 0) (h2 : ∀ t > 0, 0 ≤ (a * t + b) * (c * t + d)) :
    b = 0 ∧ c = 0 ∧ 0 < a / d := by
  have lim : ∀ f : ℝ → ℝ, Continuous f → (∀ t < 0, f t ≤ 0) → (∀ t > 0, 0 ≤ f t) → f 0 = 0 := by
    intro f hf h h'
    refine le_antisymm ?_ ?_
    · refine le_of_tendsto (hf.tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s := Iio 0))) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using h t ht
    · refine ge_of_tendsto (hf.tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using h' t ht
  have e1 : b * d = 0 := by
    simpa using lim (fun t => (a * t + b) * (c * t + d)) (by fun_prop) h1 h2
  have e2 : a * c = 0 := by
    have hq : ∀ s : ℝ, s ≠ 0 → (a + b * s) * (c + d * s) = s ^ 2 * ((a * s⁻¹ + b) * (c * s⁻¹ + d)) :=
      fun s hs => by field_simp
    simpa using lim (fun s => (a + b * s) * (c + d * s)) (by fun_prop)
      (fun s hs => by
        show (a + b * s) * (c + d * s) ≤ 0
        rw [hq s hs.ne]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) (h1 _ (inv_lt_zero.2 hs)))
      (fun s hs => by
        show 0 ≤ (a + b * s) * (c + d * s)
        rw [hq s (ne_of_gt hs)]
        exact mul_nonneg (sq_nonneg s) (h2 _ (inv_pos.2 hs)))
  have e3 : 0 ≤ a * d + b * c := by nlinarith [h2 1 one_pos]
  have h3 : 0 < a * d := by
    by_contra h
    nlinarith
  have ha : a ≠ 0 := fun h => by simp [h] at h3
  have hd : d ≠ 0 := fun h => by simp [h] at h3
  refine ⟨(mul_eq_zero.1 e1).resolve_right hd, (mul_eq_zero.1 e2).resolve_left ha, ?_⟩
  rw [div_eq_mul_inv, ← mul_pos_iff_of_pos_right (mul_self_pos.2 hd)]
  calc 0 < a * d := h3
    _ = _ := by field_simp

end MoT.S13C0
