import IGBlueprint.Lib.S2_N11_4NormalChart
import IGBlueprint.Lib.N11_4ArwBor

/-!
# Node 11.4, the arrival: the chart scaled at an inner point is unique

`N11_4F.normal_unique` with the condition of `N11_4ArwBor`: the change of charts fixes `0` and the pole, so it is a dilation, and
it takes a point of modulus `1` to a point of modulus `1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex
open QuantumZipper.CA (realMobius)

namespace IGBlueprint
namespace Lib.N11_4Arw

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F

private theorem pt_value {q : Sph} (hq : q ∈ half) : pt (value q) = q := by
  obtain ⟨w, -, rfl⟩ := hq
  rfl

/-- **The chart scaled at an inner point is unique.** As `N11_4F.normal_unique`. -/
theorem normalI_unique {U : Region} (hU : U ⊆ half) {u : ℂ} {a c : Sph} {f g : SphereMap}
    (hf : NormalI U u a c f) (hg : NormalI U u a c g) (ha : LocalAt U a)
    (hc : LocalAt U c) : EqOn f g (closure half) := by
  obtain ⟨hfe, hf0, hfp, z1, hz1, hz1n, hz1u⟩ := hf
  obtain ⟨hge, hg0, hgp, z2, hz2, hz2n, hz2u⟩ := hg
  have hgb := hge.1.2.2.1
  have hfb := hfe.1.2.2.1
  have hgd : ∀ z, pt z ∈ half ∩ g ⁻¹' U → DifferentiableAt ℂ (localCoord g) z := fun z hz =>
    hge.1.2.2.2.2 z hz.1 fun h => by
      obtain ⟨w, -, hw⟩ := hU hz.2
      exact OnePoint.coe_ne_infty w (hw.trans h)
  obtain ⟨φ, hφc, hφe, hφm, hφS, hφd⟩ := chart_change hfe hU hge.2 hgd (S := closure half)
    Subset.rfl fun q _ => by
      filter_upwards [self_mem_nhdsWithin] with z hz using hgb.mapsTo hz
  have hV : half ∩ g ⁻¹' U = half := inter_eq_left.2 fun z hz => hgb.mapsTo hz
  rw [hV] at hφe hφm hφd
  have hcl : closure half ∪ half = closure half := union_eq_left.2 subset_closure
  rw [hV, hcl] at hφc
  rw [hcl] at hφe
  -- the three points are fixed
  have fix : ∀ q ∈ closure half, ∀ p, f q = p → g q = p → LocalAt U p → φ q = q := by
    intro q hq p h1 h2 hp
    exact fibre_unique_of_local hfe hU hp (hφS hq) hq ((hφe hq).trans h2) h1
  have h0 := fix _ zero_mem_closure_half a hf0 hg0 ha
  have hp := fix _ pole_mem_closure_half c hfp hgp hc
  -- it is an automorphism of the half plane
  have hm : ∀ {z : ℂ}, z ∈ QuantumZipper.H → pt z ∈ half := fun hz => mem_image_of_mem pt hz
  have hv : ∀ q ∈ half, value q ∈ QuantumZipper.H := by
    rintro q ⟨w, hw, rfl⟩
    exact hw
  have hφpt : ∀ z ∈ QuantumZipper.H, pt (localCoord φ z) = φ (pt z) := fun z hz =>
    pt_value (hφm (hm hz))
  have hbij : BijOn (localCoord φ) QuantumZipper.H QuantumZipper.H := by
    refine ⟨fun z hz => hv _ (hφm (hm hz)), fun z hz w hw h => ?_, fun w hw => ?_⟩
    · have h' : φ (pt z) = φ (pt w) := by rw [← hφpt z hz, ← hφpt w hw, h]
      refine OnePoint.coe_injective (hgb.injOn (hm hz) (hm hw) ?_)
      exact (hφe (subset_closure (hm hz))).symm.trans
        ((congrArg f h').trans (hφe (subset_closure (hm hw))))
    · obtain ⟨q, hq, e⟩ := hgb.surjOn (hfb.mapsTo (hm hw))
      have h' : φ q = pt w := by
        refine hfb.injOn (hφm hq) (hm hw) ?_
        exact (hφe (subset_closure hq)).trans e
      refine ⟨value q, hv q hq, ?_⟩
      show value (φ (pt (value q))) = w
      rw [pt_value hq, h']
      rfl
  have hdiff : DifferentiableOn ℂ (localCoord φ) QuantumZipper.H := fun z hz =>
    (hφd z (hm hz)).differentiableWithinAt
  obtain ⟨A, B, C, D, hdet, hEq⟩ := QuantumZipper.CA.exists_realMobius_of_bijOn_H hdiff hbij
  have hval : ∀ z ∈ QuantumZipper.H, φ (pt z) = pt (realMobius A B C D z) := fun z hz => by
    rw [← hφpt z hz, hEq hz]
  have hden : ∀ z ∈ QuantumZipper.H, (C : ℂ) * z + D ≠ 0 := by
    intro z hz h
    have him : C * z.im = 0 := by
      have := congrArg Complex.im h
      simpa using this
    have hC : C = 0 := (mul_eq_zero.1 him).resolve_right (ne_of_gt hz)
    have hD : D = 0 := by
      have := congrArg Complex.re h
      simpa [hC] using this
    rw [hC, hD] at hdet
    simp at hdet
  -- the limit of the automorphism along the half plane at a point of its closure
  have lim : ∀ (x : ℂ) (q : Sph), q = pt x → q ∈ closure half → φ q = q →
      Tendsto (fun z => realMobius A B C D z) (𝓝[QuantumZipper.H] x) (𝓝 x) := by
    intro x q hq hqc hfix
    subst hq
    have h1 : Tendsto φ (𝓝[half] (pt x)) (𝓝 (pt x)) := by
      have h5 : Tendsto φ (𝓝[half] (pt x)) (𝓝 (φ (pt x))) :=
        (hφc _ hqc).mono_left (nhdsWithin_mono _ subset_closure)
      rwa [hfix] at h5
    have h2 : Tendsto (fun z : ℂ => pt z) (𝓝[QuantumZipper.H] x) (𝓝[half] (pt x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (OnePoint.continuous_coe.tendsto x |>.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun z hz => hm hz)
    have h3 : Tendsto (fun z => pt (realMobius A B C D z)) (𝓝[QuantumZipper.H] x) (𝓝 (pt x)) := by
      refine (h1.comp h2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz using hval z hz
    exact (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 h3
  have hne : ∀ x : ℂ, x.im = 0 → (𝓝[QuantumZipper.H] x).NeBot := fun x hx => by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [show QuantumZipper.H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im]
    show (0 : ℝ) ≤ x.im
    rw [hx]
  have hB : B = 0 := by
    have := hne 0 rfl
    have hl := lim 0 (pt 0) rfl zero_mem_closure_half h0
    have hid : Tendsto (fun z : ℂ => z) (𝓝[QuantumZipper.H] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h2 : Tendsto (fun z : ℂ => (C * z + D) * realMobius A B C D z) (𝓝[QuantumZipper.H] 0)
        (𝓝 ((C * 0 + D) * 0)) := ((hid.const_mul _).add_const _).mul hl
    have h3 : Tendsto (fun z : ℂ => (A : ℂ) * z + B) (𝓝[QuantumZipper.H] 0) (𝓝 (A * 0 + B)) :=
      (hid.const_mul _).add_const _
    have h4 := tendsto_nhds_unique h2 (h3.congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      unfold realMobius
      rw [mul_div_cancel₀ _ (hden z hz)]))
    simp only [mul_zero, zero_add] at h4
    exact_mod_cast h4.symm
  have hC : C = 0 := by
    by_contra hC
    set u : ℝ → ℂ := fun t => (t : ℂ) * Complex.I with hu
    have hum : ∀ᶠ t in atTop, u t ∈ QuantumZipper.H := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      show 0 < ((t : ℂ) * Complex.I).im
      simpa using ht
    have hucob : Tendsto u atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_abs_atTop_atTop.congr fun y => ?_
      rw [hu]
      simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hupole : Tendsto (fun t => pt (u t)) atTop (𝓝[half] (pole : Sph)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (hum.mono fun t ht => hm ht)
      have h := hucob
      rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h
      exact OnePoint.tendsto_coe_infty.comp h
    have h1 : Tendsto φ (𝓝[half] (pole : Sph)) (𝓝 pole) := by
      have h5 : Tendsto φ (𝓝[half] (pole : Sph)) (𝓝 (φ pole)) :=
        (hφc _ pole_mem_closure_half).mono_left (nhdsWithin_mono _ subset_closure)
      rwa [hp] at h5
    have h3 : Tendsto (fun t => pt (realMobius A B C D (u t))) atTop (𝓝 (pole : Sph)) := by
      refine (h1.comp hupole).congr' ?_
      filter_upwards [hum] with t ht using hval _ ht
    have h4 : Tendsto (fun t => realMobius A B C D (u t)) atTop (𝓝 ((A : ℂ) / C)) := by
      have hinv : Tendsto (fun t => (u t)⁻¹) atTop (𝓝 0) := tendsto_inv₀_cobounded.comp hucob
      have h5 : Tendsto (fun t => (A : ℂ) / (C + D * (u t)⁻¹)) atTop
          (𝓝 ((A : ℂ) / (C + D * 0))) :=
        tendsto_const_nhds.div ((hinv.const_mul _).const_add _) (by simpa using hC)
      rw [mul_zero, add_zero] at h5
      refine h5.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hu0 : u t ≠ 0 := mul_ne_zero (by exact_mod_cast ht.ne') Complex.I_ne_zero
      unfold realMobius
      rw [hB, Complex.ofReal_zero, add_zero,
        show (C : ℂ) * u t + D = (C + D * (u t)⁻¹) * u t by field_simp,
        mul_div_mul_right _ _ hu0]
    have h6 := tendsto_nhds_unique h3 (OnePoint.continuous_coe.continuousAt.tendsto.comp h4)
    exact OnePoint.coe_ne_infty _ h6.symm
  have hD : D ≠ 0 := by
    intro h
    rw [hC, h] at hdet
    simp at hdet
  have hAD : (A : ℂ) / D = 1 := by
    have h2 : φ (pt z2) = pt z1 := hfb.injOn (hφm (hm hz2)) (hm hz1)
      ((hφe (subset_closure (hm hz2))).trans (hz2u.trans hz1u.symm))
    rw [hval z2 hz2] at h2
    have h3 : ((A / D : ℝ) : ℂ) * z2 = z1 := by
      rw [← OnePoint.coe_injective h2]
      unfold realMobius
      rw [hB, hC]
      push_cast
      ring
    have h4 : |A / D| = 1 := by
      have := congrArg norm h3
      rwa [norm_mul, hz1n, hz2n, mul_one, norm_real, Real.norm_eq_abs] at this
    have h5 : 0 < A / D := by
      have h6 := congrArg Complex.im h3
      rw [Complex.im_ofReal_mul] at h6
      exact pos_of_mul_pos_left (h6 ▸ hz1) (le_of_lt hz2)
    rw [abs_of_pos h5] at h4
    exact_mod_cast h4
  have hid : EqOn f g half := by
    rintro q hq
    obtain ⟨z, hz, rfl⟩ := hq
    have h : φ (pt z) = pt z := by
      rw [hval z hz]
      refine congrArg pt ?_
      unfold realMobius
      rw [hB, hC, Complex.ofReal_zero, add_zero, zero_mul, zero_add, mul_div_right_comm, hAD,
        one_mul]
    have h' := hφe (subset_closure (hm hz))
    rwa [Function.comp_apply, h] at h'
  exact hid.of_subset_closure hfe.2 hge.2 subset_closure Subset.rfl

end Lib.N11_4Arw
end IGBlueprint
