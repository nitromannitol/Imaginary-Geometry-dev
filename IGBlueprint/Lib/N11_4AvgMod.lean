import IGBlueprint.Lib.N11_4RgaMod
import IGBlueprint.Lib.N11_4RgaPair
import IGBlueprint.Lib.N11_4RgaKoe
import IGBlueprint.Lib.N11_4RgaZp
import IGBlueprint.Lib.SphereRiemann

/-!
# Node 11.4, the arrival gates: relative distance, crossing, and Koebe bounds

`rel_dist₂`, `rel_height₂`: as in `N11_4RgaMod`, for a bounded set anywhere on the line. `cross`: a connected set of the closed half
plane with points of the line on both sides of `0` meets every closed connected set which joins `0` to `∞`.
`center_bounds₂`: value and derivative of the chart at the centre of a gate, against a base point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N11_4Avg

open IGBlueprint.Lib.N10_7Fin (Zp)
open IGBlueprint.Lib.N9_3Fin (ext)
open IGBlueprint.Lib.N14_1FinTrcFwd (Tfn)
open IGBlueprint.Lib.N14_1FinTrcRom (ratio hit)
open Lib.N11_4Rga Lib.N11_4 Lib.N11_4FrG

variable {Φ : SphereMap} {u : ℂ → ℝ} {E c₀ c₁ : ℝ}

theorem rel_dist₂ (hΦ : Zp Φ) (hu : Tfn u E) (hcc : (c₀ - c₁) ^ 2 = 1) {K T : Set Sph} (hK : IsPreconnected K)
    (hKc : K ⊆ closure half) (hKu : ∀ p ∈ K, ext u (Φ p) = c₀) (hT : IsPreconnected T) (hTc : T ⊆ closure half) (hTp : pole ∈ T)
    (hTu : ∀ p ∈ T, ext u (Φ p) = c₁) {β m : ℂ} (hβ : pt β ∈ K) (hm : pt m ∈ K) (hm0 : 0 < ‖m - β‖)
    {t w : ℂ} (ht : pt t ∈ K) (hw : pt w ∈ T) : relC E * ‖m - β‖ ≤ ‖t - w‖ := by
  have hE := hu.nonneg
  have hd : 0 < ‖w - t‖ := by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_)
    have h1 := hKu _ ht
    rw [← e, hTu _ hw] at h1
    rw [h1, sub_self] at hcc
    norm_num at hcc
  rw [norm_sub_rev t w]
  by_cases hlt : ‖w - t‖ < ‖m - β‖ / 2
  · have htop : ∃ z', pt z' ∈ K ∧ ‖m - β‖ / 2 ≤ ‖z' - t‖ := by
      by_contra! h
      have h1 := h β hβ
      have h2 := h m hm
      have h3 : ‖m - β‖ ≤ ‖m - t‖ + ‖β - t‖ := by
        have := norm_sub_le (m - t) (β - t)
        rwa [sub_sub_sub_cancel_right] at this
      linarith
    obtain ⟨z', hz', h1⟩ := htop
    have h2 := ratio hΦ hu (c := t) (N6_3Fin.closure_half_coe (hKc ht)) hd hlt hcc
      (fun r hr => by
        obtain ⟨v, hv, hvi, hvr⟩ := hit (c := t) hK hKc ht (r := r) (by rw [sub_self, norm_zero]; exact hd.trans hr.1)
          (Or.inr ⟨z', hz', hr.2.trans_le h1⟩)
        exact ⟨v, hKu _ hv, hvi, hvr⟩)
      (fun r hr => by
        obtain ⟨v, hv, hvi, hvr⟩ := hit (c := t) hT hTc hw (r := r) hr.1 (Or.inl hTp)
        exact ⟨v, hTu _ hv, hvi, hvr⟩)
    have h3 := from_log hd (by linarith) h2
    unfold relC
    linarith
  · have h1 := mul_le_mul_of_nonneg_right (relC_le hE) hm0.le
    linarith [not_lt.1 hlt]

theorem rel_height₂ (hΦ : Zp Φ) (hu : Tfn u E) (hcc : (c₀ - c₁) ^ 2 = 1) {B : Set Sph} (hB : IsPreconnected B)
    (hBc : B ⊆ closure half) (hBu : ∀ p ∈ B, ext u (Φ p) = c₀) {z z' : ℂ} (hz : 0 < z.im) (hzB : pt z ∈ B) (hz' : pt z' ∈ B)
    {R : ℝ} (hR : 0 < R) (hRz : R ≤ ‖z' - z‖) (hl : ∀ x : ℝ, ext u (Φ (realPt x)) = c₁) : relC E * R ≤ z.im := by
  have hE := hu.nonneg
  have hpos := Real.exp_pos (-(2 * π * E))
  by_cases hlt : z.im < R
  · have h2 := ratio hΦ hu (c := z) hz.le hz hlt hcc
      (fun r hr => by
        obtain ⟨v, hv, hvi, hvr⟩ := hit (c := z) hB hBc hzB (r := r) (by rw [sub_self, norm_zero]; exact hz.trans hr.1)
          (Or.inr ⟨z', hz', hr.2.trans_le hRz⟩)
        exact ⟨v, hBu _ hv, hvi, hvr⟩)
      (fun r hr => by
        have hr0 : 0 < r := hz.trans hr.1
        have hsq : 0 ≤ r ^ 2 - z.im ^ 2 := by nlinarith [hr.1]
        have hn : ‖((z.re + Real.sqrt (r ^ 2 - z.im ^ 2) : ℝ) : ℂ) - z‖ = r := by
          rw [Complex.norm_def, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
          have := Real.mul_self_sqrt hsq
          rw [show (z.re + Real.sqrt (r ^ 2 - z.im ^ 2) - z.re) * (z.re + Real.sqrt (r ^ 2 - z.im ^ 2) - z.re) +
            (0 - z.im) * (0 - z.im) = r ^ 2 by nlinarith]
          exact Real.sqrt_sq hr0.le
        exact ⟨_, hl _, by simp, hn⟩)
    have h3 := from_log hz hR h2
    have h4 := mul_pos hpos hR
    unfold relC
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_right (relC_le hE) hR.le
    linarith [not_lt.1 hlt]

/-- **Crossing.** -/
theorem cross {Z : Set ℂ} (hZ : IsCompact Z) (hZc : IsPreconnected Z) (hZi : ∀ z ∈ Z, 0 ≤ z.im) {x y : ℝ} (hx : (x : ℂ) ∈ Z)
    (hy : (y : ℂ) ∈ Z) (hx0 : x < 0) (hy0 : 0 < y) {T : Set Sph} (hT : IsClosed T) (hTc : IsPreconnected T) (hTp : pole ∈ T)
    (hT0 : pt 0 ∈ T) (hTh : T ⊆ closure half) : ∃ z ∈ Z, pt z ∈ T := by
  by_contra hno
  push Not at hno
  set s := SphereRiemann.shiftH (-(y : ℂ)) with hs
  have hsp : ∀ z : ℂ, s (pt z) = pt (z + -(y : ℂ)) := fun z => rfl
  have hcl : ∀ z : ℂ, 0 ≤ z.im → pt (z + -(y : ℂ)) ∈ closure half := fun z hz => mem_cl (by simpa using hz)
  have hsh : s '' T ⊆ closure half := by
    rintro _ ⟨p, hp, rfl⟩
    induction p using OnePoint.rec with
    | infty => exact N17_2Chart.pole_mem
    | coe z => exact hcl z (im_cl (hTh hp))
  obtain ⟨L, hL, hLd, ⟨r, hr0, hr1, hr⟩, -⟩ := exists_dsk (T := s '' (pt '' Z)) (W := s '' T)
    ((hZ.image OnePoint.continuous_coe).image s.continuous)
    ((hZc.image _ OnePoint.continuous_coe.continuousOn).image _ s.continuous.continuousOn)
    ⟨_, ⟨y, hy, rfl⟩, by rw [hsp, add_neg_cancel]⟩
    (by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact hcl z (hZi z hz))
    (by rintro ⟨_, ⟨z, hz, rfl⟩, e⟩; exact OnePoint.coe_ne_infty _ e)
    (s.isClosedMap _ hT) (hTc.image _ s.continuous.continuousOn) ⟨pole, hTp, rfl⟩ hsh ⟨_, pt 0, hT0, hsp 0⟩
    ((disjoint_image_iff s.injective).2 (disjoint_left.2 (by rintro _ ⟨z, hz, rfl⟩ h; exact hno z hz h)))
  obtain ⟨w, hw0, hwr, e⟩ := hr _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hw1 : ‖w‖ < 1 := hwr.trans_lt hr1
  have e1 : L w = ((x - y : ℝ) : ℂ) := by
    have := OnePoint.coe_injective (show pt (L w) = pt ((x : ℂ) + -(y : ℂ)) from e)
    rw [this]; push_cast; ring
  have hwi : w.im = 0 := by
    refine le_antisymm (not_lt.1 fun k => ?_) hw0
    have := (hL.up w (mem_ball_zero_iff.2 hw1)).2 k
    rw [e1, ofReal_im] at this
    exact lt_irrefl _ this
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w ∈ ball (0 : ℂ) 1 := fun t ht => by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hw1
  have hc : ContinuousOn (fun t : ℝ => (L ((t : ℂ) * w)).re) (Icc 0 1) :=
    continuous_re.comp_continuousOn (hL.diff.continuousOn.comp (by fun_prop) hseg)
  obtain ⟨t, ht, e2⟩ := intermediate_value_Icc' zero_le_one hc (show -y ∈ Icc _ _ from ⟨by
    show (L (((1 : ℝ) : ℂ) * w)).re ≤ -y
    rw [ofReal_one, one_mul, e1, ofReal_re]; linarith, by
    show -y ≤ (L (((0 : ℝ) : ℂ) * w)).re
    rw [ofReal_zero, zero_mul, hL.zero]; simp; linarith⟩)
  have h3 : (L ((t : ℂ) * w)).im = 0 := hL.lin (hseg t ht) (by rw [im_ofReal_mul, hwi, mul_zero])
  have h4 : L ((t : ℂ) * w) = -(y : ℂ) := Complex.ext (by rw [neg_re, ofReal_re]; exact e2) (by rw [h3]; simp)
  exact disjoint_left.1 hLd (show pt (-(y : ℂ)) ∈ s '' T from ⟨pt 0, hT0, by rw [hsp, zero_add]⟩) ⟨_, hseg t ht, congrArg pt h4⟩

/-- The derivative and the size of the chart at a centre, against the point `z`. -/
theorem center_bounds₂ {K l β σ : ℝ} (hl : 0 < l) (hσ : 0 < σ) {d : ChordData} (hd : d.good) {P z q : ℂ} (hz : 0 < z.im)
    (hv : d.f (pt z) = pt P) (hb : pt '' ball P σ ⊆ d.f '' half) (hzl : ‖z - β‖ ≤ l) (hq : 0 < q.im)
    (hK : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g {z : ℂ | 0 < z.im} → InjOn g {z : ℂ | 0 < z.im} → (∀ z : ℂ, 0 < z.im → g z ≠ 0) →
      (‖g q‖ ≤ K * ‖g ((l : ℂ)⁻¹ * (z - β))‖ ∧ ‖deriv g ((l : ℂ)⁻¹ * (z - β))‖ ≤ K * ‖deriv g q‖) ∧
        ‖g ((l : ℂ)⁻¹ * (z - β))‖ ≤ K * ‖g q‖) :
    ‖localCoord d.f (β + l * q)‖ ≤ K * ‖P‖ ∧ ‖P‖ ≤ K * ‖localCoord d.f (β + l * q)‖ ∧
      σ / 2 ≤ K * (‖deriv (localCoord d.f) (β + l * q)‖ * l) := by
  obtain ⟨hf1, hf2, hf3⟩ := good_conf hd
  have hlc : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  have him : ∀ w : ℂ, 0 < ((β : ℂ) + (l : ℂ) * w).im ↔ 0 < w.im := fun w => by
    rw [add_im, ofReal_im, zero_add, im_ofReal_mul]; exact mul_pos_iff_of_pos_left hl
  have hback : ∀ v : ℂ, (β : ℂ) + (l : ℂ) * ((l : ℂ)⁻¹ * (v - β)) = v := fun v => by
    rw [mul_inv_cancel_left₀ hlc, add_sub_cancel]
  set g : ℂ → ℂ := fun w => localCoord d.f (β + l * w) with hg
  have hgd : ∀ w : ℂ, 0 < w.im → HasDerivAt g (deriv (localCoord d.f) (β + l * w) * l) w := fun w hw => by
    have h1 := (hf1.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds ((him w).2 hw))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => (β : ℂ) + (l : ℂ) * w) (l : ℂ) w := by
      simpa using ((hasDerivAt_id w).const_mul (l : ℂ)).const_add (β : ℂ)
    exact h1.comp w h2
  have hgD : DifferentiableOn ℂ g {z : ℂ | 0 < z.im} := fun w hw => (hgd w hw).differentiableAt.differentiableWithinAt
  have hgi : InjOn g {z : ℂ | 0 < z.im} := fun v hv w hw e =>
    mul_left_cancel₀ hlc (add_left_cancel (hf2 ((him v).2 hv) ((him w).2 hw) e))
  have hg0 : ∀ w : ℂ, 0 < w.im → g w ≠ 0 := fun w hw => hf3 _ ((him w).2 hw)
  obtain ⟨⟨k1, k2⟩, k3⟩ := hK g hgD hgi hg0
  have hz' : 0 < ((l : ℂ)⁻¹ * (z - β)).im := by rw [← him, hback]; exact hz
  have hgz : g ((l : ℂ)⁻¹ * (z - β)) = P := by
    show value (d.f (pt (β + l * ((l : ℂ)⁻¹ * (z - β))))) = P
    rw [hback, hv]
    rfl
  rw [hgz] at k1 k3
  have hsub : ball (g ((l : ℂ)⁻¹ * (z - β))) σ ⊆ g '' {z : ℂ | 0 < z.im} := by
    rw [hgz]
    intro y hy
    obtain ⟨p, ⟨w, hw, rfl⟩, e⟩ := hb ⟨y, hy, rfl⟩
    refine ⟨(l : ℂ)⁻¹ * (w - β), ?_, ?_⟩
    · show 0 < ((l : ℂ)⁻¹ * (w - β)).im
      rw [← him, hback]
      exact hw
    · show value (d.f (pt (β + l * ((l : ℂ)⁻¹ * (w - β))))) = y
      rw [hback, e]
      rfl
  have h4 := QuantumZipper.CA.Koebe.radius_le_of_ball_subset_image_halfPlane hgD hgi hz' hσ hsub
  have h5 : ((l : ℂ)⁻¹ * (z - β)).im ≤ 1 := by
    refine (le_abs_self _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hl.le, inv_mul_le_iff₀ hl, mul_one]
    exact hzl
  refine ⟨k1, k3, ?_⟩
  have h6 : ‖deriv g q‖ = ‖deriv (localCoord d.f) (β + l * q)‖ * l := by
    rw [(hgd q hq).deriv, norm_mul, norm_real, Real.norm_of_nonneg hl.le]
  rw [← h6]
  have h7 : 2 * ((l : ℂ)⁻¹ * (z - β)).im * ‖deriv g ((l : ℂ)⁻¹ * (z - β))‖ ≤ 2 * 1 * ‖deriv g ((l : ℂ)⁻¹ * (z - β))‖ := by gcongr
  linarith

end IGBlueprint.Lib.N11_4Avg
