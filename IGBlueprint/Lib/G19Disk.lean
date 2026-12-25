import IGBlueprint.S30AccessData
import IGBlueprint.Lib.N36_3Change
import IGBlueprint.Lib.G19Offset
import IGBlueprint.Lib.G19Mean

/-! Imaginary Geometry IV, node G19, bounded components: the chart of the access statement for a
component which is a conformal image of the half plane is a chart of the disc, without holes, and it
extends to the closed half plane. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.G19

set_option quotPrecheck false in
local notation "U" => {z : ℂ | 0 < z.im}

/-- The plane reading of an extended uniformization of a bounded domain. -/
theorem plane_chart {F : SphereMap} {O A : Set ℂ} {R : ℝ} (hO : IsOpen O)
    (hE : Extended F (pt '' O) (pt '' A)) (hA : A ⊆ closedBall 0 R) :
    DifferentiableOn ℂ (localCoord F) O ∧ BijOn (localCoord F) O A ∧
      ContinuousOn (localCoord F) (closure O) := by
  obtain ⟨⟨-, -, hbij, -, hdiff⟩, hFc⟩ := hE
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hin : ∀ z ∈ O, ∃ w ∈ A, F (pt z) = pt w := fun z hz => by
    obtain ⟨w, hw, he⟩ := hbij.mapsTo (mem_image_of_mem pt hz)
    exact ⟨w, hw, he.symm⟩
  have hval : ∀ z w, F (pt z) = pt w → localCoord F z = w := fun z w h => by
    show value (F (pt z)) = w
    rw [h]
    rfl
  refine ⟨fun z hz => ?_, ⟨fun z hz => ?_, fun z1 h1 z2 h2 h => ?_, fun w hw => ?_⟩, ?_⟩
  · obtain ⟨w, -, he⟩ := hin z hz
    refine (hdiff z (mem_image_of_mem pt hz) ?_).differentiableWithinAt
    rw [he]
    exact OnePoint.coe_ne_infty w
  · obtain ⟨w, hw, he⟩ := hin z hz
    rw [hval z w he]
    exact hw
  · obtain ⟨w1, -, e1⟩ := hin z1 h1
    obtain ⟨w2, -, e2⟩ := hin z2 h2
    rw [hval z1 w1 e1, hval z2 w2 e2] at h
    have := hbij.injOn (mem_image_of_mem pt h1) (mem_image_of_mem pt h2)
      (by rw [e1, e2, h])
    exact OnePoint.coe_injective this
  · obtain ⟨p, ⟨z, hz, rfl⟩, he⟩ := hbij.surjOn (mem_image_of_mem pt hw)
    exact ⟨z, hz, hval z w he⟩
  · have hm : MapsTo pt (closure O) (closure (pt '' O)) := fun z hz =>
      image_closure_subset_closure_image hpt (mem_image_of_mem pt hz)
    have hcpt : IsClosed (pt '' closedBall (0:ℂ) R) :=
      ((isCompact_closedBall _ _).image hpt).isClosed
    have hF : F '' closure (pt '' O) ⊆ pt '' closedBall (0:ℂ) R := by
      refine hFc.image_closure.trans (closure_minimal ?_ hcpt)
      rw [hbij.image_eq]
      exact image_mono hA
    intro z hz
    obtain ⟨w, -, he⟩ := hF (mem_image_of_mem F (hm hz))
    have hv : ContinuousAt value (F (pt z)) := by
      rw [← he]
      show ContinuousAt value ((w : ℂ) : Sph)
      rw [OnePoint.continuousAt_coe]
      exact continuousAt_id
    have h1 : ContinuousWithinAt (fun y => F (pt y)) (closure O) z :=
      (hFc (pt z) (hm hz)).comp hpt.continuousWithinAt hm
    exact hv.comp_continuousWithinAt (f := fun y => F (pt y)) h1

/-- A circular domain which is a conformal image of the half plane is the unit disc. -/
theorem no_holes {O : Set ℂ} (hO : circularDomain O) (hOo : IsOpen O) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ U) (hb : BijOn φ U O) : O = IGBlueprint.D := by
  obtain ⟨l, a, r, h⟩ := hO
  dsimp only at h
  obtain ⟨h1, h2, h3⟩ := h
  have hl : IsEmpty (Fin l) := by
    refine ⟨fun i => ?_⟩
    have hRc : IsClosed (⋃ j ∈ {j | j ≠ i}, closedBall (a j) (r j)) :=
      (toFinite _).isClosed_biUnion fun j _ => isClosed_closedBall
    have hsub : closedBall (a i) (r i) ⊆
        IGBlueprint.D \ ⋃ j ∈ {j | j ≠ i}, closedBall (a j) (r j) := by
      intro w hw
      refine ⟨(h1 i).2 hw, fun h => ?_⟩
      obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (h2 j i hj) hwj hw
    have hDo : IsOpen IGBlueprint.D := isOpen_ball
    obtain ⟨δ, hδ, hth⟩ :=
      (isCompact_closedBall (a i) (r i)).exists_cthickening_subset_open (hDo.sdiff hRc) hsub
    rw [cthickening_closedBall hδ.le (h1 i).1.le] at hth
    have hρ : 0 < δ + r i := by linarith [(h1 i).1]
    have hcirc : sphere (a i) (δ + r i) ⊆ O := by
      intro w hw
      have hwt := hth (sphere_subset_closedBall hw)
      rw [h3]
      refine ⟨hwt.1, fun h => ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      by_cases hji : j = i
      · rw [hji, mem_closedBall] at hj
        rw [mem_sphere] at hw
        linarith
      · exact hwt.2 (mem_iUnion₂.2 ⟨j, hji, hj⟩)
    have ha0 : a i ∉ O := fun h => by
      rw [h3] at h
      exact h.2 (mem_iUnion.2 ⟨i, mem_closedBall_self (h1 i).1.le⟩)
    have hUo : IsOpen U := isOpen_upper
    have hGd : DifferentiableOn ℂ (fun w => φ w - a i) U := hφ.sub_const _
    have hG0 : ∀ w ∈ U, φ w - a i ≠ 0 := fun w hw h =>
      ha0 (sub_eq_zero.1 h ▸ hb.mapsTo hw)
    obtain ⟨g, hgc, hge⟩ := exists_log hUo convex_upper ⟨I, by simp⟩ hGd.continuousOn hG0
    have hgd := (log_diff hgc hGd hge).1
    obtain ⟨hinv, hhinv⟩ : ∃ h : ℂ → ℂ,
        h = (QuantumZipper.CA.univalentOPH hUo hφ hb.injOn).symm := ⟨_, rfl⟩
    have hinvd : DifferentiableOn ℂ hinv O := by
      rw [← hb.image_eq, hhinv]
      exact QuantumZipper.CA.differentiableOn_univalentOPH_symm hUo hφ hb.injOn
    have hinvm : ∀ y ∈ O, hinv y ∈ U ∧ φ (hinv y) = y := by
      intro y hy
      rw [← hb.image_eq] at hy
      refine ⟨?_, hhinv ▸ QuantumZipper.CA.univalentOPH_apply_symm_apply hUo hφ hb.injOn hy⟩
      obtain ⟨x, hx, rfl⟩ := hy
      rw [hhinv, QuantumZipper.CA.univalentOPH_symm_apply_apply hUo hφ hb.injOn hx]
      exact hx
    have hder : ∀ y ∈ O, HasDerivAt (fun y => g (hinv y)) (y - a i)⁻¹ y := by
      intro y hy
      have hd : DifferentiableAt ℂ (fun y => g (hinv y)) y :=
        (hgd.differentiableAt (hUo.mem_nhds (hinvm y hy).1)).comp y
          (hinvd.differentiableAt (hOo.mem_nhds hy))
      have h4 := hd.hasDerivAt.cexp
      have h5 : HasDerivAt (fun y => exp (g (hinv y))) 1 y := by
        refine ((hasDerivAt_id y).sub_const (a i)).congr_of_eventuallyEq ?_
        filter_upwards [hOo.mem_nhds hy] with v hv
        rw [hge _ (hinvm v hv).1, (hinvm v hv).2]
        rfl
      have h6 := h4.unique h5
      rw [hge _ (hinvm y hy).1, (hinvm y hy).2] at h6
      have h7 : deriv (fun y => g (hinv y)) y = (y - a i)⁻¹ :=
        (eq_inv_of_mul_eq_one_right h6)
      exact h7 ▸ hd.hasDerivAt
    have hz : (∮ z in C(a i, δ + r i), (z - a i)⁻¹) = 0 :=
      circleIntegral.integral_eq_zero_of_hasDerivWithinAt hρ.le
        fun y hy => (hder y (hcirc hy)).hasDerivWithinAt
    rw [circleIntegral.integral_sub_center_inv _ hρ.ne'] at hz
    exact two_pi_I_ne_zero hz
  rw [h3, iUnion_of_empty, diff_empty]

/-- A conformal map of the half plane onto the disc extends to the closed half plane, injectively,
with the real line going into the circle. -/
theorem disk_ext {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ U) (hb : BijOn φ U IGBlueprint.D) :
    ∃ φb : ℂ → ℂ, EqOn φb φ U ∧ ContinuousOn φb {z | 0 ≤ z.im} ∧ InjOn φb {z | 0 ≤ z.im} ∧
      (∀ x : ℝ, ‖φb x‖ = 1) ∧ (∀ z : ℂ, 0 ≤ z.im → ‖φb z‖ ≤ 1) := by
  have hden : ∀ w : ℂ, 0 ≤ w.im → w + I ≠ 0 := by
    intro w hw h
    have h' := congrArg Complex.im h
    simp at h'
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℂ → ℂ, c = fun w => (w - I) / (w + I) := ⟨_, rfl⟩
  obtain ⟨ci, hci⟩ : ∃ ci : ℂ → ℂ, ci = fun y => I * (1 + y) / (1 - y) := ⟨_, rfl⟩
  have hsq : ∀ w : ℂ, 0 ≤ w.im → ‖c w‖ ^ 2 * ‖w + I‖ ^ 2 = ‖w - I‖ ^ 2 := by
    intro w hw
    rw [hc]
    show ‖(w - I) / (w + I)‖ ^ 2 * ‖w + I‖ ^ 2 = ‖w - I‖ ^ 2
    rw [norm_div, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.2 (hden w hw)))]
  have hns : ∀ w : ℂ, ‖w + I‖ ^ 2 - ‖w - I‖ ^ 2 = 4 * w.im := by
    intro w
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp
    ring
  have hcle : ∀ w : ℂ, 0 ≤ w.im → ‖c w‖ ≤ 1 := by
    intro w hw
    have hp : 0 < ‖w + I‖ ^ 2 := pow_pos (norm_pos_iff.2 (hden w hw)) 2
    have h1 : ‖c w‖ ^ 2 ≤ 1 := by
      by_contra h
      push Not at h
      have := mul_lt_mul_of_pos_right h hp
      rw [one_mul, hsq w hw] at this
      linarith [hns w]
    nlinarith [norm_nonneg (c w)]
  have hclt : ∀ w ∈ U, ‖c w‖ < 1 := by
    intro w hw
    have hw' : 0 < w.im := hw
    refine (hcle w hw'.le).lt_of_ne fun h => ?_
    have h1 := hsq w hw'.le
    rw [h, one_pow, one_mul] at h1
    linarith [hns w]
  have hc1 : ∀ x : ℝ, ‖c x‖ = 1 := by
    intro x
    have h0 : (0:ℝ) ≤ (x:ℂ).im := by simp
    have h1 := hsq x h0
    have h2 := hns x
    rw [ofReal_im, mul_zero, sub_eq_zero] at h2
    rw [← h2] at h1
    have hp : 0 < ‖(x:ℂ) + I‖ ^ 2 := pow_pos (norm_pos_iff.2 (hden x h0)) 2
    have h3 : ‖c x‖ ^ 2 = 1 := by
      exact mul_right_cancel₀ hp.ne' (h1.trans (one_mul _).symm)
    nlinarith [norm_nonneg (c x)]
  have hcic : ∀ w : ℂ, 0 ≤ w.im → ci (c w) = w := by
    intro w hw
    have h2 := hden w hw
    have e1 : 1 + c w = 2 * w / (w + I) := by
      rw [hc, eq_div_iff h2, add_mul, div_mul_cancel₀ _ h2]
      ring
    have e2 : 1 - c w = 2 * I / (w + I) := by
      rw [hc, eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
      ring
    rw [hci]
    show I * (1 + c w) / (1 - c w) = w
    rw [e1, e2, div_eq_iff (div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) h2)]
    ring
  have h1y : ∀ y ∈ IGBlueprint.D, 1 - y ≠ 0 := by
    intro y hy h
    rw [sub_eq_zero] at h
    have := Lib.N36_3.mem_D_iff.1 hy
    rw [← h, norm_one] at this
    exact lt_irrefl _ this
  have hciU : ∀ y ∈ IGBlueprint.D, ci y ∈ U := by
    intro y hy
    show 0 < (ci y).im
    have hn : 0 < normSq (1 - y) := normSq_pos.2 (h1y y hy)
    have ha : normSq y < 1 := by
      rw [← Complex.sq_norm]
      nlinarith [norm_nonneg y, Lib.N36_3.mem_D_iff.1 hy]
    rw [normSq_apply] at ha
    rw [hci]
    show 0 < (I * (1 + y) / (1 - y)).im
    rw [div_im, ← sub_div]
    refine div_pos ?_ hn
    simp
    nlinarith
  have hcci : ∀ y ∈ IGBlueprint.D, c (ci y) = y := by
    intro y hy
    have h2 := h1y y hy
    have e1 : ci y + I = 2 * I / (1 - y) := by
      rw [hci, eq_div_iff h2, add_mul, div_mul_cancel₀ _ h2]
      ring
    have e2 : ci y - I = 2 * I * y / (1 - y) := by
      rw [hci, eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
      ring
    rw [hc]
    show (ci y - I) / (ci y + I) = y
    rw [e1, e2, div_eq_iff (div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) h2)]
    ring
  have hcD : ∀ w ∈ U, c w ∈ IGBlueprint.D := fun w hw => Lib.N36_3.mem_D_iff.2 (hclt w hw)
  have hUim : ∀ w ∈ U, 0 ≤ w.im := fun w hw => le_of_lt (show 0 < w.im from hw)
  obtain ⟨N, hN⟩ : ∃ N : ℂ → ℂ, N = fun y => φ (ci y) := ⟨_, rfl⟩
  have hNd : DifferentiableOn ℂ N IGBlueprint.D := by
    intro y hy
    have hcid : DifferentiableAt ℂ ci y := by
      rw [hci]
      exact (DifferentiableAt.const_mul (differentiableAt_id.const_add 1) I).div
        (differentiableAt_id.const_sub 1) (h1y y hy)
    have hUo : IsOpen U := isOpen_upper
    rw [hN]
    exact ((hφ.differentiableAt (hUo.mem_nhds (hciU y hy))).comp y hcid).differentiableWithinAt
  have hNb : BijOn N IGBlueprint.D IGBlueprint.D := by
    rw [hN]
    refine ⟨fun y hy => hb.mapsTo (hciU y hy), fun y hy y' hy' h => ?_, fun v hv => ?_⟩
    · have := hb.injOn (hciU y hy) (hciU y' hy') h
      rw [← hcci y hy, ← hcci y' hy', this]
    · obtain ⟨w, hw, he⟩ := hb.surjOn hv
      refine ⟨c w, hcD w hw, ?_⟩
      show φ (ci (c w)) = v
      rw [hcic w (hUim w hw), he]
  have h0D : (0:ℂ) ∈ IGBlueprint.D := Lib.N36_3.mem_D_iff.2 (by simp)
  obtain ⟨a, ha, hNa⟩ := hNb.surjOn h0D
  obtain ⟨l, hl, hNe⟩ := Lib.N36_3.disk_automorphism hNd hNb ha hNa
  have ha1 := Lib.N36_3.mem_D_iff.1 ha
  have hdd : ∀ z : ℂ, 0 ≤ z.im → 1 - (starRingEnd ℂ) a * c z ≠ 0 := fun z hz =>
    Lib.N36_3.diskMob_den ha1 (hcle z hz)
  have hl0 : l ≠ 0 := by
    intro h
    rw [h, norm_zero] at hl
    exact zero_ne_one hl
  have hbd : ∀ x : ℝ, ‖l * Lib.N36_3.diskMob a (c x)‖ = 1 := by
    intro x
    have hy := hc1 x
    have hyy : c x * (starRingEnd ℂ) (c x) = 1 := by
      rw [mul_conj, ← Complex.sq_norm, hy]
      norm_num
    have e : 1 - (starRingEnd ℂ) a * c x = c x * (starRingEnd ℂ) (c x - a) := by
      rw [map_sub, mul_sub, hyy]
      ring
    have hne : c x - a ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rw [h] at hy
      linarith
    rw [norm_mul, hl, one_mul, Lib.N36_3.diskMob, norm_div, e, norm_mul, hy, one_mul,
      RCLike.norm_conj, div_self (norm_ne_zero_iff.2 hne)]
  refine ⟨fun w => l * Lib.N36_3.diskMob a (c w), fun w hw => ?_, ?_, ?_, hbd, ?_⟩
  · show l * Lib.N36_3.diskMob a (c w) = φ w
    rw [← hNe _ (hcD w hw), hN]
    show φ (ci (c w)) = φ w
    rw [hcic w (hUim w hw)]
  · intro z hz
    have hcc : ContinuousAt c z := by
      rw [hc]
      exact (continuousAt_id.sub continuousAt_const).div
        (continuousAt_id.add continuousAt_const) (hden z hz)
    unfold Lib.N36_3.diskMob
    exact (continuousAt_const.mul ((hcc.sub continuousAt_const).div
      (continuousAt_const.sub (continuousAt_const.mul hcc)) (hdd z hz))).continuousWithinAt
  · intro z hz z' hz' h
    have h' := mul_left_cancel₀ hl0 h
    unfold Lib.N36_3.diskMob at h'
    rw [div_eq_div_iff (hdd z hz) (hdd z' hz')] at h'
    have h2 : (c z - c z') * (1 - a * (starRingEnd ℂ) a) = 0 := by
      linear_combination h'
    have h3 : 1 - a * (starRingEnd ℂ) a ≠ 0 := by
      rw [mul_conj, ← Complex.sq_norm, sub_ne_zero]
      intro h4
      have h5 : (1:ℝ) = ‖a‖ ^ 2 := by exact_mod_cast h4
      nlinarith [norm_nonneg a]
    have h4 : c z = c z' := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right h3)
    rw [← hcic z hz, ← hcic z' hz', h4]
  · intro z hz
    rcases (show 0 ≤ z.im from hz).lt_or_eq with h | h
    · show ‖l * Lib.N36_3.diskMob a (c z)‖ ≤ 1
      rw [norm_mul, hl, one_mul]
      exact (Lib.N36_3.diskMob_norm_lt ha1 (hclt z h)).le
    · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h])
      rw [e]
      exact (hbd z.re).le

end IGBlueprint.Lib.G19
