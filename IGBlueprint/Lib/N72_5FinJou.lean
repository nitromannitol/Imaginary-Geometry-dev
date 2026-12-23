import IGBlueprint.Lib.N72_5FinWrd
import IGBlueprint.Lib.N9_4FinMob
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N5_3FinDisk
import IGBlueprint.Lib.N59_2FinCurve

/-!
# Node 72.5, the walks: the half-plane and the closed half disc

`kE` is `ζ ↦ ζ/(1+ζ²)` from the closed upper half disc onto the closed half-plane (`i` goes to `∞`), `mE` is its inverse.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical ComplexConjugate

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest

attribute [-instance] curveTopology

/-- The map onto the closed half-plane. -/
def kE (ζ : ℂ) : Sph := if ζ = Complex.I then pole else pt (sE ζ)

theorem sE_eq (ζ : ℂ) : sE ζ = ζ / (1 + ζ ^ 2) := by
  show ((1 : ℝ) : ℂ) * ζ / (1 - 2 * ((0 : ℝ) : ℂ) * ζ + ζ ^ 2) = _
  push_cast; congr 1 <;> ring

theorem den_zero {ζ : ℂ} (h : 0 ≤ ζ.im) : 1 + ζ ^ 2 = 0 ↔ ζ = Complex.I := by
  constructor
  · intro h1
    have h2 : (ζ - Complex.I) * (ζ + Complex.I) = 0 := by linear_combination h1 - Complex.I_sq
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact sub_eq_zero.1 h3
    · have h4 : ζ.im = -1 := by rw [eq_neg_of_add_eq_zero_left h3]; simp
      linarith
  · rintro rfl; rw [Complex.I_sq]; ring

theorem kE_ne {ζ : ℂ} (h : 0 ≤ ζ.im) (h0 : ζ ≠ 0) : kE ζ = exchange (pt (-((1 + ζ ^ 2) / ζ))) := by
  unfold kE
  split_ifs with h1
  · rw [(den_zero h).2 h1, zero_div, neg_zero, N59_2Fin.exchange_zero]
  · have h2 : 1 + ζ ^ 2 ≠ 0 := fun h3 => h1 ((den_zero h).1 h3)
    rw [N59_2Fin.exchange_of_ne (neg_ne_zero.2 (div_ne_zero h2 h0)), inv_neg, neg_neg, inv_div, sE_eq]

theorem kE_cont : ContinuousOn kE (cdisk 1) := by
  intro ζ hζ
  by_cases h0 : ζ = 0
  · have h1 : ContinuousAt (fun z => pt (sE z)) ζ := by
      refine OnePoint.continuous_coe.continuousAt.comp ?_
      exact (sym_sE.diff.differentiableAt (isOpen_ball.mem_nhds (by rw [h0]; simp))).continuousAt
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [isOpen_ne.mem_nhds (show ζ ≠ Complex.I by rw [h0]; exact Complex.I_ne_zero.symm)] with z hz
    exact (ite_eq_right hz).symm
  · have h1 : ContinuousAt (fun z : ℂ => exchange (pt (-((1 + z ^ 2) / z)))) ζ := by
      refine N17_2Rev.continuous_exchange.continuousAt.comp (OnePoint.continuous_coe.continuousAt.comp ?_)
      exact ((continuousAt_const.add (continuousAt_id.pow 2)).div continuousAt_id h0).neg
    refine h1.continuousWithinAt.congr_of_eventuallyEq ?_ (kE_ne hζ.1 h0)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)] with z hz hz0
    exact kE_ne hz.1 hz0

theorem sE_im (z : ℂ) : (sE z).im = 1 / Complex.normSq (1 + z ^ 2) * (1 - ‖z‖ ^ 2) * z.im := by
  have h := N72_2Fin.Leg.slM_im (c := 1) (s := 0) z
  have e : N72_2Fin.Leg.slD 0 z = 1 + z ^ 2 := by unfold N72_2Fin.Leg.slD; push_cast; ring
  rw [e] at h
  rw [show sE z = N72_2Fin.Leg.slM 1 0 z from rfl, h, ← Complex.normSq_eq_norm_sq, show Complex.normSq z = z.re ^ 2 + z.im ^ 2 by rw [Complex.normSq_apply]; ring]

theorem kE_maps : MapsTo kE (cdisk 1) (closure half) := fun ζ hζ => by
  unfold kE
  split_ifs with h
  · exact N17_2Chart.pole_mem
  · refine N4_5.pt_mem_closure_half ?_
    rw [sE_im]
    have h1 : 0 ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [hζ.2, norm_nonneg ζ]
    have h2 := hζ.1
    have h3 := Complex.normSq_nonneg (1 + ζ ^ 2)
    positivity

theorem kE_inj : InjOn kE (cdisk 1) := by
  intro z hz z' hz' h
  unfold kE at h
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · exact (OnePoint.coe_ne_infty _ h.symm).elim
  · exact (OnePoint.coe_ne_infty _ h).elim
  · have h3 := OnePoint.coe_injective h
    have d1 : 1 + z ^ 2 ≠ 0 := fun h => h1 ((den_zero hz.1).1 h)
    have d2 : 1 + z' ^ 2 ≠ 0 := fun h => h2 ((den_zero hz'.1).1 h)
    rw [sE_eq, sE_eq, div_eq_div_iff d1 d2] at h3
    have h4 : (z - z') * (1 - z * z') = 0 := by linear_combination h3
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact sub_eq_zero.1 h5
    · have h6 : z * z' = 1 := (sub_eq_zero.1 h5).symm
      have h7 : ‖z‖ * ‖z'‖ = 1 := by rw [← norm_mul, h6, norm_one]
      have h8 := hz.2
      have h9 := hz'.2
      have n1 : ‖z‖ = 1 := by nlinarith [norm_nonneg z, norm_nonneg z']
      have n2 : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, n1]; norm_num
      have h10 : z' = conj z := by
        have h11 : z * conj z = 1 := by rw [Complex.mul_conj, n2]; norm_num
        exact mul_left_cancel₀ (fun h => by rw [h, zero_mul] at h6; exact zero_ne_one h6) (h6.trans h11.symm)
      have h12 : z'.im = -z.im := by rw [h10]; simp
      have h13 : z.im = 0 := le_antisymm (by linarith [hz'.1]) hz.1
      rw [h10]; exact (Complex.conj_eq_iff_im.2 h13).symm

theorem kE_surj : SurjOn kE (cdisk 1) (closure half) := by
  intro w hw
  rcases N5_3Fin.closed_half_cases hw with rfl | ⟨v, hv, rfl⟩
  · exact ⟨Complex.I, ⟨by simp, by simp⟩, ite_eq_left rfl⟩
  by_cases h0 : v = 0
  · refine ⟨0, ⟨le_rfl, by simp⟩, ?_⟩
    unfold kE
    rw [ite_eq_right Complex.I_ne_zero.symm, h0, sE_eq, zero_div]
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * v ^ 2) (n := 2) (by norm_num)
  have key : ∀ d : ℂ, d ^ 2 = 1 - 4 * v ^ 2 → ((1 + d) / (2 * v)) * ((1 - d) / (2 * v)) = 1 ∧
      v * (1 + ((1 + d) / (2 * v)) ^ 2) = (1 + d) / (2 * v) := fun d hd => by
    constructor
    · field_simp; linear_combination -hd
    · field_simp; linear_combination hd
  -- a root of norm at most one
  obtain ⟨z, hz1, z', hz', hz⟩ : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∃ z', z * z' = 1 ∧ v * (1 + z ^ 2) = z := by
    obtain ⟨a1, a2⟩ := key d hd
    obtain ⟨b1, b2⟩ := key (-d) (by rw [neg_sq]; exact hd)
    rcases le_total ‖(1 + d) / (2 * v)‖ 1 with h | h
    · exact ⟨_, h, _, a1, a2⟩
    · refine ⟨_, ?_, _, b1, b2⟩
      have h1 := congrArg norm b1
      rw [norm_mul, norm_one, sub_neg_eq_add] at h1
      nlinarith [norm_nonneg ((1 + -d) / (2 * v))]
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_mul] at hz'; exact zero_ne_one hz'
  have fin : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ 1 → z ≠ 0 → v * (1 + z ^ 2) = z → ∃ x ∈ cdisk 1, kE x = pt v := fun z h1 h2 h0 h3 => by
    have h4 : 1 + z ^ 2 ≠ 0 := fun h => by rw [h, mul_zero] at h3; exact h0 h3.symm
    refine ⟨z, ⟨h1, h2⟩, ?_⟩
    unfold kE
    rw [ite_eq_right fun h => h4 ((den_zero h1).2 h), sE_eq]
    exact congrArg pt ((div_eq_iff h4).2 h3.symm)
  rcases le_or_gt 0 z.im with h | h
  · exact fin z h hz1 hz0 hz
  · have d1 : 1 + z ^ 2 ≠ 0 := fun h => by rw [h, mul_zero] at hz; exact hz0 hz.symm
    have h1 : (sE z).im = v.im := by rw [sE_eq, (div_eq_iff d1).2 hz.symm]
    rw [sE_im] at h1
    have h2 : 0 < 1 / Complex.normSq (1 + z ^ 2) := one_div_pos.2 (Complex.normSq_pos.2 d1)
    have n1 : ‖z‖ = 1 := by
      refine hz1.antisymm (not_lt.1 fun h3 => ?_)
      have h4 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      nlinarith [mul_pos h2 h4]
    have h11 : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, n1]; norm_num
    refine fin (conj z) (by simp; exact h.le) (by rw [Complex.norm_conj]; exact hz1) ((map_ne_zero _).2 hz0) ?_
    have h12 : conj z ≠ 0 := (map_ne_zero _).2 hz0
    have h13 : v * (z * conj z + z ^ 2) = z := by rw [h11]; exact hz
    have h14 : v * (conj z + z) = 1 := mul_left_cancel₀ hz0 (by linear_combination h13)
    calc v * (1 + conj z ^ 2) = v * (z * conj z + conj z ^ 2) := by rw [h11]
      _ = conj z * (v * (conj z + z)) := by ring
      _ = conj z := by rw [h14, mul_one]

/-! ### The inverse -/

/-- The inverse map. -/
def mE (w : Sph) : ℂ := Function.invFunOn kE (cdisk 1) w

variable {w : Sph}

theorem mE_mem (hw : w ∈ closure half) : mE w ∈ cdisk 1 := Function.invFunOn_mem (kE_surj hw)

theorem kE_mE (hw : w ∈ closure half) : kE (mE w) = w := Function.invFunOn_eq (kE_surj hw)

theorem mE_kE {ζ : ℂ} (h : ζ ∈ cdisk 1) : mE (kE ζ) = ζ := kE_inj.leftInvOn_invFunOn h

theorem kE_image : kE '' cdisk 1 = closure half := (kE_maps.image_subset).antisymm kE_surj

theorem mE_cont : ContinuousOn mE (closure half) :=
  N9_4Fin.inv_cont (isCompact_cdisk 1) kE_cont (fun _ h => mE_mem h) (fun _ h => kE_mE h) fun _ h => mE_kE h

theorem mE_inj : InjOn mE (closure half) := fun a ha b hb h => by rw [← kE_mE ha, h, kE_mE hb]

/-- The open half-plane is the image of the open half disc. -/
theorem mE_open {z : ℂ} (hz : 0 < z.im) : 0 < (mE (pt z)).im ∧ ‖mE (pt z)‖ < 1 ∧ sE (mE (pt z)) = z := by
  have hw : pt z ∈ closure half := N4_5.pt_mem_closure_half hz.le
  have h1 := kE_mE hw
  have h2 := mE_mem hw
  unfold kE at h1
  split_ifs at h1 with h3
  · exact (OnePoint.coe_ne_infty _ h1.symm).elim
  have h4 : sE (mE (pt z)) = z := OnePoint.coe_injective h1
  have h5 : 0 < (sE (mE (pt z))).im := by rw [h4]; exact hz
  rw [sE_im] at h5
  have d1 : 1 + mE (pt z) ^ 2 ≠ 0 := fun h => h3 ((den_zero h2.1).1 h)
  have h6 : 0 < 1 / Complex.normSq (1 + mE (pt z) ^ 2) := one_div_pos.2 (Complex.normSq_pos.2 d1)
  refine ⟨lt_of_le_of_ne h2.1 fun h => ?_, lt_of_le_of_ne h2.2 fun h => ?_, h4⟩
  · rw [← h, mul_zero] at h5; exact lt_irrefl _ h5
  · rw [h] at h5; norm_num at h5

theorem mE_diff {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ (fun v : ℂ => mE (pt v)) z := by
  obtain ⟨h1, h2, h3⟩ := mE_open hz
  have hb : mE (pt z) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h2
  have hc : ContinuousAt (fun v : ℂ => mE (pt v)) z := by
    have h4 := mE_cont.continuousAt (x := pt z) (mem_of_superset (N1_2.isRegion_half.1.mem_nhds (N59_2Fin.mem_half.2 hz)) subset_closure)
    exact ContinuousAt.comp (f := pt) h4 OnePoint.continuous_coe.continuousAt
  refine (HasDerivAt.of_local_left_inverse hc (sym_sE.hasDerivAt hb) (sym_sE.deriv_ne hb) ?_).differentiableAt
  filter_upwards [N1_1.isOpen_H.mem_nhds hz] with v hv using (mE_open hv).2.2

end IGBlueprint.Lib.N72_5Fin
