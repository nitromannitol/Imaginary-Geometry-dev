import IGBlueprint.Lib.N80_3FinClkInn
import IGBlueprint.Lib.N20_1
import QuantumZipper.Proofs.Complex.KoebeCovering

/-!
# Node 80.3: two hulls of one ray in the exterior chart

For `s < t` the reciprocal coordinate at time `s` is a univalent function `kap` of the one at time `t`, with derivative `exp (-(t-s))` at 0.
`far_ratio`: at small coordinates the ratio is at most `exp (-(t-s)/3)`. `near_lower`: if `t - s ≤ 2`, it is at least `exp (-7)` where the
coordinate at time `t` has modulus at least 1/2.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Clk

theorem trace_mono (e : PlaneRay) {s t : ℝ} (h : s ≤ t) : e.trace s ⊆ e.trace t :=
  insert_subset_insert (image_mono (Iic_subset_Iic.2 h))

/-- The coordinate at time `s` as a function of the coordinate at time `t`. -/
def kap (e : PlaneRay) (s t : ℝ) : ℂ → ℂ := invFunOn (N21_3.recipChart (e.inv s)) (ball 0 1) ∘ N21_3.recipChart (e.inv t)

variable {e : PlaneRay} (he : e.generated) {s t : ℝ} (hst : s ≤ t)
include he hst

theorem recip_sub : N21_3.recipChart (e.inv t) '' ball 0 1 ⊆ N21_3.recipChart (e.inv s) '' ball 0 1 := by
  rw [N21_3.image_recipChart (rec_disk he t) (N74_1Ray.zero_mem_trace e t), N21_3.image_recipChart (rec_disk he s) (N74_1Ray.zero_mem_trace e s)]
  exact fun v hv => N21_3.unboundedComp_anti (trace_mono e hst) hv

theorem kap_spec {v : ℂ} (hv : v ∈ ball (0 : ℂ) 1) :
    kap e s t v ∈ ball (0 : ℂ) 1 ∧ N21_3.recipChart (e.inv s) (kap e s t v) = N21_3.recipChart (e.inv t) v := by
  have h := recip_sub he hst ⟨v, hv, rfl⟩
  exact ⟨invFunOn_mem h, invFunOn_eq h⟩

theorem kap_eq {v u : ℂ} (hv : v ∈ ball (0 : ℂ) 1) (hu : u ∈ ball (0 : ℂ) 1)
    (h : N21_3.recipChart (e.inv s) u = N21_3.recipChart (e.inv t) v) : kap e s t v = u :=
  N21_3.injOn_recipChart (rec_disk he s) (N74_1Ray.zero_mem_trace e s) (kap_spec he hst hv).1 hu ((kap_spec he hst hv).2.trans h.symm)

theorem kap_zero : kap e s t 0 = 0 :=
  kap_eq he hst (mem_ball_self one_pos) (mem_ball_self one_pos) (by rw [N21_3.recipChart_zero (rec_disk he s), N21_3.recipChart_zero (rec_disk he t)])

theorem dif_kap : DifferentiableOn ℂ (kap e s t) (ball 0 1) := by
  have h0 := N74_1Ray.zero_mem_trace e
  have hs := rec_disk he s
  have hi := N21_3.injOn_recipChart hs (h0 s)
  exact (SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_ball (N21_3.differentiableOn_recipChart hs (h0 s)) hi
    fun z hz => hi.leftInvOn_invFunOn hz).comp (N21_3.differentiableOn_recipChart (rec_disk he t) (h0 t))
    fun v hv => recip_sub he hst ⟨v, hv, rfl⟩

theorem inj_kap : InjOn (kap e s t) (ball 0 1) := by
  intro v hv v' hv' h
  refine N21_3.injOn_recipChart (rec_disk he t) (N74_1Ray.zero_mem_trace e t) hv hv' ?_
  rw [← (kap_spec he hst hv).2, ← (kap_spec he hst hv').2, h]

theorem deriv_kap : deriv (kap e s t) 0 = (Real.exp (-(t - s)) : ℂ) := by
  have h0 := N74_1Ray.zero_mem_trace e
  have hb : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hn := isOpen_ball.mem_nhds hb
  have h1 := ((dif_kap he hst).differentiableAt hn).hasDerivAt
  have hs := rec_disk he s
  have ht := rec_disk he t
  have h2 : HasDerivAt (N21_3.recipChart (e.inv s)) (Real.exp (-s) : ℂ) (kap e s t 0) := by
    rw [kap_zero he hst, ← hs.2.2]
    exact ((N21_3.differentiableOn_recipChart hs (h0 s)).differentiableAt hn).hasDerivAt
  have h3 : HasDerivAt (N21_3.recipChart (e.inv t)) (Real.exp (-t) : ℂ) 0 := by
    rw [← ht.2.2]
    exact ((N21_3.differentiableOn_recipChart ht (h0 t)).differentiableAt hn).hasDerivAt
  have h4 := (h2.comp (0 : ℂ) h1).unique (h3.congr_of_eventuallyEq
    (by filter_upwards [hn] with v hv using (kap_spec he hst hv).2))
  have h5 : (Real.exp (-s) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  refine mul_left_cancel₀ h5 (h4.trans ?_)
  rw [← ofReal_mul, ← Real.exp_add]
  congr 2; ring

/-- The two coordinates of one point. -/
theorem kap_gq {p : ℂ} (hp : pt p ∈ unboundedComp (e.trace t)) : kap e s t (gq e t p) = gq e s p := by
  have h1 := gq_spec he t hp
  have h2 := gq_spec he s (N21_3.unboundedComp_anti (trace_mono e hst) hp)
  exact kap_eq he hst h1.1 h2.1 (h2.2.2.2.trans h1.2.2.2.symm)

theorem far_ratio {p : ℂ} (hp : pt p ∈ unboundedComp (e.trace t)) (h : ‖gq e t p‖ ≤ 1 / 2) :
    ‖gq e s p‖ ≤ ‖gq e t p‖ * Real.exp (-((t - s) / 3)) := by
  set v := gq e t p with hv
  have h1 := N20_1.norm_le_harnack (sub_nonneg.2 hst) (dif_kap he hst) (fun v hv => (kap_spec he hst hv).1) (inj_kap he hst)
    (kap_zero he hst) (deriv_kap he hst) (z := v) (by linarith)
  rw [hv, kap_gq he hst hp] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (norm_nonneg _))
  rw [← hv]
  have hn := norm_nonneg v
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  have := sub_nonneg.2 hst
  nlinarith

theorem near_lower {p : ℂ} (hp : pt p ∈ unboundedComp (e.trace t)) (h : 1 / 2 ≤ ‖gq e t p‖) (h2 : t - s ≤ 2) :
    Real.exp (-7) ≤ ‖gq e s p‖ := by
  by_contra hc
  have hsub : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have h1 := QuantumZipper.CA.Koebe.ball_subset_image_koebe ((dif_kap he hst).mono hsub) ((inj_kap he hst).mono hsub)
  have hE : Real.exp (-7) ≤ QuantumZipper.CA.Koebe.koebeCovConst * (1 / 2) * ‖deriv (kap e s t) 0‖ := by
    rw [deriv_kap he hst, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, QuantumZipper.CA.Koebe.koebeCovConst]
    have h3 : Real.exp (-7) ≤ Real.exp (-5) * Real.exp (-(t - s)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp (-5) ≤ 1 / 96 := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by norm_num) ?_
      have h5 := Real.exp_one_gt_d9
      have h6 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h6]
      calc (96 : ℝ) ≤ 2.7 ^ 5 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    refine h3.trans ((mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans (le_of_eq ?_))
    ring
  have h1' : gq e s p ∈ ball (kap e s t 0) (QuantumZipper.CA.Koebe.koebeCovConst * (1 / 2) * ‖deriv (kap e s t) 0‖) := by
    rw [kap_zero he hst, mem_ball_zero_iff]; exact (not_le.1 hc).trans_le hE
  obtain ⟨v', hv', h3⟩ := h1 h1'
  rw [← kap_gq he hst hp] at h3
  have h4 := inj_kap he hst (hsub hv') (gq_spec he t hp).1 h3
  rw [h4, mem_ball_zero_iff] at hv'
  linarith

end IGBlueprint.Lib.N80_3Fin.Clk
