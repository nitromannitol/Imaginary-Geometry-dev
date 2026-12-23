import IGBlueprint.Lib.N72_7FinCcpDefs
import IGBlueprint.Lib.N72_7FinAbfMap
import IGBlueprint.Lib.N43_3FinSliCrv
import IGBlueprint.Lib.ExtWangWuLevelFollow

/-!
# Node 72.7, `CcpPic`: the coordinate of the corner

`hdc` takes the closed half-plane onto the closed upper half disc, one to one. The negative line goes to `(-1, 0)`, the interval `(0, 1]` into `(0, 1)`, and a positive real point
to a positive real point or to a point of the open half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Ccg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (mE mE_mem mE_cont mE_inj mE_open mE_diff kE kE_mE sE sE_eq)
open IGBlueprint.Lib.N72_7Fin.Abf (mu mu_real mu_sE)

/-- The Moebius map in `hdc`. -/
def jb (z : Sph) : Sph := exchange (translate 2 (dilation 16 (exchange z)))

theorem hdc_eq (z : Sph) : hdc z = mE (jb z) := rfl

theorem jb_pt {z : ℂ} (h : 16 - 2 * z ≠ 0) : jb (pt z) = pt (z / (16 - 2 * z)) := by
  unfold jb
  by_cases h0 : z = 0
  · subst h0
    rw [N33_1Fin.exchange_zero, show translate 2 (dilation 16 pole) = pole from rfl, N33_1Fin.exchange_pole, zero_div]
  · rw [N33_1Fin.exchange_pt h0, show translate 2 (dilation 16 (pt (-z⁻¹))) = pt (((16 : ℝ) : ℂ) * -z⁻¹ + 2) from rfl]
    have h1 : ((16 : ℝ) : ℂ) * -z⁻¹ + 2 = -((16 - 2 * z) / z) := by push_cast; field_simp; ring
    rw [h1, N33_1Fin.exchange_pt (neg_ne_zero.2 (div_ne_zero h h0))]
    congr 1; rw [inv_neg, neg_neg, inv_div]

theorem jb_cont : Continuous jb := N17_2Rev.continuous_exchange.comp ((N43_3Fin.continuous_translate 2).comp
  ((ExtWangWuLevel.continuous_dilation' (by norm_num : (0 : ℝ) < 16)).comp N17_2Rev.continuous_exchange))

theorem jb_inj : Function.Injective jb := by
  have h : Function.Injective exchange := Function.LeftInverse.injective N3_2.exchange_exchange
  exact h.comp ((N43_3Fin.translate_injective 2).comp ((ExtWangWuLevel.dilation_injective' (by norm_num : (0 : ℝ) < 16)).comp h))

theorem jb_up {z : ℂ} (hz : 0 < z.im) : 0 < (z / (16 - 2 * z)).im ∧ 16 - 2 * z ≠ 0 := by
  have h : 16 - 2 * z ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this; exact hz.ne' this
  refine ⟨?_, h⟩
  have h1 : (z / (16 - 2 * z)).im = 16 * z.im / Complex.normSq (16 - 2 * z) := by
    rw [Complex.div_im]
    have a1 : (16 - 2 * z).re = 16 - 2 * z.re := by simp
    have a2 : (16 - 2 * z).im = -(2 * z.im) := by simp
    rw [a1, a2]; ring
  rw [h1]; exact div_pos (by linarith) (Complex.normSq_pos.2 h)

theorem jb_half : MapsTo jb half half := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h1, h2⟩ := jb_up hz
  rw [jb_pt h2]; exact ⟨_, h1, rfl⟩

theorem jb_cl : MapsTo jb (closure half) (closure half) := jb_half.closure jb_cont

theorem hdc_cont : ContinuousOn hdc (closure half) := mE_cont.comp jb_cont.continuousOn jb_cl

theorem hdc_inj : InjOn hdc (closure half) := fun _ ha _ hb h => jb_inj (mE_inj (jb_cl ha) (jb_cl hb) h)

theorem hdc_mem {w : Sph} (hw : w ∈ closure half) : 0 ≤ (hdc w).im ∧ ‖hdc w‖ ≤ 1 := mE_mem (jb_cl hw)

theorem hdc_up {z : ℂ} (hz : 0 < z.im) : 0 < (hdc (pt z)).im := by
  obtain ⟨h1, h2⟩ := jb_up hz
  rw [hdc_eq, jb_pt h2]; exact (mE_open h1).1

theorem hdc_diff {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ (fun z : ℂ => hdc (pt z)) z := by
  obtain ⟨h1, h2⟩ := jb_up hz
  have h3 : DifferentiableAt ℂ (fun z : ℂ => z / (16 - 2 * z)) z := differentiableAt_id.div (by fun_prop) h2
  have h4 : (fun z : ℂ => hdc (pt z)) =ᶠ[𝓝 z] (fun v : ℂ => mE (pt v)) ∘ fun z : ℂ => z / (16 - 2 * z) := by
    filter_upwards [N59_2Fin.isOpen_uh.mem_nhds (show z ∈ H from hz)] with u hu
    show hdc (pt u) = mE (pt _)
    rw [hdc_eq, jb_pt (jb_up hu).2]
  exact ((mE_diff h1).comp z h3).congr_of_eventuallyEq h4

/-- The real points in the diameter. -/
theorem hdc_small {y : ℝ} (h : |y / (16 - 2 * y)| < 1 / 2) (h0 : 16 - 2 * y ≠ 0) : ∃ m : ℝ, hdc (realPt y) = m ∧ |m| < 1 ∧ m / (1 + m ^ 2) = y / (16 - 2 * y) := by
  have h0' : (16 - 2 * (y : ℂ)) ≠ 0 := by exact_mod_cast h0
  have e : hdc (realPt y) = mu ((y / (16 - 2 * y) : ℝ) : ℂ) := by
    rw [hdc_eq, show realPt y = pt (y : ℂ) from rfl, jb_pt h0']; unfold Abf.mu; push_cast; rfl
  obtain ⟨h1, h2⟩ := mu_real h
  have h3 := (mu_sE (z := ((y / (16 - 2 * y) : ℝ) : ℂ)) (by rw [Complex.ofReal_im])).1
  have h4 : mu ((y / (16 - 2 * y) : ℝ) : ℂ) = ((mu ((y / (16 - 2 * y) : ℝ) : ℂ)).re : ℂ) := Complex.ext rfl (h1.trans (Complex.ofReal_im _).symm)
  refine ⟨_, e.trans h4, h2, ?_⟩
  rw [h4, sE_eq] at h3
  exact_mod_cast h3

theorem hdc_zero : hdc (realPt 0) = 0 := by
  obtain ⟨m, h1, h2, h3⟩ := hdc_small (y := 0) (by norm_num) (by norm_num)
  have h4 : m = 0 := by
    have h5 : (0 : ℝ) < 1 + m ^ 2 := by positivity
    rw [zero_div, div_eq_zero_iff] at h3
    exact h3.resolve_right h5.ne'
  rw [h1, h4]; simp

theorem hdc_low {y : ℝ} (hy : y < 0) : ∃ m ∈ Ioo (-1 : ℝ) 0, hdc (realPt y) = m := by
  have h0 : 0 < 16 - 2 * y := by linarith
  obtain ⟨m, h1, h2, h3⟩ := hdc_small (y := y) (by
    rw [abs_lt]; constructor
    · rw [lt_div_iff₀ h0]; linarith
    · rw [div_lt_iff₀ h0]; linarith) h0.ne'
  refine ⟨m, ⟨(abs_lt.1 h2).1, ?_⟩, h1⟩
  by_contra! h4
  have : 0 ≤ m / (1 + m ^ 2) := by positivity
  rw [h3] at this
  exact absurd (div_neg_of_neg_of_pos hy h0) (not_lt.2 this)

theorem hdc_unit {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) : ∃ m ∈ Ioo (0 : ℝ) 1, hdc (realPt y) = m := by
  have h0 : 0 < 16 - 2 * y := by linarith [hy.2]
  obtain ⟨m, h1, h2, h3⟩ := hdc_small (y := y) (by
    rw [abs_lt]; constructor
    · rw [lt_div_iff₀ h0]; linarith [hy.1]
    · rw [div_lt_iff₀ h0]; linarith [hy.2]) h0.ne'
  refine ⟨m, ⟨?_, (abs_lt.1 h2).2⟩, h1⟩
  by_contra! h4
  have : m / (1 + m ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h4 (by positivity)
  rw [h3] at this
  exact absurd (div_pos hy.1 h0) (not_lt.2 this)

/-- A positive real point. -/
theorem hdc_high {y : ℝ} (hy : 0 < y) : 0 < (hdc (realPt y)).im ∨ ∃ m ∈ Ioc (0 : ℝ) 1, hdc (realPt y) = m := by
  have hcl : realPt y ∈ closure half := N72_3Fin.real_cl y
  obtain ⟨h1, h2⟩ := hdc_mem hcl
  rcases h1.lt_or_eq with h | h
  · exact Or.inl h
  refine Or.inr ?_
  set m := (hdc (realPt y)).re with hm
  have e : hdc (realPt y) = (m : ℂ) := Complex.ext rfl (h.symm.trans (Complex.ofReal_im _).symm)
  have hm1 : |m| ≤ 1 := by rw [e, Complex.norm_real] at h2; exact h2
  refine ⟨m, ⟨?_, (abs_le.1 hm1).2⟩, e⟩
  have h3 := kE_mE (jb_cl hcl)
  rw [← hdc_eq, e] at h3
  unfold N72_5Fin.kE at h3
  split_ifs at h3 with h4
  · have := congrArg Complex.im h4
    simp at this
  have h8 : 16 - 2 * y ≠ 0 := fun h8 => by
    have h9 : jb (realPt y) = pole := by
      have : y = 8 := by linarith
      rw [this]; unfold jb
      rw [show realPt 8 = pt ((8 : ℝ) : ℂ) from rfl, N33_1Fin.exchange_pt (by norm_num),
        show translate 2 (dilation 16 (pt (-((8 : ℝ) : ℂ)⁻¹))) = pt (((16 : ℝ) : ℂ) * -((8 : ℝ) : ℂ)⁻¹ + 2) from rfl,
        show ((16 : ℝ) : ℂ) * -((8 : ℝ) : ℂ)⁻¹ + 2 = 0 by push_cast; norm_num, N33_1Fin.exchange_zero]
    rw [h9] at h3; exact OnePoint.coe_ne_infty _ h3
  rw [show realPt y = pt (y : ℂ) from rfl, jb_pt (by exact_mod_cast h8), sE_eq] at h3
  have h5 : m / (1 + m ^ 2) = y / (16 - 2 * y) := by exact_mod_cast OnePoint.coe_injective h3
  have h6 : (0 : ℝ) < 1 + m ^ 2 := by positivity
  by_contra! h7
  have h9 : m / (1 + m ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h7 h6.le
  have h10 : 16 - 2 * y < 0 := by
    by_contra! h11
    have := div_pos hy (lt_of_le_of_ne h11 (Ne.symm h8))
    linarith
  have h12 : y / (16 - 2 * y) < -(1 / 2) := by rw [div_lt_iff_of_neg h10]; linarith
  have h13 : -(1 / 2) ≤ m / (1 + m ^ 2) := by rw [le_div_iff₀ h6]; nlinarith [sq_nonneg (m + 1)]
  linarith

end IGBlueprint.Lib.N72_7Fin.Ccg
