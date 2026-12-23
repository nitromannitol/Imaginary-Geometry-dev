import IGBlueprint.Lib.N49_1FinClk
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Node 49.1: absolutely continuous functions and a change of the clock

`zero_of_ac`: an absolutely continuous function with derivative of the opposite sign vanishes. `prim_comp`: a primitive in a new clock.
`null_pull`: null sets in a new clock. `ac_mm`: the moving lift of an absolutely continuous mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

theorem zero_of_ac {D d : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hD : AbsolutelyContinuousOnInterval D 0 t) (h0 : D 0 = 0)
    (hs : ∀ᵐ s ∂volume.restrict (Icc 0 t), HasDerivAt D (d s) s ∧ d s * D s ≤ 0) : D t = 0 := by
  have h1 := hD.integral_deriv_mul_eq_sub hD
  have h3 : ∫ s in (0:ℝ)..t, deriv D s * D s + D s * deriv D s ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hs] with s ⟨h4, h5⟩
    rw [h4.deriv]
    show d s * D s + D s * d s ≤ 0
    linarith [mul_comm (D s) (d s)]
  rw [h1, h0] at h3
  exact mul_self_eq_zero.1 (le_antisymm (by linarith) (mul_self_nonneg _))

/-- A clock with a positive speed. -/
structure Clock (ρ k : ℝ → ℝ) : Prop where
  deriv : ∀ r, HasDerivAt ρ (k r) r
  pos : ∀ r, 0 < k r
  zero : ρ 0 = 0

variable {ρ k g : ℝ → ℝ}

theorem Clock.mono (h : Clock ρ k) : StrictMono ρ := strictMono_of_hasDerivAt_pos h.deriv h.pos

theorem Clock.cont (h : Clock ρ k) : Continuous ρ := continuous_iff_continuousAt.2 fun r => (h.deriv r).continuousAt

theorem Clock.nonneg (h : Clock ρ k) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ ρ s := h.zero ▸ h.mono.monotone hs

theorem Clock.image_Ioc (h : Clock ρ k) {s : ℝ} (hs : 0 ≤ s) : ρ '' Ioc 0 s = Ioc 0 (ρ s) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨h.zero ▸ h.mono hx.1, h.mono.monotone hx.2⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc hs h.cont.continuousOn ⟨h.zero.symm ▸ hx.1.le, hx.2⟩
    refine ⟨y, ⟨?_, hy.2⟩, rfl⟩
    rw [← h.mono.lt_iff_lt, h.zero]; exact hx.1

/-- **A primitive in a new clock.** -/
theorem Clock.prim (h : Clock ρ k) {s : ℝ} (hs : 0 ≤ s) :
    (IntervalIntegrable g volume 0 (ρ s) → IntervalIntegrable (fun r => k r * g (ρ r)) volume 0 s) ∧
      ∫ x in (0:ℝ)..ρ s, g x = ∫ r in (0:ℝ)..s, k r * g (ρ r) := by
  have h1 : ∀ x ∈ Ioc 0 s, HasDerivWithinAt ρ (k x) (Ioc 0 s) x := fun x _ => (h.deriv x).hasDerivWithinAt
  have h2 : (fun x => |k x| • g (ρ x)) = fun r => k r * g (ρ r) := by
    funext x; rw [abs_of_pos (h.pos x), smul_eq_mul]
  constructor
  · intro hg
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (h.nonneg hs), ← h.image_Ioc hs,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc h1 h.mono.injective.injOn, h2] at hg
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
  · rw [intervalIntegral.integral_of_le (h.nonneg hs), intervalIntegral.integral_of_le hs, ← h.image_Ioc hs,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc h1 h.mono.injective.injOn, h2]

/-- **Null sets in a new clock.** -/
theorem Clock.null (h : Clock ρ k) {t : ℝ} {P : ℝ → Prop} (hP : ∀ᵐ x ∂volume.restrict (Icc 0 (ρ t)), P x) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), P (ρ s) := by
  rw [ae_restrict_iff' measurableSet_Icc] at hP ⊢
  set θ := Function.invFun ρ
  have hθ : ∀ r, θ (ρ r) = r := Function.leftInverse_invFun h.mono.injective
  have hB : volume {x | ¬(x ∈ Icc 0 (ρ t) → P x)} = 0 := hP
  set B := {x | ¬(x ∈ Icc 0 (ρ t) → P x)} ∩ range ρ
  have h1 : volume B = 0 := measure_mono_null inter_subset_left hB
  have ho : IsOpen (range ρ) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨a, rfl⟩
    have h2 : Icc (ρ (a-1)) (ρ (a+1)) ⊆ range ρ :=
      (intermediate_value_Icc (by linarith) h.cont.continuousOn).trans (image_subset_range _ _)
    exact mem_of_superset (Icc_mem_nhds (h.mono (by linarith)) (h.mono (by linarith))) h2
  have h3 : DifferentiableOn ℝ θ B := by
    rintro _ ⟨-, a, rfl⟩
    have hr : ∀ᶠ x in 𝓝 (ρ a), ρ (θ x) = x := by
      filter_upwards [ho.mem_nhds ⟨a, rfl⟩] with x hx
      exact Function.invFun_eq hx
    have hc : ContinuousAt θ (ρ a) := by
      rw [ContinuousAt, hθ, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Ioo_mem_nhds (h.mono (show a - ε < a by linarith)) (h.mono (show a < a + ε by linarith)), hr] with x hx hx'
      rw [← hx'] at hx
      have a1 := h.mono.lt_iff_lt.1 hx.1
      have a2 := h.mono.lt_iff_lt.1 hx.2
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    exact (HasDerivAt.of_local_left_inverse hc (by rw [hθ]; exact h.deriv a) (h.pos a).ne' hr).differentiableAt.differentiableWithinAt
  have h4 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume h3 h1
  refine measure_mono_null (fun s hs => ?_) h4
  have hs' : ¬(s ∈ Icc 0 t → P (ρ s)) := hs
  push Not at hs'
  refine ⟨ρ s, ⟨?_, s, rfl⟩, hθ s⟩
  show ¬_
  push Not
  exact ⟨⟨h.nonneg hs'.1.1, h.mono.monotone hs'.1.2⟩, hs'.2⟩

theorem cis_lip : LipschitzWith 1 cis := by
  have h : ∀ x : ℝ, HasDerivAt cis (Complex.exp ((x:ℂ) * Complex.I) * (1 * Complex.I)) x := fun x =>
    ((hasDerivAt_id x).ofReal_comp.mul_const Complex.I).cexp
  refine lipschitzWith_of_nnnorm_deriv_le (fun x => (h x).differentiableAt) fun x => ?_
  rw [(h x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, norm_mul, Complex.norm_exp_ofReal_mul_I]
  simp

theorem arg_lip {m : ℝ} (hm : m < 1) : ∃ K, LipschitzOnWith K (fun p : ℂ => (1 - p).arg) (Metric.closedBall 0 m) := by
  refine ⟨(1 / (1 - m)).toNNReal, ?_⟩
  have h1 : ∀ p ∈ Metric.closedBall (0:ℂ) m, HasDerivWithinAt (fun p : ℂ => Complex.log (1 - p)) (-1 / (1 - p)) (Metric.closedBall 0 m) p := by
    intro p hp
    have hp' : ‖p‖ < 1 := (mem_closedBall_zero_iff.1 hp).trans_lt hm
    exact (((hasDerivAt_id p).const_sub 1).clog (slit hp')).hasDerivWithinAt
  have h2 := (convex_closedBall (0:ℂ) m).lipschitzOnWith_of_nnnorm_hasDerivWithin_le h1 (C := (1 / (1 - m)).toNNReal) fun p hp => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by have := sub_pos.2 hm; positivity), norm_div, norm_neg, norm_one]
    refine one_div_le_one_div_of_le (sub_pos.2 hm) ?_
    have h3 := norm_sub_norm_le (1:ℂ) p
    rw [norm_one] at h3
    linarith [mem_closedBall_zero_iff.1 hp]
  intro p hp q hq
  refine le_trans ?_ (h2 hp hq)
  have : (1 - p).arg - (1 - q).arg = (Complex.log (1 - p) - Complex.log (1 - q)).im := by
    rw [Complex.sub_im, Complex.log_im, Complex.log_im]
  rw [edist_dist, edist_dist, Real.dist_eq, this, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (Complex.abs_im_le_norm _)

/-- **The moving lift of an absolutely continuous mark.** -/
theorem ac_mm {b V : ℝ → ℝ} {y : ℝ → ℂ} {t m : ℝ} (hb : AbsolutelyContinuousOnInterval b 0 t) (hy : AbsolutelyContinuousOnInterval y 0 t)
    (hV : AbsolutelyContinuousOnInterval V 0 t) (hm : m < 1) (h : ∀ s ∈ uIcc 0 t, ‖y s‖ ≤ m) :
    AbsolutelyContinuousOnInterval (fun s => mm (b s) (y s) (V s)) 0 t := by
  have h1 : AbsolutelyContinuousOnInterval (fun s => cis (-(V s))) 0 t := cis_lip.comp_absolutelyContinuousOnInterval hV.neg
  have h2 : AbsolutelyContinuousOnInterval (fun s => y s * cis (-(V s))) 0 t := hy.smul h1
  obtain ⟨K, hK⟩ := arg_lip hm
  have h3 : AbsolutelyContinuousOnInterval (fun s => (1 - y s * cis (-(V s))).arg) 0 t :=
    hK.comp_absolutelyContinuousOnInterval (g := fun s => y s * cis (-(V s))) (fun s hs => by
      rw [mem_closedBall_zero_iff, norm_mul, norm_cis, mul_one]; exact h s hs) h2
  exact (hb.add hV).add (h3.const_mul 2)

end IGBlueprint.Lib.N49_1Fin
