import IGBlueprint.Lib.N69_2FinInj

/-!
# Node 69.2: the lifted chart is conformal

`hol_log`: a continuous logarithm of a holomorphic function is holomorphic. `psi_sub`: the image of the half-plane lies in the half-plane.
`psi_ext`: the lifted chart is a chart of its image. `outer_im`: on the outer boundary it is given by the laps.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N59_2Fin

/-- **A continuous logarithm of a holomorphic function is holomorphic.** -/
theorem hol_log {L f : ℂ → ℂ} {y : ℂ} (hL : ContinuousAt L y) (hf : DifferentiableAt ℂ f y) (he : ∀ᶠ v in 𝓝 y, Complex.exp (L v) = f v) :
    DifferentiableAt ℂ L y := by
  have h0 : f y ≠ 0 := by rw [← he.self_of_nhds]; exact Complex.exp_ne_zero _
  have h1 : DifferentiableAt ℂ (fun v => L y + Complex.log (f v / f y)) y := by
    refine (DifferentiableAt.clog (hf.div_const _) ?_).const_add _
    rw [div_self h0]; exact Complex.one_mem_slitPlane
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ v in 𝓝 y, ‖L v - L y‖ < π := by
    have h3 : Tendsto (fun v => ‖L v - L y‖) (𝓝 y) (𝓝 ‖L y - L y‖) := (hL.sub continuousAt_const).norm
    rw [sub_self, norm_zero] at h3
    exact h3.eventually (gt_mem_nhds Real.pi_pos)
  filter_upwards [he, h2] with v hv h3
  have h4 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt h3)
  rw [← hv, ← he.self_of_nhds, ← Complex.exp_sub, Complex.log_exp h4.1 h4.2.le]
  ring

variable {A : Curve} {z : ℂ} {x : ℝ} {e : Side → ℝ} {p : ℝ} {T : ℝ → ℂ} {Λ : ℂ → ℂ} {τ : Side → ℝ} {σ : Side → ℝ → ℝ} {N : ℤ}

/-- The point of the half-plane in the coordinate `qm`. -/
def iv (p : ℝ) (v : ℂ) : ℂ := -(v - p)⁻¹

theorem sub_ne {v : ℂ} (hv : v ∈ H) (p : ℝ) : v - p ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  have h2 : (0:ℝ) < v.im := hv
  simp at h1; linarith

theorem qm_iv {v : ℂ} (hv : v ∈ H) (p : ℝ) : qm p (iv p v) = pt v := by
  have h := sub_ne hv p
  rw [qm_of_ne p (by unfold iv; exact neg_ne_zero.2 (inv_ne_zero h))]
  unfold iv; congr 1; rw [inv_neg, inv_inv]; ring

theorem iv_mem {v : ℂ} (hv : v ∈ H) (p : ℝ) : iv p v ∈ H := by
  have := N7_1F.J_mem (z := v - p) (show 0 < (v - p).im by simpa using (show 0 < v.im from hv))
  exact this

theorem iv_diff {v : ℂ} (hv : v ∈ H) (p : ℝ) : DifferentiableAt ℂ (iv p) v :=
  (((differentiableAt_id (x := v)).sub_const (p:ℂ)).inv (sub_ne hv p)).neg

theorem H_Hc {v : ℂ} (hv : v ∈ H) : v ∈ Hc := by
  show 0 ≤ v.im
  exact le_of_lt (show 0 < v.im from hv)

namespace Shs

variable (h : Shs A z x e p T Λ τ σ N)
include h

theorem ph_iv {v : ℂ} (hv : v ∈ H) : ph A z p (iv p v) = (hf A v - z)/(hf A v - star z) := by
  unfold ph; rw [qm_iv hv, h.slit.f_pt (le_of_lt hv)]; rfl

theorem hf_mem {v : ℂ} (hv : v ∈ H) : hf A v ∈ H := (h.slit.ext_sub_H (h.slit.bij.mapsTo hv)).1

theorem re_neg {v : ℂ} (hv : v ∈ H) : (Λ (iv p v)).re < 0 := by
  have h1 := h.exp _ (H_Hc (iv_mem hv p))
  have h2 := bb_norm_lt h.slit.seed (h.hf_mem hv)
  have h3 : ph A z p (iv p v) = bb z (pt (hf A v)) := h.ph_iv hv
  rw [← h3, ← h1, Complex.norm_exp] at h2
  exact Real.exp_lt_one_iff.1 h2

omit h in
theorem psi_pt {v : ℂ} (hv : v ∈ H) : psi T Λ τ p (pt v) = up (Λ (iv p v)) := by rw [← qm_iv hv p, psi_qm]

/-- **The lifted chart takes the half-plane into the half-plane.** -/
theorem psi_sub : psi T Λ τ p '' half ⊆ half := by
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  rw [psi_pt hv]; exact up_half (h.re_neg hv)

theorem log_diff {v : ℂ} (hv : v ∈ H) : DifferentiableAt ℂ (fun v => Λ (iv p v)) v := by
  have hO : H ∈ 𝓝 v := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hv
  refine hol_log (f := fun v => (hf A v - z)/(hf A v - star z)) ?_ ?_ ?_
  · have h1 : ContinuousAt Λ (iv p v) := h.cont.continuousAt
      (mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (iv_mem hv p)) fun _ h => H_Hc h)
    exact ContinuousAt.comp (f := iv p) h1 (iv_diff hv p).continuousAt
  · have h1 : DifferentiableAt ℂ (hf A) v := ((N59_2Fin.conf_at h.slit.hy).1).differentiableAt hO
    exact (h1.sub_const _).div (h1.sub_const _) (sub_star_ne h.slit.seed (le_of_lt (h.hf_mem hv)))
  · filter_upwards [hO] with w hw
    rw [h.exp _ (H_Hc (iv_mem hw p)), h.ph_iv hw]

theorem psi_loc {v : ℂ} (hv : v ∈ H) : localCoord (psi T Λ τ p) v = -(-Complex.I * Λ (iv p v))⁻¹ := by
  show value (psi T Λ τ p (pt v)) = _
  have h1 : -Complex.I * Λ (iv p v) ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) fun h2 => ?_
    have := h.re_neg hv; rw [h2] at this; exact lt_irrefl _ this
  rw [psi_pt hv]; unfold up; rw [exchange_of_ne h1]; rfl

theorem psi_diff {v : ℂ} (hv : v ∈ H) : DifferentiableAt ℂ (localCoord (psi T Λ τ p)) v := by
  have hO : H ∈ 𝓝 v := (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hv
  have h1 : -Complex.I * Λ (iv p v) ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) fun h2 => ?_
    have := h.re_neg hv; rw [h2] at this; exact lt_irrefl _ this
  refine (((h.log_diff hv).const_mul (-Complex.I)).inv h1).neg.congr_of_eventuallyEq ?_
  filter_upwards [hO] with w hw using h.psi_loc hw

theorem psi_eq {v : ℂ} (hv : v ∈ H) : psi T Λ τ p (pt v) = pt (localCoord (psi T Λ τ p) v) := by
  obtain ⟨w, -, hw⟩ := h.psi_sub ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  have h1 : pt w = psi T Λ τ p (pt v) := hw
  show _ = pt (value (psi T Λ τ p (pt v)))
  rw [← h1, value_pt]

/-- **The lifted chart is a chart of its image.** -/
theorem psi_ext : Extended (psi T Λ τ p) half (psi T Λ τ p '' half) := by
  have hc := h.psi_cont.mono subset_closure
  have hi := h.psi_inj.mono subset_closure
  refine ⟨⟨N1_2.isRegion_half, ⟨?_, N1_2.isRegion_half.2.image _ hc⟩, hi.bijOn_image, hc, ?_⟩, h.psi_cont⟩
  · have h1 : psi T Λ τ p '' half = pt '' (localCoord (psi T Λ τ p) '' H) := by
      ext q
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨_, ⟨v, hv, rfl⟩, (h.psi_eq hv).symm⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨_, ⟨v, hv, rfl⟩, h.psi_eq hv⟩
    rw [h1]
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
    refine QuantumZipper.CA.isOpen_image_of_injOn' QuantumZipper.isOpen_H (fun v hv => (h.psi_diff hv).differentiableWithinAt) fun v hv w hw he => ?_
    have h2 := hi ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ (by rw [h.psi_eq hv, h.psi_eq hw, he])
    exact OnePoint.coe_injective h2
  · rintro v ⟨w, hw, hwv⟩ -
    have h1 : w = v := OnePoint.coe_injective hwv
    exact h.psi_diff (h1 ▸ hw)

/-- The lap of a point of the outer boundary. -/
theorem outer_im {y : ℝ} (hy : y ∈ Icc (yc p e .right) (yc p e .left)) :
    psi T Λ τ p (qm p y) = lapAt ((Λ (y:ℂ)).im / fullTurn) := by
  have h1 : fullTurn ≠ 0 := by unfold fullTurn; positivity
  rw [psi_qm, ← up_lap, mul_div_cancel₀ _ h1]
  exact congrArg up (outer_val h.slit h.exp hy)

end Shs

/-- **The outer boundary in the coordinate `qm`.** -/
theorem outer_iff (S : Slit A z x e p) (v : ℝ) :
    v ∉ Icc (e .left) (e .right) ↔ ∃ y ∈ Ioo (yc p e .right) (yc p e .left), y ≠ 0 ∧ realPt v = qm p y ∧ (y < 0 ↔ e .right < v) ∧ (0 < y ↔ v < e .left) := by
  have hl : e .left - p < 0 := sub_neg.2 S.mid.1
  have hr : 0 < e .right - p := sub_pos.2 S.mid.2
  have hy := yc_sign S
  constructor
  · intro hv
    have hvp : v - p ≠ 0 := fun h0 => hv (by rw [sub_eq_zero.1 h0]; exact ⟨S.mid.1.le, S.mid.2.le⟩)
    have hq : realPt v = qm p ((-(v-p)⁻¹ : ℝ) : ℂ) := by
      rw [qm_real p (neg_ne_zero.2 (inv_ne_zero hvp)), inv_neg, inv_inv]; congr 1; ring
    by_cases h1 : v < e .left
    · have h2 : v - p < 0 := by linarith
      have h3 : 0 < -(v-p)⁻¹ := neg_pos.2 (inv_lt_zero.2 h2)
      refine ⟨-(v-p)⁻¹, ⟨hy.1.trans h3, ?_⟩, neg_ne_zero.2 (inv_ne_zero hvp), hq, ⟨fun h => by linarith, fun h => ?_⟩, ⟨fun _ => h1, fun _ => h3⟩⟩
      · unfold yc; exact neg_lt_neg ((inv_lt_inv_of_neg hl h2).2 (by linarith))
      · linarith [S.mid.1, S.mid.2]
    · have h1' : e .right < v := by by_contra h; exact hv ⟨not_lt.1 h1, not_lt.1 h⟩
      have h2 : 0 < v - p := by linarith
      have h3 : -(v-p)⁻¹ < 0 := neg_neg_of_pos (inv_pos.2 h2)
      refine ⟨-(v-p)⁻¹, ⟨?_, h3.trans hy.2⟩, neg_ne_zero.2 (inv_ne_zero hvp), hq, ⟨fun _ => h1', fun _ => h3⟩, ⟨fun h => by linarith, fun h => absurd h h1⟩⟩
      unfold yc; exact neg_lt_neg ((inv_lt_inv₀ h2 hr).2 (by linarith))
  · rintro ⟨y, -, h0, -, h1, h2⟩ hv
    rcases lt_or_gt_of_ne h0 with h | h
    · exact absurd (h1.1 h) (not_lt.2 hv.2)
    · exact absurd (h2.1 h) (not_lt.2 hv.1)

end IGBlueprint.Lib.N69_2Fin
