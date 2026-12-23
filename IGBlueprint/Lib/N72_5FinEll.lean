import IGBlueprint.Lib.N72_5FinPic

/-!
# Node 72.5, the walks: the logarithm of the chart

`el`: the logarithm of the chart of the disc on the slit domain, zero at the origin; `Frm.slt`: it is as in `Slt`. `Frm.cone`: the chart `Lc (el ..)`
to the cover lifts the chart of the disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N72_2Fin.Fo IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N24_1Fin (poleLog)

/-- The logarithm of the chart of the disc. -/
def el (e : ℝ) (l : List ℂ) (n : ℕ) (ζ : ℂ) : ℂ := brL (ze e) l (Qm (ze e) l n ζ) - conj (brL (ze e) l (conj (Qm (ze e) l n ζ)))

variable {p : ConeProfile} {x : DiskPair} {e : ℝ} {l : List ℂ} {M c : ℝ} {n : ℕ}

theorem Qm_big (hz : 0 < (ze e).im) (hl : ∀ q ∈ l, 0 < q.im) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) (1 / rn n)) : Qm (ze e) l n ζ ∈ Wo (ze e) l := by
  refine connectedComponentIn_subset _ _ (((Qo_spec hz hl).2 _).1 ⟨rn n * ζ, ?_, rfl⟩)
  have := (scale_mem n).2 hζ
  rwa [mul_one_div_cancel (rn_mem n).1.ne'] at this

theorem ze_conj (hz : 0 < (ze e).im) : ze e ≠ 0 ∧ conj (ze e) ≠ 0 ∧ ze e ≠ conj (ze e) := by
  have h0 : ze e ≠ 0 := fun h => by simp [h] at hz
  exact ⟨h0, by simpa using h0, fun h => by have := congrArg Complex.im h; simp at this; linarith⟩

theorem exp_el (h : Frm p e l M c n) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) (1 / rn n)) :
    Complex.exp (el e l n ζ) = (1 - Qm (ze e) l n ζ / ze e) / (1 - Qm (ze e) l n ζ / conj (ze e)) := by
  obtain ⟨h1, h2⟩ := Qm_big h.pw.z_pos h.pw.l_pos hζ
  unfold el
  rw [Complex.exp_sub, exp_brL h.pw.z_pos h.pw.l_pos h1, Complex.exp_conj, exp_brL h.pw.z_pos h.pw.l_pos h2]
  simp

/-- The denominators. -/
theorem den_ne (h : Frm p e l M c n) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) (1 / rn n)) :
    1 - Qm (ze e) l n ζ / conj (ze e) ≠ 0 := by
  obtain ⟨-, h2⟩ := Qm_big h.pw.z_pos h.pw.l_pos hζ
  have h3 := Complex.exp_ne_zero (brL (ze e) l (conj (Qm (ze e) l n ζ)))
  rw [exp_brL h.pw.z_pos h.pw.l_pos h2] at h3
  intro h4
  apply h3
  have := congrArg (starRingEnd ℂ) h4
  simpa using this

theorem op_f (h : Frm p e l M c n) {w : ℂ} (hw : 1 - w / conj (ze e) ≠ 0) : (op p e l M c).f w = (1 - w / ze e) / (1 - w / conj (ze e)) := by
  obtain ⟨h0, h1, -⟩ := ze_conj h.pw.z_pos
  have h2 : w - conj (ze e) ≠ 0 := fun h3 => hw (by rw [sub_eq_zero.1 h3, div_self h1, sub_self])
  have h4 : conj (ze e) - w ≠ 0 := fun h3 => h2 (by rw [← neg_sub, h3, neg_zero])
  show cis 0 * star (ze e) / ze e * (w - ze e) / (w - star (ze e)) = _
  rw [N72_3Fin.cis_0, one_mul, Complex.star_def]
  field_simp
  ring

theorem exp_el_f (h : Frm p e l M c n) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) (1 / rn n)) :
    Complex.exp (el e l n ζ) = (op p e l M c).f (Qm (ze e) l n ζ) := by
  rw [exp_el h hζ, op_f h (den_ne h hζ)]

/-- **The logarithm of the chart.** -/
theorem Frm.slt (h : Frm p e l M c n) : Slt (1 / rn n) (el e l n) := by
  have hz := h.pw.z_pos
  have hl := h.pw.l_pos
  have hQ := h.sym
  obtain ⟨h0, h1, h2⟩ := ze_conj hz
  have hre : ∀ y : ℝ, |y| < 1 / rn n → (el e l n y).re = 0 := fun y hy => by
    have e1 : conj (Qm (ze e) l n y) = Qm (ze e) l n y := Complex.conj_eq_iff_im.2 (hQ.real y hy)
    unfold el
    rw [e1]; simp
  refine ⟨one_lt_rn n, fun ζ hζ => ?_, fun a ha b hb he => ?_, ?_, hre, fun ζ hζ hi => ?_⟩
  · obtain ⟨a1, a2⟩ := Qm_big hz hl hζ
    have d1 := (hQ.diff ζ hζ).differentiableAt (isOpen_ball.mem_nhds hζ)
    have d2 := (analyticAt_brL hz hl a1).differentiableAt
    have d3 := (analyticAt_brL hz hl a2).differentiableAt.conj_conj
    rw [Complex.conj_conj] at d3
    exact ((d2.comp ζ d1).sub (d3.comp ζ d1)).differentiableWithinAt
  · simp only at he
    rw [exp_el h ha, exp_el h hb, div_eq_div_iff (den_ne h ha) (den_ne h hb)] at he
    refine hQ.inj ha hb ?_
    have h3 : conj (ze e) - ze e ≠ 0 := fun h4 => h2 (sub_eq_zero.1 h4).symm
    field_simp at he
    have h5 : (conj (ze e) - ze e) * (Qm (ze e) l n a - Qm (ze e) l n b) = 0 := by linear_combination -he
    exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left h3)
  · unfold el
    rw [hQ.zero]; simp [brL]
  · have h3 : ‖Complex.exp (el e l n ζ)‖ < 1 := by
      rw [exp_el_f h hζ]
      have := N24_1Fin.f_mem_D (o := op p e l M c) hz (hQ.up ζ hζ hi)
      exact mem_ball_zero_iff.1 this
    rw [Complex.norm_exp] at h3
    exact Real.exp_lt_one_iff.1 h3

/-- **The chart to the cover.** -/
theorem Frm.cone (h : Frm p e l M c n) {y : Sph} (hy : y ∈ closure half) : coneProjection (Lc (el e l n) y) = mp p e l M c n y := by
  rw [Slt.cone, exp_el_f h (h.slt.mem (mE_mem hy))]; rfl

/-- The logarithm in the closed half disc. -/
theorem el_up (h : Frm p e l M c n) {ζ : ℂ} (hζ : ζ ∈ cdisk 1) :
    el e l n ζ = brL (ze e) l (Qm (ze e) l n ζ) - poleLog (conj (ze e)) (Qm (ze e) l n ζ) := by
  unfold el
  rw [conj_brL h.pw.z_pos h.pw.l_pos (h.im_nonneg hζ)]

end IGBlueprint.Lib.N72_5Fin
