import IGBlueprint.Lib.N79_1FedFam
import IGBlueprint.Lib.N23_1FinFlow

/-!
# `follows_edge` of node 79.1: the path of the cap on the cover

`near_pts`: for a short time after `s` the path of the cap is read by the tips on the cover. `cap_real`: near a point of the cap which is not read
into the earlier path, the inverse map of the time `s` is real on the real line, so `ChartStep` applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {p : PairParameters} {I : AnnularCut} {o : Opening} {x₁ κ κ₀ : ℝ} {r : Radial} {s v : ℝ≥0}

/-- The clause of `cap_near`. -/
def CapNear (κ : ℝ) : Prop := ∀ o : Opening, Opn o → ∀ T : ℂ, 0 ≤ T.im → ‖T - o.a.w‖ < κ →
    ‖o.inv (Complex.exp (Complex.I * T))‖ < o.R ∧ 0 ≤ (o.inv (Complex.exp (Complex.I * T))).im ∧
      (T.im = 0 → (o.inv (Complex.exp (Complex.I * T))).im = 0) ∧ o.f (o.inv (Complex.exp (Complex.I * T))) = Complex.exp (Complex.I * T) ∧
      capT o (o.inv (Complex.exp (Complex.I * T))) = T

/-- The path of the cap at a radial time. -/
def zP (o : Opening) (r : Radial) (s v : ℝ≥0) : ℂ := o.inv ((r.rest s).tip v)

theorem tip_step (hA : AllGen r.W) (v : ℝ≥0) :
    radialCoverTip r.W (s + v) = radialCoverInv r.W s (radialCoverTip (r.rest s).W v) := by
  have := N23_1Fin.coverTip_step hA (u := s) (v := s + v) le_self_add
  rwa [add_tsub_cancel_left] at this

theorem near_pts (hn : CapNear κ) (hA : AllGen r.W) (ho : Opn o) (hw : o.a.w = r.W s) (h : N24_1Fin.Reg o (r.rest s))
    (hκ : 0 < κ₀) (h80 : κ₀ ≤ 1/80) (h61 : 61 * κ₀ < κ) (hv : (v : ℝ) ≤ κ₀^2) (hosc : ∀ u ≤ v, |r.W (s + u) - r.W s| ≤ κ₀) :
    ‖zP o r s v‖ < o.R ∧ 0 ≤ (zP o r s v).im ∧ ((radialCoverTip (r.rest s).W v).im = 0 → (zP o r s v).im = 0) ∧
      o.f (zP o r s v) = (r.rest s).tip v ∧ capT o (zP o r s v) = radialCoverTip (r.rest s).W v ∧
      0 ≤ (radialCoverTip (r.rest s).W v).im := by
  have h0 : (r.rest s).W 0 = r.W s := by show r.W (s + 0) = _; rw [add_zero]
  have h1 := N23_1.radialCoverTip_small h.cont (h.gen v) hκ h80 hv fun u hu => by rw [h0]; exact hosc u hu
  have h2 : 0 ≤ (radialCoverTip (r.rest s).W v).im := N23_1Fin.radialCoverTip_im_nonneg' hA s v
  have h3 := hn o ho _ h2 (by rw [hw, ← h0]; exact h1.trans_lt h61)
  rw [N23_1.radialCoverTip_exp h.cont (h.gen v)] at h3
  exact ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2, h2⟩

/-- **The inverse map is real near a fresh point.** -/
theorem cap_real (hr : Rn p I r) (hv : o.valid) (ha : o.a = r.atCut (refWord p I) s) (hx : |x₁| < o.R)
    (hoff : OffT r s (radialCoverInv r.W s (capT o x₁))) : ∀ᶠ x : ℝ in 𝓝 x₁, (radialCoverInv r.W s (capT o x)).im = 0 := by
  have hA := hr.run.gen
  have hR := hv.2.1
  rw [cut_word] at ha
  have haw : o.a.w = r.W s := by rw [ha]; rfl
  have hxR : ∀ᶠ x : ℝ in 𝓝 x₁, |x| < 3 * o.R := (continuous_abs.continuousAt).eventually_lt_const (by linarith)
  set β : ℝ → ℝ := fun x => (o.lift x).im with hβ
  have hβc : ContinuousAt β x₁ := by
    have h1 := (N24_1.opening_log_specs o hR hv.2.2.1).1.1.continuousOn
    have h2 : ContinuousAt o.lift (x₁ : ℂ) := h1.continuousAt (isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith))
    exact Complex.continuous_im.continuousAt.comp (h2.comp Complex.continuous_ofReal.continuousAt)
  have hcap : ∀ x : ℝ, |x| < 3 * o.R → capT o x = (β x : ℂ) := fun x hx => capT_real hv hx
  have hoffn : ∀ᶠ x : ℝ in 𝓝 x₁, OffT r s (radialCoverInv r.W s (β x)) := by
    have hK : IsClosed (radialTip r.W '' Icc 0 s) := by
      have hct : Continuous (radialTip r.W) := by
        have : radialTip r.W = fun t : ℝ≥0 => Complex.exp (Complex.I * radialCoverTip r.W t) := funext fun t => (hr.exp t).symm
        rw [this]; exact Complex.continuous_exp.comp (continuous_const.mul hr.cont)
      exact (isCompact_Icc.image hct).isClosed
    have hcc : ContinuousAt (fun x : ℝ => Complex.exp (Complex.I * radialCoverInv r.W s (β x))) x₁ := by
      have h1 : Continuous fun u : ℝ => radialCoverInv r.W s u := N80_3Fin.Loc.cont_real hA s
      exact (Complex.continuous_exp.comp (continuous_const.mul h1)).continuousAt.comp hβc
    have h2 : Complex.exp (Complex.I * radialCoverInv r.W s (β x₁)) ∉ radialTip r.W '' Icc 0 s := by
      rintro ⟨u, hu, e⟩
      rw [hcap _ (by linarith)] at hoff
      exact (offT_iff hr.exp _).1 hoff u hu.2 e.symm
    filter_upwards [hcc.eventually_mem (hK.isOpen_compl.mem_nhds h2)] with x hx
    exact (offT_iff hr.exp _).2 fun u hu e => hx ⟨u, ⟨zero_le, hu⟩, e.symm⟩
  filter_upwards [hxR, hoffn] with x a1 a2
  rw [hcap x a1]
  obtain ⟨⟨b1, b2⟩, -, -⟩ := cap_side hR hv.2.2.1 a1
  have hp1 := (N24_1.opening_pivot_spec o (by linarith [hv.2.2.1])).1
  rw [haw] at b1 b2
  have hT : fullTurn = 2 * π := rfl
  rw [hT] at b1 hp1
  have c1 : r.W s - 2 * π ≤ β x := by linarith [hp1.1]
  have c2 : β x ≤ r.W s + 2 * π := by linarith [hp1.2]
  have : ∃ b : ℝ, radialCoverInv r.W s (β x) = b := by
    rcases le_total (β x) (r.V 0 s) with h | h
    · obtain ⟨b, e, -⟩ := back_left' hr.run a2 c1 h; exact ⟨b, e⟩
    rcases le_total (β x) (r.W s) with h' | h'
    · obtain ⟨b, e, -⟩ := back_left hr.run a2 h h'; exact ⟨b, e⟩
    rcases le_total (β x) (r.V 0 s + 2 * π) with h'' | h''
    · obtain ⟨b, e, -⟩ := back_right hr.run a2 h' h''; exact ⟨b, e⟩
    · obtain ⟨b, e, -⟩ := back_right' hr.run a2 h'' c2; exact ⟨b, e⟩
  obtain ⟨b, e⟩ := this
  rw [e, Complex.ofReal_im]

end IGBlueprint.Lib.N79_1Fed
