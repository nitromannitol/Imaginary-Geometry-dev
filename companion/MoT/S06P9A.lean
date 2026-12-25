import MoT.S06O3
import MoT.SRO5A
import MoT.SrfOpen
import MoT.Anc6EDef
import MoT.S06O2R

/-!
# 6.P9, part A: a component and its bead in the sample

* `bead_slide`: a translated strip field is the same bead; `strip_of_bead`: the field on the strip read from an equal bead of the half-plane;
* `area_strip`, `size_dl`: the total area on the strip and the four sizes do not depend on the chart, for a field with the rules of 3.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P9

open Anc6

variable {γ : ℝ}

/-- The dilated field. -/
def dl (γ s : ℝ) (h : HField) : HField := chg γ hWin (mulChart (s : ℂ)) h

theorem of_eq_iff (h h' : HField) : Bead.of γ h = Bead.of γ h' ↔ ∃ s : ℝ, 0 < s ∧ h' = dl γ s h := by
  refine (DBead.mk_eq_iff γ _ _).trans ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, congrArg Prod.fst e⟩, fun ⟨a, ha, e⟩ => ⟨a, ha, Prod.ext e (funext fun i => i.elim0)⟩⟩

/-! ## Charts -/

theorem conf_exp : Conf Complex.exp quantumStrip hWin := S06O2.conf_exp

theorem conf_log : Conf Complex.log hWin quantumStrip where
  diff z hz := (Complex.differentiableAt_log (Or.inr (ne_of_gt hz))).differentiableWithinAt
  inj z hz w hw e := by
    have h0 : ∀ z ∈ points hWin, z ≠ 0 := fun z hz h => by
      have : 0 < z.im := hz
      simp [h] at this
    rw [← Complex.exp_log (h0 z hz), ← Complex.exp_log (h0 w hw), e]
  maps z hz := by
    have hz' : 0 < z.im := hz
    have e := Complex.log_im z
    refine S06O2.mem_strip.2 ?_
    rw [e]
    exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz'.le) fun h => hz'.ne' ((Complex.arg_eq_zero_iff.1 h.symm).2),
      lt_of_le_of_ne (Complex.arg_le_pi z) fun h => hz'.ne' ((Complex.arg_eq_pi_iff.1 h).2)⟩

theorem im_of_mem {z : ℂ} (hz : z ∈ points quantumStrip) : 0 < z.im ∧ z.im < π := S06O2.mem_strip.1 hz

theorem conf_add (c : ℝ) : Conf (fun z : ℂ => z + c) quantumStrip quantumStrip where
  diff := (differentiable_id.add_const _).differentiableOn
  inj _ _ _ _ e := add_right_cancel e
  maps z hz := by
    have h := (S06O3.mem_shift (z := z + c) c).1
    rw [add_sub_cancel_right] at h
    exact h hz

theorem slide_eq_chg (γ c : ℝ) (H : Fld quantumStrip) : slide c H = chg γ quantumStrip (fun z : ℂ => z + c) H := by
  unfold slide S03F1.comp chg
  congr 1
  funext z
  simp [corr]

theorem chg_slide (γ c : ℝ) {U : Window} {F : ℂ → ℂ} (hF : Conf F quantumStrip U) (h : Fld U) :
    slide c (chg γ quantumStrip F h) = chg γ quantumStrip (fun z => F (z + c)) h := by
  rw [slide_eq_chg γ, chg_comp γ hF (conf_add c)]; rfl

theorem toStrip_ofStrip (γ : ℝ) (K : Fld quantumStrip) : toStrip γ (ofStrip γ K) = K := by
  unfold toStrip ofStrip
  rw [chg_comp γ conf_log conf_exp]
  conv_rhs => rw [← chg_id γ K]
  refine SRO5.chg_congr γ K fun z hz => ?_
  have hz' := im_of_mem hz
  exact Complex.log_exp (by linarith [Real.pi_pos]) hz'.2.le

theorem ofStrip_toStrip (γ : ℝ) (h : HField) : ofStrip γ (toStrip γ h) = h := by
  unfold toStrip ofStrip
  rw [chg_comp γ conf_exp conf_log]
  conv_rhs => rw [← chg_id γ h]
  refine SRO5.chg_congr γ h fun z hz => Complex.exp_log fun h => ?_
  have : 0 < z.im := hz
  simp [h] at this

theorem toStrip_dl (γ : ℝ) {s : ℝ} (hs : 0 < s) (h : HField) : toStrip γ (dl γ s h) = slide (Real.log s) (toStrip γ h) := by
  unfold toStrip dl
  rw [chg_slide γ _ conf_exp, chg_comp γ (conf_mul_half hs) conf_exp]
  refine SRO5.chg_congr γ h fun z _ => ?_
  show (s : ℂ) * Complex.exp z = Complex.exp (z + (Real.log s : ℝ))
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hs, mul_comm]

/-- A translation of the strip is a dilation of the half-plane. -/
theorem ofStrip_slide (γ c : ℝ) (h : HField) : ofStrip γ (slide c (toStrip γ h)) = dl γ (Real.exp c) h := by
  have := toStrip_dl γ (Real.exp_pos c) h
  rw [Real.log_exp] at this
  rw [← this, ofStrip_toStrip]

theorem bead_slide {K : Fld quantumStrip} {h : HField} {c : ℝ} (e : K = slide c (toStrip γ h)) : Bead.of γ (ofStrip γ K) = Bead.of γ h := by
  rw [e, ofStrip_slide]
  exact ((of_eq_iff _ _).2 ⟨_, Real.exp_pos c, rfl⟩).symm

/-- The field on the strip, from the equality of the beads. -/
theorem strip_of_bead {K : Fld quantumStrip} {h : HField} (e : Bead.of γ (ofStrip γ K) = Bead.of γ h) :
    ∃ s : ℝ, 0 < s ∧ ofStrip γ K = dl γ s h ∧ K = slide (Real.log s) (toStrip γ h) := by
  obtain ⟨s, hs, e⟩ := (of_eq_iff _ _).1 e.symm
  exact ⟨s, hs, e, by rw [← toStrip_dl γ hs, ← e, toStrip_ofStrip]⟩

/-! ## Sizes -/

theorem qArea_compl {U : Window} (h : Fld U) : qArea γ h (points U)ᶜ = 0 := by
  unfold qArea
  split_ifs with H
  · exact H.choose_spec.1
  · simp

theorem qArea_points {U : Window} (h : Fld U) : qArea γ h univ = qArea γ h (points U) := by
  refine le_antisymm ?_ (measure_mono (subset_univ _))
  rw [← union_compl_self (points U)]
  exact (measure_union_le _ _).trans (by rw [qArea_compl, add_zero])

/-- The total area does not change under a chart onto the half-plane. -/
theorem area_onto {h : HField} (H : AreaReadings γ h) {V : Window} {ψ : ℂ → ℂ} (hψ : Conf ψ V hWin) (ho : points hWin ⊆ ψ '' points V) :
    qArea γ (chg γ V ψ h) univ = qArea γ h univ := by
  rw [qArea_points, qArea_points, H.chart V ψ hψ _ subset_rfl V.isOpen.measurableSet, ho.antisymm' hψ.maps.image_subset]

theorem mul_onto {s : ℝ} (hs : 0 < s) : points hWin ⊆ mulChart (s : ℂ) '' points hWin := fun z hz => by
  have hz' : 0 < z.im := hz
  refine ⟨((s⁻¹ : ℝ) : ℂ) * z, ?_, ?_⟩
  · show 0 < (((s⁻¹ : ℝ) : ℂ) * z).im
    rw [Complex.im_ofReal_mul]; positivity
  · show (s : ℂ) * (((s⁻¹ : ℝ) : ℂ) * z) = z
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_mul]

theorem area_dl {h : HField} (H : AreaReadings γ h) {s : ℝ} (hs : 0 < s) : qArea γ (dl γ s h) univ = qArea γ h univ :=
  area_onto H (conf_mul_half hs) (mul_onto hs)

/-- The area on the strip. -/
theorem area_strip {h : HField} (H : AreaReadings γ h) {s : ℝ} (hs : 0 < s) : qArea γ (toStrip γ (dl γ s h)) univ = qArea γ h univ := by
  unfold toStrip dl
  rw [chg_comp γ (conf_mul_half hs) conf_exp]
  refine area_onto H ((conf_mul_half hs).comp conf_exp) fun z hz => ?_
  obtain ⟨w, hw, rfl⟩ := mul_onto hs hz
  refine ⟨Complex.log w, conf_log.maps hw, ?_⟩
  show mulChart (s : ℂ) (Complex.exp (Complex.log w)) = _
  rw [Complex.exp_log fun h => ?_]
  have : 0 < w.im := hw
  simp [h] at this

theorem bank_dl {h : HField} (H : LengthReadings γ h) {s : ℝ} (hs : 0 < s) (σ : Side) : bankTotal γ (dl γ s h) σ = bankTotal γ h σ := by
  have h3 : MeasurableSet σ.ray := (measurable_const_mul σ.sign measurableSet_Ioi : MeasurableSet ((fun x : ℝ => σ.sign * x) ⁻¹' Ioi 0))
  have hmem : ∀ x, x ∈ σ.ray ↔ 0 < σ.sign * x := fun x => Iff.rfl
  rw [bankTotal_eq, bankTotal_eq]
  have h1 := H.chart (mulChart (s : ℂ)) (conf_mul_half hs) {0}ᶜ isOpen_compl_singleton (fun x => s * x) (fun x hx => ⟨mul_ne_zero hs.ne' hx, ?_⟩)
    σ.ray (fun x hx h0 => ?_) h3
  · show qLenOn γ {0}ᶜ _ σ.ray = _
    rw [show dl γ s h = chg γ hWin (mulChart (s : ℂ)) h from rfl, h1]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hmem] at hy ⊢
      show 0 < σ.sign * (s * y)
      rw [mul_left_comm]; positivity
    · intro hx
      rw [hmem] at hx
      refine ⟨s⁻¹ * x, ?_, mul_inv_cancel_left₀ hs.ne' x⟩
      rw [hmem, mul_left_comm]; positivity
  · have hc : Continuous (mulChart (s : ℂ)) := continuous_const.mul continuous_id
    have := (hc.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := points hWin))
    simpa [mulChart] using this
  · rw [hmem, h0] at hx
    simp at hx

/-- The lifetime is unchanged, for every field. -/
theorem life_dl (h : HField) {s : ℝ} (hs : 0 < s) : Size.life.of γ (dl γ s h) = Size.life.of γ h := by
  show ∫⁻ x : ℝ, _ = ∫⁻ x : ℝ, _
  simp only [toStrip_dl γ hs, S06O3.mode_slide]
  exact lintegral_add_right_eq_self (fun x => ENNReal.ofReal (γ ^ 2 / 2 * Real.exp (γ * mode 0 (toStrip γ h) x))) (Real.log s)

/-- **The four sizes do not depend on the chart.** -/
theorem size_dl {h : HField} (H : AreaReadings γ h) (H' : LengthReadings γ h) {s : ℝ} (hs : 0 < s) (m : Size) :
    m.of γ (dl γ s h) = m.of γ h := by
  cases m with
  | area => exact area_dl H hs
  | bank σ => exact bank_dl H' hs σ
  | life => exact life_dl h hs

end MoT.S06P9
