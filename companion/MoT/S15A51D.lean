import MoT.S15A51B
import MoT.S15A51C

/-!
# 15.A51, part D: the rule of the length, and probes near the root

* `rule_model`, `rule_thick`: the rule of the length on the two open rays, for the field `G` and for the thick wedges.
* `probe G R h`: the mean over the arm of a function `G` of the field `h(R ·) + Q log R` on radius one and of the stub of radius one; it is read from
  the field on radius `R` (`probe_read`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A51

variable {γ w : ℝ}

/-! ## The rule of the length -/

theorem rule_thick (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) : ∀ᵐ h ∂thickField γ W, EdgeRule γ hWin {0}ᶜ h :=
  (MoT.Sk03.lem3_1 hγ).2.1 hWin {0}ᶜ _ (flatEdge_half isOpen_compl_singleton) ((MoT.Sk03.text_fields hγ).2.2.2.2.2.1 W hW).2

theorem model_zero : modelH 0 = gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi) := by
  unfold modelH
  have e : (fun G : HField => G + regular hWin fun z => -0 * Real.log ‖z‖) = id := by
    funext G
    simp only [neg_zero, zero_mul, reg_zero, add_zero, id]
  rw [e, Measure.map_id]

theorem rule_model (hγ : γ ∈ Ioo 0 2) : ∀ᵐ h ∂modelH 0, EdgeRule γ hWin {0}ᶜ h := by
  rw [model_zero]
  obtain ⟨x, r, h1, h2, h3⟩ := (MoT.Sk03.text_fields hγ).2.1 _ S03F1.semi_isPin
  exact (MoT.Sk03.lem3_1 hγ).2.1 hWin {0}ᶜ _ (flatEdge_half isOpen_compl_singleton) ⟨x, r, h1, (subset_univ _).trans h2, h3⟩

/-! ## Probes -/

/-- What a probe sees: height `0`, the field `h(R ·) + Q log R` on radius one, the stub of radius one. -/
def seen (γ R : ℝ) (q : HField × Curve) : ℝ × Fld (ballWin hWin 1) × Curve :=
  (0, near 1 (chg γ hWin (mulChart (R : ℂ)) q.1), q.2.stub 1)

/-- The mean of `G` over the arm. -/
def probe (γ w : ℝ) (G : ℝ × Fld (ballWin hWin 1) × Curve → ℝ) (R : ℝ) (h : HField) : ℝ := ∫ c, G (seen γ R (h, c)) ∂arm γ w

variable {G : ℝ × Fld (ballWin hWin 1) × Curve → ℝ} {C R : ℝ}

theorem measurable_seen (hR : 0 < R) : Measurable (seen γ R) :=
  measurable_const.prodMk ((((S11ZG.measurable_near 1).comp (measurable_chg γ (conf_mul_half hR))).comp measurable_fst).prodMk
    ((Lib.N6_3.measurable_stub 1).comp measurable_snd))

/-- A probe is read from the field on radius `R`. -/
theorem probe_read (hγ : γ ∈ Ioo 0 2) (hG : Measurable G) (hC : ∀ x, |G x| ≤ C) (hR : 0 < R) :
    ∃ F : Fld (ballWin hWin R) → ℝ, Measurable F ∧ (∀ k, |F k| ≤ C) ∧ ∀ h, probe γ w G R h = F (near R h) := by
  have := prob_arm hγ w
  have hc : Conf (mulChart (R : ℂ)) (ballWin hWin 1) (ballWin hWin R) := S11ZA.conf_near hR (by rw [mul_one])
  have hm : Measurable fun q : Fld (ballWin hWin R) × Curve => G (0, chg γ (ballWin hWin 1) (mulChart (R : ℂ)) q.1, q.2.stub 1) :=
    hG.comp (measurable_const.prodMk (((measurable_chg γ hc).comp measurable_fst).prodMk ((Lib.N6_3.measurable_stub 1).comp measurable_snd)))
  refine ⟨fun k => ∫ c, G (0, chg γ (ballWin hWin 1) (mulChart (R : ℂ)) k, c.stub 1) ∂arm γ w,
    hm.stronglyMeasurable.integral_prod_right'.measurable, fun k => abs_mean_le _ fun c => hC _, fun h => ?_⟩
  have e : near 1 (chg γ hWin (mulChart (R : ℂ)) h) = chg γ (ballWin hWin 1) (mulChart (R : ℂ)) (near R h) :=
    (S03S2.rest_chg γ (conf_mul_half hR) (S11ZG.ballWin_le hWin 1) h).trans (S03S2.chg_rest γ hc (S11ZG.ballWin_le hWin R) h).symm
  show ∫ c, G (0, near 1 (chg γ hWin (mulChart (R : ℂ)) h), c.stub 1) ∂arm γ w = _
  rw [e]

/-- Probes of two laws differ by at most the distance in total variation on radius `R`. -/
theorem probe_tv (hγ : γ ∈ Ioo 0 2) (hG : Measurable G) (hC0 : 0 < C) (hC : ∀ x, |G x| ≤ C) (hR : 0 < R) (κ ν : Measure HField)
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ν] :
    |∫ h, probe γ w G R h ∂κ - ∫ h, probe γ w G R h ∂ν| ≤ 2 * C * (QuantumZipper.TV.tvDist (κ.map (near R)) (ν.map (near R))).toReal := by
  obtain ⟨F, hF, hb, he⟩ := probe_read (w := w) hγ hG hC hR
  have hn : Measurable (near R : HField → _) := S11ZG.measurable_near R
  have : IsProbabilityMeasure (κ.map (near R)) := inferInstance
  have : IsProbabilityMeasure (ν.map (near R)) := inferInstance
  have h1 := QuantumZipper.TV.abs_integral_sub_le (μ := κ.map (near R)) (ν := ν.map (near R)) (hF.const_mul C⁻¹) fun x => by
    rw [abs_mul, abs_of_pos (inv_pos.2 hC0), inv_mul_le_iff₀ hC0, mul_one]; exact hb x
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hC0), inv_mul_le_iff₀ hC0,
    integral_map hn.aemeasurable hF.aestronglyMeasurable, integral_map hn.aemeasurable hF.aestronglyMeasurable] at h1
  simp only [he]
  linarith

theorem measurable_probe (hγ : γ ∈ Ioo 0 2) (hG : Measurable G) (hC : ∀ x, |G x| ≤ C) (hR : 0 < R) : Measurable (probe γ w G R) := by
  obtain ⟨F, hF, -, he⟩ := probe_read (w := w) hγ hG hC hR
  rw [show probe γ w G R = fun h => F (near R h) from funext he]
  exact hF.comp (S11ZG.measurable_near R)

end MoT.S15A51
