import MoT.S06P6G
import MoT.S06O2X

/-!
# P6, part H: the bead at its first hit of `r`, read from the same data
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P6

open Anc6 S03F3 S03F5 Sk06 S03F1 S04B2 S04L2

/-! ## The bead -/

/-- The bead at its first hit of `r`, on the strip. -/
def beadFld (c r : ℝ) (q : TwoSided × HField) : Fld quantumStrip :=
  S03F1.comp quantumStrip Complex.exp q.2 + regular quantumStrip fun z => two r (fd 2 c q.1) z.re

theorem measurable_beadFld (c r : ℝ) : Measurable (beadFld c r) := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  have h1 : Measurable fun q : TwoSided × HField => S03F1.comp quantumStrip Complex.exp q.2 φ :=
    (S06O2.measurable_pairing φ).comp ((S03F1.measurable_comp S06O2.conf_exp).comp measurable_snd)
  have h2 : Measurable fun q : TwoSided × HField => ∫ z, two r (fd 2 c q.1) z.re * φ z := by
    have h3 : Measurable fun p : (HalfPath × HalfPath) × ℂ => two r p.1 p.2.re * φ p.2 := by
      have hc : Continuous fun p : (HalfPath × HalfPath) × ℂ => two r p.1 p.2.re * φ p.2 := by
        have h4 := φ.continuous
        have h5 : Continuous fun p : (HalfPath × HalfPath) × ℂ => two r p.1 p.2.re :=
          (continuous_eval : Continuous fun q : C(ℝ, ℝ) × ℝ => q.1 q.2).comp (((continuous_two r).comp continuous_fst).prodMk (Complex.continuous_re.comp continuous_snd))
        exact h5.mul (h4.comp continuous_snd)
      exact hc.measurable
    exact h3.stronglyMeasurable.integral_prod_right'.measurable.comp ((mp_fd 2 c).measurable.comp measurable_fst)
  have e : (fun q : TwoSided × HField => beadFld c r q φ) = fun q => S03F1.comp quantumStrip Complex.exp q.2 φ + ∫ z, two r (fd 2 c q.1) z.re * φ z := by
    funext q
    show S03F1.comp quantumStrip Complex.exp q.2 φ + regular quantumStrip _ φ = _
    rw [S06O2.regular_eval (by fun_prop)]
  rw [e]; exact h1.add h2

theorem two_eq {c r : ℝ} {b : TwoSided} (h0 : b.1 0 = 0) (h1 : cp 2 c b.2.1 0 = 0) : Anc.firstDown 2 c r b = two r (fd 2 c b) := by
  have h0' : (fd 2 c b).1 0 = 0 := by
    show 0 + √2 * -b.1 0 + c * ((0 : ℝ≥0) : ℝ) = 0
    simp [h0]
  funext x
  unfold Anc.firstDown
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, two_right h1 hx]
    show _ = r - (0 + √2 * -b.1 x.toNNReal + c * (x.toNNReal : ℝ))
    rw [Real.coe_toNNReal x hx]; ring
  · rw [ite_eq_right hx, two_left h0' (not_le.1 hx).le]; rfl

theorem ae_beadFld (γ : ℝ) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    (fun q : TwoSided × HField => toStrip γ (radField γ (Anc.firstDown 2 c r q.1) q.2)) =ᵐ[fieldSample hWin latH] beadFld c r := by
  filter_upwards [(measurePreserving_fst (μ := twoSided) (ν := gaussField hWin latH)).quasiMeasurePreserving.ae (ae_twoSided two_pos hc)] with q hq
  rw [two_eq hq.1 hq.2.2.1]
  exact S06O2.chg_radField (two r (fd 2 c q.1)).continuous γ q.2

theorem hitLaw_eq (γ : ℝ) {c : ℝ} (hc : 0 < c) (r : ℝ) : hitLaw γ c r = (fieldSample hWin latH).map (beadFld c r) := Measure.map_congr (ae_beadFld γ hc r)

/-- The data of the bead, seen from `l` before the hit; `Ψ` reads the modes. -/
def dataB (Ψ : HField → ℕ → C(ℝ, ℝ)) (c a l : ℝ) (q : TwoSided × HField) : RadData × ModeData :=
  (beadData c a q.1, fun n => statMode (n + 1) (-l) (Ψ q.2 n))

/-- **The bead is read from its data by the same rule.** -/
theorem bead_vals {Ψ : HField → ℕ → C(ℝ, ℝ)} {c a r : ℝ} {l : ℝ≥0} {q : TwoSided × HField} (h0 : q.1.1 0 = 0) (h1 : cp 2 c q.1.2.1 0 = 0)
    (hY : CosSeries (Ψ q.2) q.2) (hl : l ≤ (dataB Ψ c a l q).1.1.1) (φ : Test (farStrip l)) :
    restrictField (farStrip l) (beadFld c r q) φ = vals r l φ (dataB Ψ c a l q) := by
  have hle := far_le (l : ℝ)
  have e1 : restrictField (farStrip l) (S03F1.comp quantumStrip Complex.exp q.2) = S03F1.comp (farStrip l) Complex.exp q.2 := by
    rw [← Lib.N21_2.pullAdd_id_restrict hle]
    have h2 := Lib.N4_6FieldCompose.pullAdd_comp (U := hWin) (V := quantumStrip) (W := farStrip l) (f := Complex.exp) (g := id)
      (a := fun _ => (0 : ℝ)) (b := fun _ => (0 : ℝ)) S06O2.conf_exp.diff S06O2.conf_exp.inj S06O2.conf_exp.maps continuousOn_const
      differentiableOn_id (injOn_id _) (show MapsTo id (points (farStrip l)) (points quantumStrip) from hle) continuousOn_const q.2
    refine h2.trans ?_
    show pullAdd _ _ _ _ = pullAdd _ _ _ _
    congr 1; funext z; simp
  have hc : ContinuousOn (fun z : ℂ => two r (fd 2 c q.1) z.re) (points quantumStrip) := by fun_prop
  have h3 := (stat_sum (V := farStrip l) (points_far l).subset hY φ).tsum_eq
  have h4 : regular quantumStrip (fun z => two r (fd 2 c q.1) z.re) (asTest quantumStrip φ) = valR r φ (dataB Ψ c a l q).1 := by
    rw [S06O2.regular_eval hc]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [Lib.N4_7.asTest_apply hle]
    by_cases hz : φ z = 0
    · simp [hz]
    have hz1 := test_mem φ hz
    rw [points_far] at hz1
    have hl' : (l : ℝ) ≤ ((dataB Ψ c a l q).1.1.1 : ℝ) := NNReal.coe_le_coe.2 hl
    congr 1
    rw [← two_eq h0 h1]
    exact radOf_bead h0 h1 (by have := hz1.2; show -((dataB Ψ c a l q).1.1.1 : ℝ) ≤ _; linarith)
  rw [Lib.N2_3R.restrictField_apply hle]
  show S03F1.comp quantumStrip Complex.exp q.2 _ + regular quantumStrip _ _ = valR r φ _ + ∑' n, _
  rw [h4, ← Lib.N2_3R.restrictField_apply hle, e1, add_comm]
  congr 1
  exact h3.symm

end MoT.S06P6
