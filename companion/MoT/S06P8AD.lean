import MoT.S06P8AB
import MoT.S04B2
import MoT.S04J1A

/-!
# 6.P8a, part D: the mass of the beads which reach a level, and the law of one mark

By 4.B2f (`S04J1.bead_first_hit`), the change of section `slide_rad` and the shape of the beads (`S06P8AB`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P8A

open Anc6 Sk06 S04B2

variable {γ c : ℝ}

theorem ae_level (γ c ρ : ℝ) : beadOf γ c 2 ⁻¹' level γ ρ =ᵐ[beadSample c] {q | ρ ≤ q.2} := by
  filter_upwards [ae_sample c] with q hq
  have h := congrArg Prod.snd (shape_bead γ c hq.1 hq.2)
  exact propext (by show ρ ≤ peak γ _ ↔ ρ ≤ q.2; rw [show peak γ (beadOf γ c 2 q) = q.2 from h])

/-- The mass of the beads which reach `ρ`. -/
theorem bead_level (γ : ℝ) (hc : 0 < c) (ρ : ℝ) : beadMeasure γ c (level γ ρ) = ENNReal.ofReal (Real.exp (-(c * ρ))) := by
  rw [beadMeasure, Measure.map_apply_of_aemeasurable (aemeasurable_bead γ c) (measurableSet_level γ ρ), measure_congr (ae_level γ c ρ),
    show {q : (TwoSided × HField) × ℝ | ρ ≤ q.2} = univ ×ˢ Ici ρ by ext; simp, Measure.prod_prod, measure_univ, one_mul, mass_ge two_pos hc]
  congr 3; ring

/-- The path after the first hit is continuous. -/
theorem ae_firstDown (hc : 0 < c) (ρ : ℝ) : ∀ᵐ p ∂fieldSample hWin latH, (Anc.toR (Anc.firstDown 2 c ρ p.1) : ℝ → ℝ) = Anc.firstDown 2 c ρ p.1 := by
  have h : ∀ᵐ b ∂twoSided, (Anc.toR (Anc.firstDown 2 c ρ b) : ℝ → ℝ) = Anc.firstDown 2 c ρ b := by
    filter_upwards [ae_twoSided two_pos hc] with b hb
    have h1 : (fd 2 c b).1 0 = 0 := by
      show 0 + √2 * -b.1 0 + c * ((0 : ℝ≥0) : ℝ) = 0
      simp [hb.1]
    rw [toR_firstDown ρ hb.1 hb.2.2.1]
    funext x
    rcases le_or_gt 0 x with hx | hx
    · rw [two_right hb.2.2.1 hx, Anc.firstDown, ite_eq_left hx]
      show ρ - (0 + √2 * -b.1 x.toNNReal + c * (x.toNNReal : ℝ)) = _
      rw [Real.coe_toNNReal x hx]; ring
    · rw [two_left h1 hx.le, Anc.firstDown, ite_eq_right (not_le.2 hx)]; rfl
  exact Measure.quasiMeasurePreserving_fst.ae h

theorem aemeasurable_pair (hc : 0 < c) (ρ : ℝ) :
    AEMeasurable (fun p : TwoSided × HField => (Anc.toR (Anc.firstDown 2 c ρ p.1), p.2)) (fieldSample hWin latH) := by
  have h : ∀ᵐ b ∂twoSided, Anc.toR (Anc.firstDown 2 c ρ b) = two ρ (fd 2 c b) :=
    (ae_twoSided two_pos hc).mono fun b hb => toR_firstDown ρ hb.1 hb.2.2.1
  have hm : Measurable fun p : TwoSided × HField => (two ρ (fd 2 c p.1), p.2) :=
    ((continuous_two ρ).measurable.comp ((mp_fd 2 c).measurable.comp measurable_fst)).prodMk measurable_snd
  have h' : ∀ᵐ p ∂fieldSample hWin latH, Anc.toR (Anc.firstDown 2 c ρ p.1) = two ρ (fd 2 c p.1) := Measure.quasiMeasurePreserving_fst.ae h
  exact hm.aemeasurable.congr (h'.mono fun p hp => Prod.ext hp.symm rfl)

/-- `Q_ρ` through the Borel map `glue`. -/
theorem hitLaw_ae (γ : ℝ) (hc : 0 < c) (ρ : ℝ) : (fun p : TwoSided × HField => toStrip γ (radField γ (Anc.firstDown 2 c ρ p.1) p.2)) =ᵐ[fieldSample hWin latH]
    fun p => glue γ (Anc.toR (Anc.firstDown 2 c ρ p.1), p.2) :=
  (ae_firstDown hc ρ).mono fun p hp => by
    show _ = toStrip γ (radField γ (Anc.toR (Anc.firstDown 2 c ρ p.1) : ℝ → ℝ) p.2)
    rw [hp]

/-- **6.P8a (1).** -/
theorem aemeasurable_hit (γ : ℝ) (hc : 0 < c) (ρ : ℝ) :
    AEMeasurable (fun p : TwoSided × HField => toStrip γ (radField γ (Anc.firstDown 2 c ρ p.1) p.2)) (fieldSample hWin latH) :=
  ((measurable_glue γ).comp_aemeasurable (aemeasurable_pair hc ρ)).congr (hitLaw_ae γ hc ρ).symm

/-- **The law of one mark.** -/
theorem map_atHit (γ : ℝ) (hc : 0 < c) (ρ : ℝ) :
    ((beadMeasure γ c).restrict (level γ ρ)).map (atHit γ ρ) = ENNReal.ofReal (Real.exp (-(c * ρ))) • hitLaw γ c ρ := by
  have hb := aemeasurable_bead γ c
  have h1 : (beadMeasure γ c).restrict (level γ ρ) = ((beadSample c).restrict {q | ρ ≤ q.2}).map (beadOf γ c 2) := by
    rw [beadMeasure, Measure.restrict_map_of_aemeasurable hb (measurableSet_level γ ρ), Measure.restrict_congr_set (ae_level γ c ρ)]
  obtain ⟨m1, m2⟩ := S04J1.bead_first_hit Anc.Lat.strip hc ρ
  have h2 : (fun q => atHit γ ρ (beadOf γ c 2 q)) =ᵐ[(beadSample c).restrict {q | ρ ≤ q.2}] fun q =>
      glue γ (Anc.seenFrom (fun x => q.2 + hat 2 c q.1.1 x) q.1.2 (Anc.firstTime (fun x => q.2 + hat 2 c q.1.1 x) ρ) 0) := by
    have a1 := ae_of_ae_map hb (ae_reaches γ hc ρ)
    filter_upwards [ae_restrict_of_ae (ae_sample c), ae_restrict_of_ae a1, ae_restrict_of_ae (ae_level γ c ρ).mem_iff,
      ae_restrict_mem (measurableSet_le measurable_const measurable_snd)] with q hq a2 a3 a4
    obtain ⟨b1, b2⟩ := rad_bead γ c hq.1 hq.2
    have hX : Continuous (exc 2 c (q.1.1, q.2)) := by rw [← b2]; exact b1.continuous 0
    rw [← a2.2 (a3.2 a4)]
    unfold recenter
    rw [S06O3.mode_eq b1 0]
    show slide (Anc.firstTime (rad γ (beadOf γ c 2 q)) ρ) (toStrip γ (radField γ (exc 2 c (q.1.1, q.2)) q.1.2)) = _
    rw [b2, slide_rad γ _ hX]
    have e : (Anc.toR (fun x => exc 2 c (q.1.1, q.2) (Anc.firstTime (exc 2 c (q.1.1, q.2)) ρ + x) - 0) : ℝ → ℝ) =
        fun x => exc 2 c (q.1.1, q.2) (Anc.firstTime (exc 2 c (q.1.1, q.2)) ρ + x) := by
      funext x
      have hc' : Continuous fun x => exc 2 c (q.1.1, q.2) (Anc.firstTime (exc 2 c (q.1.1, q.2)) ρ + x) - 0 :=
        (hX.comp (continuous_const.add continuous_id)).sub continuous_const
      exact (toR_apply hc' x).trans (sub_zero _)
    conv_lhs => rw [← e]
    rfl
  rw [h1, AEMeasurable.map_map_of_aemeasurable (measurable_atHit γ ρ).aemeasurable (hb.mono_measure Measure.restrict_le_self)]
  refine (Measure.map_congr h2).trans ?_
  have h3 := AEMeasurable.map_map_of_aemeasurable (measurable_glue γ).aemeasurable m1
  refine h3.symm.trans ?_
  have h4 := AEMeasurable.map_map_of_aemeasurable (measurable_glue γ).aemeasurable (aemeasurable_pair hc ρ)
  have h5 : (fieldSample hWin latH).map (glue γ ∘ fun p => (Anc.toR (Anc.firstDown 2 c ρ p.1), p.2)) = hitLaw γ c ρ :=
    (Measure.map_congr (hitLaw_ae γ hc ρ)).symm
  rw [m2, Measure.map_smul _ (measurable_glue γ).aemeasurable, h4, h5, show 2 * c * ρ / 2 = c * ρ by ring]

/-- The same for the normalized measure. -/
theorem map_cond (γ : ℝ) (hc : 0 < c) (ρ : ℝ) : (cond (beadMeasure γ c) (level γ ρ)).map (atHit γ ρ) = hitLaw γ c ρ := by
  rw [ProbabilityTheory.cond, Measure.map_smul _ (measurable_atHit γ ρ).aemeasurable, map_atHit γ hc, bead_level γ hc, smul_smul,
    ENNReal.inv_mul_cancel (by simpa using Real.exp_pos _) ENNReal.ofReal_ne_top, one_smul]

end MoT.S06P8A
