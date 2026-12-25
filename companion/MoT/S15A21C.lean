import IGBlueprint.Lib.N72_4FinPrbClk
import MoT.S15A21A

/-!
# 15.A21, the law for every `x > 0`

`chordal_point`: `Q_x` is the image of the chord of `armWord` under `z ↦ x z/(1+z)`. `image_law`: the image of `Q_x` under `toContact x` is that
chord (first clause of 15.A3). `point_facts`: the statement of 15.A21 for every `x > 0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A21

open MoT.Sk15 MoT.Anc

attribute [-instance] IGBlueprint.curveTopology

variable {γ w x : ℝ}

/-- `z ↦ x z/(1+z)`, the inverse of `toContact x`. -/
def ofContact (x : ℝ) : SphereMap := dilation x ∘ targetMap 1

theorem continuous_ofContact (hx : 0 < x) : Continuous (ofContact x) :=
  (N61_1.continuous_dilation hx.ne').comp (N33_1Fin.continuous_targetMap one_ne_zero)

theorem injective_ofContact (hx : 0 < x) : Function.Injective (ofContact x) :=
  (N61_1.dilation_injective hx.ne').comp (N33_1FinBd.mob_target one_ne_zero).bij.1

/-- **`Q_x` is the image of the chord of the arm**, for every `x > 0`. -/
theorem chordal_point (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hx : 0 < x) :
    chordal (γ ^ 2) (pointWord w x) = (chordal (γ ^ 2) (armWord γ w)).map fun c => c.map (ofContact x) := by
  have h1 := N61_1.continuous_dilation hx.ne'
  have h2 := N33_1Fin.continuous_targetMap (one_ne_zero (α := ℝ))
  rw [point_wdil, N61_1.chordal_wdil' (flowing_sq hγ).1 (point_ordered w one_pos) hx, chordal_point_one hγ hw hw',
    Measure.map_map (N61_1.measurable_cmap h1) (N61_1.measurable_cmap h2)]
  exact congrArg (fun f => Measure.map f _) (funext fun c => N61_1.map_comp_curve h2 h1 c)

/-- `toContact x` is a homography: `z ↦ z/x`, then `z ↦ z/(1-z)`. -/
theorem toContact_eq (hx : 0 < x) : toContact x = targetMap (-1) ∘ dilation x⁻¹ := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  funext q
  cases q using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show (if z = (x : ℂ) then pole else pt (z / (x - z))) =
      if ((x⁻¹ : ℝ) : ℂ) * z = -((-1 : ℝ) : ℂ) then pole else pt (((-1 : ℝ) : ℂ) * (((x⁻¹ : ℝ) : ℂ) * z) / (((-1 : ℝ) : ℂ) + ((x⁻¹ : ℝ) : ℂ) * z))
    push_cast
    rw [neg_neg]
    by_cases h : z = x
    · rw [ite_eq_left h, ite_eq_left (by rw [h, inv_mul_cancel₀ hx'])]
    · have h1 : (x : ℂ)⁻¹ * z ≠ 1 := fun e => h (by rw [← one_mul z, ← mul_inv_cancel₀ hx', mul_assoc, e, mul_one])
      rw [ite_eq_right h, ite_eq_right h1]
      have h2 : (x : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm h)
      have h3 : (-1 : ℂ) + (x : ℂ)⁻¹ * z ≠ 0 := fun e => h1 (by linear_combination e)
      refine congrArg pt ((div_eq_div_iff h2 h3).2 ?_)
      field_simp
      ring

theorem continuous_toContact (hx : 0 < x) : Continuous (toContact x) := by
  rw [toContact_eq hx]
  exact (N33_1Fin.continuous_targetMap (neg_ne_zero.2 one_ne_zero)).comp (N61_1.continuous_dilation (inv_ne_zero hx.ne'))

theorem toContact_ofContact (hx : 0 < x) : toContact x ∘ ofContact x = id := by
  funext q
  have h1 : dilation x⁻¹ (dilation x (targetMap 1 q)) = targetMap 1 q := congrFun (N61_1.dil_inv_comp hx.ne') _
  have h2 := N33_1Fin.targetMap_inv (e := -1) (neg_ne_zero.2 one_ne_zero) q
  rw [neg_neg] at h2
  rw [toContact_eq hx]
  show targetMap (-1) (dilation x⁻¹ (dilation x (targetMap 1 q))) = q
  rw [h1, h2]

/-- **The image of `Q_x` under `z ↦ z/(x-z)` is the chord of the arm**, for every `x > 0`. -/
theorem image_law (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hx : 0 < x) :
    HasLawOn (chordal (γ ^ 2) (pointWord w x)) (fun c => c.map (toContact x)) (chordal (γ ^ 2) (armWord γ w)) := by
  have m1 := N61_1.measurable_cmap (continuous_toContact hx)
  have m2 := N61_1.measurable_cmap (continuous_ofContact hx)
  refine ⟨m1.aemeasurable, ?_⟩
  rw [chordal_point hγ hw hw' hx, Measure.map_map m1 m2]
  have e : (fun c : Curve => c.map (toContact x)) ∘ (fun c => c.map (ofContact x)) = id := funext fun c => by
    show (c.map (ofContact x)).map (toContact x) = c
    rw [N61_1.map_comp_curve (continuous_ofContact hx) (continuous_toContact hx), toContact_ofContact hx, N61_1.map_id_curve]
  rw [e, Measure.map_id]

/-- The facts of 15.A21, for every `x > 0`. -/
theorem point_facts (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hx : 0 < x) :
    IsProbabilityMeasure (chordal (γ ^ 2) (pointWord w x)) ∧
      ∀ᵐ c ∂chordal (γ ^ 2) (pointWord w x), c.Simple ∧ c.start = pt 0 ∧ c.finish = realPt x ∧ c.trace ⊆ closure half := by
  have hk := flowing_sq hγ
  have ho := point_ordered w hx
  refine ⟨StageLaw.isProbabilityMeasure_chordal hk.1 ho, ?_⟩
  have hc := continuous_ofContact hx
  have h1 : ∀ᵐ c ∂chordal (γ ^ 2) (pointWord w x), c.start = pt 0 ∧ c.trace ⊆ closure half := by
    rw [← N15_6.paired_fst hk.1 ho]
    refine (ae_map_iff measurable_fst.aemeasurable ?_).2 (N37_3.ae_paired_geom hk.1 ho)
    exact (N4_3Start.measurableSet_start (pt 0)).inter (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
  have h2 : ∀ᵐ c ∂chordal (γ ^ 2) (pointWord w x), c.Simple ∧ c.finish = realPt x := by
    obtain ⟨m, e⟩ := image_law hγ hw hw' hx
    have h3 := arm_facts hγ hw hw'
    rw [← e] at h3
    filter_upwards [ae_of_ae_map m h3] with c ⟨a1, _, a3, _⟩
    have e1 : (c.map (toContact x)).map (ofContact x) = c := by
      rw [N61_1.map_comp_curve (continuous_toContact hx) hc]
      have e2 : ofContact x ∘ toContact x = id := by
        funext q
        obtain ⟨p, rfl⟩ : ∃ p, ofContact x p = q :=
          ((N14_2.dilationHomeo hx).surjective.comp (N33_1FinBd.mob_target one_ne_zero).bij.2) q
        exact congrArg _ (congrFun (toContact_ofContact hx) p)
      rw [e2, N61_1.map_id_curve]
    refine ⟨e1 ▸ N72_4Fin.Prb.map_simple a1 hc (injective_ofContact hx), ?_⟩
    rw [← e1, N6_3Fin.map_finish_of hc, a3]
    show pt ((x : ℂ) * ((1 : ℝ) : ℂ)) = pt x
    rw [Complex.ofReal_one, mul_one]
  filter_upwards [h1, h2] with c a b using ⟨b.1, a.1, b.2, a.2⟩

end MoT.S15A21
