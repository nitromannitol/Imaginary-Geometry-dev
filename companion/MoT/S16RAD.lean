import MoT.S16RAB
import MoT.Sk16C1

/-!
# 16.Ra, part D: the radius of area one, and the law of a cone in any embedding on invariant events

`rad γ h`: the radius at which the area of the disk about `0` passes `1`, a Borel function of every field; for almost every cone field `rad (h in the chart s z) = rad h / |s|` for all `s`
(`ae_rad`). `law_invariant`: if the surface of `h` is a cone and `c` is an independent ray, then `(h, c)` has on invariant events the law of the slit cone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S16RA

variable {γ : ℝ}

/-! ## The radius -/

/-- The infimum of the rational radii with area more than one. -/
def rad0 (γ : ℝ) (h : PlaneField) : ℝ≥0∞ := ⨅ q : ℚ, if 0 < q ∧ 1 < Anc.discSize γ univ h (q : ℝ) then ENNReal.ofReal (q : ℝ) else ⊤

/-- The radius of area one; `1` if there is none. -/
def rad (γ : ℝ) (h : PlaneField) : ℝ := if 0 < (rad0 γ h).toReal then (rad0 γ h).toReal else 1

theorem rad_pos (h : PlaneField) : 0 < rad γ h := by unfold rad; split_ifs with h; exacts [h, one_pos]

theorem measurable_rad : Measurable (rad γ) := by
  have h : Measurable (rad0 γ) := Measurable.iInf fun q =>
    Measurable.ite ((MeasurableSet.const _).inter (measurableSet_lt measurable_const (S05M4.measurable_disc γ (q : ℝ)))) measurable_const measurable_const
  exact Measurable.ite (measurableSet_lt measurable_const h.ennreal_toReal) h.ennreal_toReal measurable_const

theorem rad_eq {h : PlaneField} {x : ℝ} (hx : S05M4.IsRoot (Anc.discSize γ univ h) 1 x) : rad γ h = x := by
  have e : rad0 γ h = ENNReal.ofReal x := by
    refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun q => ?_)
    · obtain ⟨b, -, hb1, hb2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
      have hab : x < b := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.pos.le).1 hb1
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
      have hq0 : (0 : ℝ) < q := hx.pos.trans hq1
      refine (iInf_le _ q).trans_lt ?_
      rw [ite_eq_left ⟨by exact_mod_cast hq0, (hx.lt q hq0).1 hq1⟩]
      exact (ENNReal.ofReal_le_ofReal hq2.le).trans_lt hb2
    · split_ifs with hq
      · exact ENNReal.ofReal_le_ofReal ((hx.lt q (by exact_mod_cast hq.1)).2 hq.2).le
      · exact le_top
  unfold rad
  rw [e, ENNReal.toReal_ofReal hx.pos.le, ite_eq_left hx.pos]

/-- **The radius of a cone field follows every chart `z ↦ s z`.** -/
theorem ae_rad (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W) :
    ∀ᵐ h ∂coneField γ W, ∀ s : ℂ, s ≠ 0 → rad γ (chg γ ⊤ (mulChart s) h) = rad γ h / ‖s‖ := by
  filter_upwards [(S04L5.two_ends hγ).2 W hW, S05M4.ae_cone hγ hW] with h h1 h2 s hs
  obtain ⟨x, hx⟩ : ∃ x, S05M4.IsRoot (Anc.discSize γ univ h) 1 x := by
    simpa only [← S05M4.size_disc] using S05M4.root_grows h1 one_pos ENNReal.one_lt_top
  rw [rad_eq hx, rad_eq (hx.dil (norm_pos_iff.2 hs) fun a _ => S05M4.disc_dil hγ h2 hs a)]

/-! ## The law on invariant events -/

theorem ray_prob {W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) : IsProbabilityMeasure (oneCurve (Sk16.outLaw γ W)) := by
  have := Sk16.outLaw_prob hγ hW
  exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_iff.2 fun _ => measurable_id).aemeasurable).2 inferInstance

/-- **On invariant events a cone in any embedding with an independent ray has the law of the slit cone.** -/
theorem law_invariant {W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → PlaneField}
    {c : Ω → Fin 1 → Curve} (hh : HasLawOn P (fun ω => DSphere.mk γ (h ω, (Fin.elim0 : Fin 0 → Curve))) (cone γ W))
    (hc : HasLawOn P (fun ω => (h ω, c ω)) ((P.map h).prod (oneCurve (Sk16.outLaw γ W)))) {D : Set (Dec ⊤ 1)} (hD : MeasurableSet D)
    (hi : ∀ s : ℂ, s ≠ 0 → ∀ p, mulDec γ s p ∈ D ↔ p ∈ D) : P.map (fun ω => (h ω, c ω)) D = coneSlit γ W D := by
  have := ray_prob hγ hW
  have hm : AEMeasurable h P := measurable_fst.comp_aemeasurable hc.1
  let f : PlaneField → ℝ≥0∞ := fun g => oneCurve (Sk16.outLaw γ W) (Prod.mk g ⁻¹' D)
  have hf : Measurable f := measurable_measure_prodMk_left hD
  have hfi : ∀ (g : PlaneField) (s : ℂ), s ≠ 0 → f (chg γ ⊤ (mulChart s) g) = f g := fun g s hs => by
    show oneCurve (Sk16.outLaw γ W) _ = oneCurve (Sk16.outLaw γ W) _
    rw [← (ray_mul hγ hW (inv_ne_zero hs)).measure_preimage (measurable_prodMk_left hD).nullMeasurableSet]
    exact congrArg _ (ext fun d => hi s hs (g, d))
  let F : DSphere γ 0 → ℝ≥0∞ := Quot.lift (fun p => f p.1) (by rintro p _ ⟨s, hs, rfl⟩; exact (hfi p.1 s hs).symm)
  have hF : Measurable F := fun _ hs => (hf.comp measurable_fst) hs
  have hk : Measurable fun g : PlaneField => DSphere.mk γ (g, (Fin.elim0 : Fin 0 → Curve)) :=
    (DSphere.measurable_mk γ 0).comp (measurable_id.prodMk measurable_const)
  have e1 : ∫⁻ g, f g ∂P.map h = ∫⁻ b, F b ∂cone γ W := by
    rw [← hh.2, lintegral_map' hF.aemeasurable hh.1, lintegral_map' hf.aemeasurable hm]; rfl
  have e2 : ∫⁻ g, f g ∂coneField γ W = ∫⁻ b, F b ∂cone γ W := by
    unfold cone; rw [lintegral_map hF hk]; rfl
  have : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
  rw [hc.2, Measure.prod_apply hD]
  unfold coneSlit
  rw [Measure.prod_apply hD]
  exact e1.trans e2.symm

end MoT.S16RA
