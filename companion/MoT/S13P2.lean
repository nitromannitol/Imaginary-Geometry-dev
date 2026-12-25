import MoT.S13P2B
import MoT.S04C2EC
import MoT.Sk03JoinB

/-!
# Piece 13.P2: the area determines the field, also for the beads of `P_w`

The rule is the one of 3.3 for `ℍ`; it does not depend on the law.
Shorter than the table: 13.P1, 13.R1, 13.S1, 13.F are not used. `P_w` is by definition the right part of ONE cut of the thick wedge of weight `2 + w`, and the curve is
independent of the field. The step from this representation to any other one: "the rule fails in some dilated chart" is an analytic invariant set of fields, so
for each bead of the given representation it has a Borel invariant kernel `Z` (`inner_kernel`); "no bead in `Z`" is an event of the chain, hence it has
probability one for every representation.
From other prefixes: `Anc.anc_3_3` (first clause), for the existence of the rule, and `S13C2.sectors_measurable` (13.C2), by which the right part of the cut is a random
variable. Both enter only in `recover`; `beads_of_rule` is the rest of the proof.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13P2

open MoT.Anc

variable {γ : ℝ}

/-- The fields which the rule `R` does not give back in some dilated chart. -/
def Bad (γ : ℝ) (R : Measure ℂ → HField) : Set HField := {h | ¬ ∀ a : ℝ, 0 < a → R (qArea γ (dl γ a h)) = dl γ a h}

theorem inv_bad (R : Measure ℂ → HField) : Inv γ (Bad γ R) := by
  intro b hb h
  refine not_congr ⟨fun H a ha => ?_, fun H a ha => ?_⟩
  · have := H (b⁻¹ * a) (by positivity)
    rwa [dl_dl (by positivity) hb, mul_inv_cancel_left₀ hb.ne'] at this
  · rw [dl_dl ha hb]; exact H _ (by positivity)

theorem umeas_bad {R : Measure ℂ → HField} (hR : Measurable R) : LQGMetric.UMeasurableSet (Bad γ R) := by
  have hd := measurable_exp_dl γ
  have h1 : MeasurableSet {q : HField × ℝ | R (qArea γ (dl γ (Real.exp q.2) q.1)) = dl γ (Real.exp q.2) q.1} :=
    measurableSet_eq_fun (hR.comp ((measurable_area γ).comp hd)) hd
  have h2 := (LQGMetric.UMeasurableSet.setOf_forall h1).compl
  have e : Bad γ R = {h | ∀ t : ℝ, (h, t) ∈ {q : HField × ℝ | R (qArea γ (dl γ (Real.exp q.2) q.1)) = dl γ (Real.exp q.2) q.1}}ᶜ := by
    ext h
    refine not_congr ⟨fun H t => H _ (Real.exp_pos t), fun H a ha => ?_⟩
    have h3 : R (qArea γ (dl γ (Real.exp (Real.log a)) h)) = dl γ (Real.exp (Real.log a)) h := H (Real.log a)
    rwa [Real.exp_log ha] at h3
  rw [e]; exact h2

theorem confOnto_mul {a : ℝ} (ha : 0 < a) : ConfOnto (mulChart a) hWin hWin := by
  have h1 := conf_mul_half ha
  refine ⟨h1.diff, h1.maps, h1.inj, fun z hz => ⟨((a⁻¹ : ℝ) : ℂ) * z, (conf_mul_half (inv_pos.2 ha)).maps hz, ?_⟩⟩
  show (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z) = z
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]

/-- **What a rule does for the fields of the class, it does for the beads of every `P_w`**, for every representation, in all dilated charts at once. The
hypothesis `hs` is `aemeasurable_right` (13.C2). -/
theorem beads_of_rule {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {R : Measure ℂ → HField} (hR : Measurable R)
    (h1 : ∀ μ : Measure HField, LocGFF hWin μ → ∀ᵐ h ∂μ, ∀ a : ℝ, 0 < a → R (qArea γ (chg γ hWin (mulChart a) h)) = chg γ hWin (mulChart a) h)
    {w : ℝ} (hw : 0 < w) (hs : AEMeasurable (sector γ (1 : Fin 2)) (cutWedge γ 2 w)) {ρ : Measure (RawChain HField)} (hρ : Represents γ w ρ) :
    ∀ᵐ r ∂ρ, ∀ i l h, r i = some (l, h) → ∀ a : ℝ, 0 < a → R (qArea γ (chg γ hWin (mulChart a) h)) = chg γ hWin (mulChart a) h := by
  have : IsProbabilityMeasure (cutWedge γ 2 w) := by unfold cutWedge; infer_instance
  have : IsProbabilityMeasure (auxLaw γ w) := (Measure.isProbabilityMeasure_map_iff hs).2 inferInstance
  have : IsProbabilityMeasure ρ := by
    constructor
    have h2 : ρ.map (plainBeads γ) univ = 1 := by rw [hρ.2]; exact measure_univ
    rwa [Measure.map_apply_of_aemeasurable hρ.1 MeasurableSet.univ, preimage_univ] at h2
  have h3 : ∀ i, ∀ᵐ r ∂ρ, ∀ l h, r i = some (l, h) → h ∉ Bad γ R := fun i => by
    obtain ⟨Z, hZB, hZm, hZ, hZe⟩ := inner_kernel (inv_bad R) (umeas_bad (γ := γ) hR) (ρ.map fun r => fieldAt r i)
    have h4 := aux_free hγ hw hs hZ hZm fun μ hμ => (h1 μ hμ).mono fun h hh hz => hZB hz hh
    rw [← hρ.2] at h4
    filter_upwards [ae_of_ae_map hρ.1 h4, ae_of_ae_map (S04C2E.measurable_fieldAt i).aemeasurable hZe] with r h5 h6 l h e hb
    have h7 : fieldAt r i = h := by simp [fieldAt, e]
    exact (mem_free hZ r).1 h5 i l h e (h7 ▸ h6 (h7.symm ▸ hb))
  filter_upwards [ae_all_iff.2 h3] with r hr i l h e
  exact not_not.1 (hr i l h e)

/-- **13.P2.** One Borel rule gives back every field on `ℍ` which is locally a GFF plus a continuous function, and almost surely every bead of every
`P_w`, for every representation, in all dilated charts at once. -/
theorem recover {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∃ R : Measure ℂ → HField, Measurable R ∧
      (∀ μ : Measure HField, LocGFF hWin μ → ∀ᵐ h ∂μ, ∀ a : ℝ, 0 < a → R (qArea γ (chg γ hWin (mulChart a) h)) = chg γ hWin (mulChart a) h) ∧
      ∀ w > 0, ∀ ρ, Represents γ w ρ → ∀ᵐ r ∂ρ, ∀ i l h, r i = some (l, h) → ∀ a : ℝ, 0 < a →
        R (qArea γ (chg γ hWin (mulChart a) h)) = chg γ hWin (mulChart a) h := by
  obtain ⟨R, hR, hrec⟩ := (MoT.Sk03.lem3_3 hγ).1 hWin (Or.inl rfl)
  have h1 : ∀ μ : Measure HField, LocGFF hWin μ → ∀ᵐ h ∂μ, ∀ a : ℝ, 0 < a →
      R (qArea γ (chg γ hWin (mulChart a) h)) = chg γ hWin (mulChart a) h := fun μ hμ => by
    filter_upwards [hrec μ hμ] with h hh a ha using hh _ (confOnto_mul ha)
  exact ⟨R, hR, h1, fun w hw ρ hρ => beads_of_rule hγ hR h1 hw (aemeasurable_right hγ hw) hρ⟩

end MoT.S13P2
