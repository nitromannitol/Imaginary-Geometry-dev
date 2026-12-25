import MoT.S11ZGB
import MoT.S03S2A
import MoT.S04L4F
import MoT.S04L4G

/-!
# 11.Za2, part C: the model and the last-zero chart on one sample space; the way back to the first-hit chart

On `fieldSample hWin latH` the field `modF` has the law of the model `G - θ log|z|`, and it is equal to the last-zero chart `lzF` of the wedge
with drift `Q - θ` on the unit half-disk (`S04L4.ambient_aux`). The first-hit chart is the last-zero chart seen from its first zero (`mp_recF`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11ZA2

open Anc S04L4

variable {v d : ℝ}

/-- The first zero, read off the left half. -/
def fz (f : C(ℝ, ℝ)) : ℝ := -(Lev.lastVisit (halves f).2 0 : ℝ)

theorem measurable_fz : Measurable fz :=
  (measurable_coe_nnreal_real.comp ((S04L2.measurable_lastVisit 0).comp (measurable_snd.comp measurable_halves))).neg

/-- The path seen from its first zero. -/
def recF (f : C(ℝ, ℝ)) : C(ℝ, ℝ) := shR (fz f, 0, f)

theorem measurable_recF : Measurable recF :=
  continuous_shR.measurable.comp (measurable_fz.prodMk (measurable_const.prodMk measurable_id))

/-- The first zero of a first-hit path, seen from the last one, is at the old origin. -/
theorem recF_recL {p r : HalfPath} (h : Gd p r) (hp : S04L3.Good p) : recF (recL (two (p, r))) = two (p, r) := by
  have hL := hp.apply_zero
  have hT : lz (two (p, r)) = (Lev.lastVisit p 0 : ℝ) := by unfold lz; rw [halves_two h.p0 h.r0]
  have hj : ∀ u, join (S04L3.flip (S04L3.pre 0 p), r) u = -p (Lev.lastVisit p 0 - u) + r (u - Lev.lastVisit p 0) := fun u => by
    show -p (min (Lev.lastVisit p 0 - u) (Lev.lastVisit p 0)) + r (u - Lev.lastVisit p 0) = _
    rw [min_eq_left tsub_le_self]
  have hF0 : S04L3.post 0 p 0 = 0 := by
    show p (Lev.lastVisit p 0 + 0) - 0 = 0
    rw [add_zero, hL, sub_zero]
  have hR0 : join (S04L3.flip (S04L3.pre 0 p), r) 0 = 0 := by
    rw [hj, tsub_zero, hL, tsub_eq_zero_of_le zero_le, h.r0]; ring
  have hg : IsGreatest {u | join (S04L3.flip (S04L3.pre 0 p), r) u = 0} (Lev.lastVisit p 0) := by
    constructor
    · show join _ _ = 0
      rw [hj, tsub_self, h.p0, h.r0]; ring
    · intro u hu
      have hu : join (S04L3.flip (S04L3.pre 0 p), r) u = 0 := hu
      by_contra hc
      have hc := not_le.1 hc
      rw [hj, tsub_eq_zero_of_le hc.le, h.p0] at hu
      have := h.pos _ (tsub_pos_of_lt hc)
      linarith
  have hz : fz (recL (two (p, r))) = -(Lev.lastVisit p 0 : ℝ) := by
    unfold fz
    rw [recL_two h hp, halves_two hF0 hR0]
    exact congrArg (fun t : ℝ≥0 => -(t : ℝ)) hg.csSup_eq
  ext x
  show (two (p, r) (lz (two (p, r)) + (fz (recL (two (p, r))) + x)) - 0) - 0 = _
  rw [hz, hT, add_neg_cancel_left, sub_zero, sub_zero]

/-- **The last-zero chart seen from its first zero is the first-hit chart.** -/
theorem mp_recF (hv : 0 < v) (hd : 0 < d) : MeasurePreserving recF (radZ v d) (radF v d) := by
  refine ⟨measurable_recF, ?_⟩
  rw [← (mp_recL hv hd).map_eq, Measure.map_map measurable_recF measurable_recL, radF, Measure.map_map (measurable_recF.comp measurable_recL) measurable_two]
  refine Measure.map_congr ?_
  filter_upwards [ae_Gd hv hd.le, Measure.quasiMeasurePreserving_fst.ae (S04L3.ae_good' v hd)] with q hq hg
  exact recF_recL hq hg

/-! ## The two fields on the sample space -/

abbrev Smp : Measure (TwoSided × HField) := fieldSample hWin latH

/-- The model `G - θ log|z|` on the sample space. -/
def modF (θ : ℝ) (p : TwoSided × HField) : HField :=
  (p.2 + S03F3.radFld hWin (bmL 2 p.1)) + regular hWin fun z => -θ * Real.log ‖z‖

theorem modF_law (θ : ℝ) : HasLawOn Smp (modF θ) (modelH θ) := by
  have h1 := pinned_law .strip (Or.inr ⟨rfl, rfl, rfl⟩)
  have h2 : MeasurePreserving (fun p : TwoSided × HField => (bmL 2 p.1, p.2)) Smp ((S03F3.radLaw 2).prod (gaussField hWin latH)) :=
    (mp_bmL 2).prod (MeasurePreserving.id _)
  have hA := S11ZG.measurable_add_fld (U := hWin) (regular hWin fun z => -θ * Real.log ‖z‖)
  have h3 : AEMeasurable (fun p : TwoSided × HField => p.2 + S03F3.radFld hWin (bmL 2 p.1)) Smp := h1.1.comp_quasiMeasurePreserving h2.quasiMeasurePreserving
  refine ⟨hA.comp_aemeasurable h3, ?_⟩
  unfold modelH
  rw [← h1.2, ← h2.map_eq, AEMeasurable.map_map_of_aemeasurable (by rw [h2.map_eq]; exact h1.1) h2.measurable.aemeasurable]
  exact (AEMeasurable.map_map_of_aemeasurable hA.aemeasurable h3).symm

/-- The last-zero chart of the wedge with drift `d`, on the sample space. -/
def lzF (γ d : ℝ) (p : TwoSided × HField) : HField := fieldOf γ (two (hz 2 d p.1), p.2)

theorem mp_lz (d : ℝ) : MeasurePreserving (fun p : TwoSided × HField => (two (hz 2 d p.1), p.2)) Smp ((radZ 2 d).prod (gaussField hWin latH)) :=
  mp_sampleZ hWin latH 2 d

theorem measurable_lzF (γ d : ℝ) : Measurable (lzF γ d) := (measurable_fieldOf γ).comp (mp_lz d).measurable

theorem loc_logH (θ : ℝ) : LocallyIntegrableOn (fun z : ℂ => -θ * Real.log ‖z‖) (points hWin) :=
  (loc_log.smul (-θ)).locallyIntegrableOn _

/-- The two fields differ by a continuous function. -/
theorem ae_mod_lz (γ : ℝ) (θ : ℝ) : ∀ᵐ p ∂Smp, lzF γ (Q γ - θ) p = modF θ p + regular hWin (bump 2 (Q γ - θ) p.1) := by
  filter_upwards [ambient_aux γ .strip (α := θ), ae_lastZero_field γ hWin latH 2 (Q γ - θ)] with p h1 h2
  have h3 : lzF γ (Q γ - θ) p = radField γ (Anc.lastZero 2 (Q γ - θ) p.1) p.2 := h2.symm
  rw [h3, ← h1, S03S2.reg_add (loc_logH θ) (S03S2.loc_cont (continuous_bump _ _ _).continuousOn)]
  exact (add_assoc _ _ _).symm

/-- The difference vanishes on the unit disk. -/
theorem bump_zero (v d : ℝ) (b : TwoSided) {z : ℂ} (hz : ‖z‖ < 1) : bump v d b z = 0 := by
  have : Real.posLog ‖z‖ = 0 := max_eq_left (Real.log_nonpos (norm_nonneg z) hz.le)
  unfold bump
  simp only [this, Real.toNNReal_zero, sub_self]

end MoT.S11ZA2
