import MoT.S09D2B
import MoT.Anc5Def

/-!
# Pieces 9d2 and 9e, part C: the half-area scale and the half-area chart as invariant Borel functions of EVERY field

`gau`, `nrm` are Borel, and `nrm` is the same for all dilations of a field; for a field with the rules of 3.1 which has a radius with half the
area (`Has`) `nrm` is the half-area chart `halfChart`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09D2

open Anc

variable {γ : ℝ}

attribute [local irreducible] Mass Tot

/-! ## The scale of half the area and the normalized field -/

/-- The supremum of the radii with less than half the area. -/
def gau (γ : ℝ) (h : HField) : ℝ≥0∞ := ⨆ q : ℚ, if 0 < (q : ℝ) ∧ Mass γ h q < Tot γ h / 2 then ENNReal.ofReal q else 0

theorem le_gau {h : HField} {r : ℝ} (hr : Mass γ h r < Tot γ h / 2) : ENNReal.ofReal r ≤ gau γ h := by
  refine le_of_forall_lt fun c hc => ?_
  have hc' : c ≠ ⊤ := (hc.trans_le le_top).ne
  rw [ENNReal.lt_ofReal_iff_toReal_lt hc'] at hc
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hc
  have h0 : 0 < (q : ℝ) := ENNReal.toReal_nonneg.trans_lt h1
  refine lt_of_lt_of_le ((ENNReal.lt_ofReal_iff_toReal_lt hc').2 h1) (le_iSup_of_le q ?_)
  rw [ite_eq_left ⟨h0, (mass_mono h h2.le).trans_lt hr⟩]

theorem lt_gau {h : HField} {r : ℝ} (hr : ENNReal.ofReal r < gau γ h) : Mass γ h r < Tot γ h / 2 := by
  obtain ⟨q, hq⟩ := lt_iSup_iff.1 hr
  split_ifs at hq with h1
  · exact (mass_mono h ((ENNReal.ofReal_lt_ofReal_iff h1.1).1 hq).le).trans_lt h1.2
  · exact absurd hq not_lt_zero

theorem gau_dl_le (h : HField) {t : ℝ} (ht : 0 < t) : ENNReal.ofReal t * gau γ (dl γ t h) ≤ gau γ h := by
  unfold gau
  rw [ENNReal.mul_iSup]
  refine iSup_le fun q => ?_
  split_ifs with h1
  · rw [← ENNReal.ofReal_mul ht.le]
    refine le_gau ?_
    have := h1.2
    rwa [mass_dl h ht, tot_dl h ht] at this
  · simp

theorem gau_dl (h : HField) {t : ℝ} (ht : 0 < t) : gau γ (dl γ t h) = ENNReal.ofReal t⁻¹ * gau γ h := by
  have hi := inv_pos.2 ht
  have e : dl γ t⁻¹ (dl γ t h) = h := by rw [dl_dl hi ht, mul_inv_cancel₀ ht.ne', dl_one]
  refine le_antisymm ?_ ?_
  · have h1 := mul_le_mul_right (gau_dl_le (γ := γ) h ht) (ENNReal.ofReal t⁻¹)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul hi.le, inv_mul_cancel₀ ht.ne', ENNReal.ofReal_one, one_mul] at h1
  · have h1 := gau_dl_le (γ := γ) (dl γ t h) hi
    rwa [e] at h1

theorem measurable_gau (γ : ℝ) : Measurable (gau γ) := by
  refine Measurable.iSup fun q => Measurable.ite ?_ measurable_const measurable_const
  have h1 : Measurable fun h : HField => (h, (q : ℝ)) := measurable_prodMk_right
  have h2 : Measurable fun h : HField => Mass γ h q := (measurable_mass γ).comp h1
  exact (MeasurableSet.const _).inter (measurableSet_lt h2 ((measurable_tot γ).div_const 2))

attribute [local irreducible] gau

/-- The scale has half of the area. -/
def Has (γ : ℝ) (h : HField) : Prop := 0 < gau γ h ∧ gau γ h < ⊤ ∧ Mass γ h (gau γ h).toReal = Tot γ h / 2

/-- The field in the chart of its scale. -/
def nrm (γ : ℝ) (h : HField) : HField := if 0 < (gau γ h).toReal then dl γ (gau γ h).toReal h else 0

theorem nrm_dl (h : HField) {t : ℝ} (ht : 0 < t) : nrm γ (dl γ t h) = nrm γ h := by
  have hi := inv_pos.2 ht
  have e : (gau γ (dl γ t h)).toReal = t⁻¹ * (gau γ h).toReal := by rw [gau_dl h ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal hi.le]
  unfold nrm
  rw [e]
  by_cases h0 : 0 < (gau γ h).toReal
  · rw [ite_eq_left h0, ite_eq_left (mul_pos hi h0), dl_dl (mul_pos hi h0) ht, mul_inv_cancel_left₀ ht.ne']
  · rw [ite_eq_right h0, ite_eq_right fun h => h0 (pos_of_mul_pos_right h hi.le)]

theorem has_dl {h : HField} {t : ℝ} (ht : 0 < t) (H : Has γ h) : Has γ (dl γ t h) := by
  have hi := inv_pos.2 ht
  refine ⟨?_, ?_, ?_⟩
  · rw [gau_dl h ht]; exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hi).ne' H.1.ne'
  · rw [gau_dl h ht]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top H.2.1
  · rw [gau_dl h ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal hi.le, mass_dl h ht, mul_inv_cancel_left₀ ht.ne', tot_dl h ht]
    exact H.2.2

theorem measurableSet_has (γ : ℝ) : MeasurableSet {h | Has γ h} := by
  have h1 := measurable_gau γ
  refine (measurableSet_lt measurable_const h1).inter ((measurableSet_lt h1 measurable_const).inter ?_)
  have h2 : Measurable fun h : HField => (h, (gau γ h).toReal) := measurable_id.prodMk h1.ennreal_toReal
  have h3 : Measurable fun h : HField => Mass γ h (gau γ h).toReal := (measurable_mass γ).comp h2
  exact measurableSet_eq_fun h3 ((measurable_tot γ).div_const 2)

attribute [local irreducible] dl

theorem measurable_nrm (γ : ℝ) : Measurable (nrm γ) := by
  have h1 := (measurable_gau γ).ennreal_toReal
  have e : nrm γ = fun h => if 0 < (gau γ h).toReal then dl γ (Real.exp (Real.log (gau γ h).toReal)) h else 0 := by
    funext h
    unfold nrm
    split_ifs with h0
    · rw [Real.exp_log h0]
    · rfl
  have h2 : Measurable fun h : HField => (h, Real.log (gau γ h).toReal) := measurable_id.prodMk (Real.measurable_log.comp h1)
  have h3 : Measurable fun h : HField => dl γ (Real.exp (Real.log (gau γ h).toReal)) h :=
    Measurable.comp (g := fun q : HField × ℝ => dl γ (Real.exp q.2) q.1) (measurable_dl γ) h2
  have h4 : MeasurableSet {h : HField | 0 < (gau γ h).toReal} := measurableSet_lt measurable_const h1
  have h5 : Measurable fun _ : HField => (0 : HField) := measurable_const
  rw [e]
  exact Measurable.ite h4 h3 h5

/-! ## For fields with the rules of 3.1 these are the words of the text -/

theorem has_of_half {h : HField} (H : Rule γ h) (hu : ∃! x : ℝ, 0 < x ∧ Gauge.area.size γ univ h x = qArea γ h univ / 2) :
    Has γ h := by
  obtain ⟨x, ⟨hx, e⟩, hu⟩ := hu
  rw [size_eq, ← mass_eq H, ← tot_eq H] at e
  have hg : gau γ h = ENNReal.ofReal x := by
    refine le_antisymm (le_of_not_gt fun hlt => (lt_gau hlt).ne e) (le_of_forall_lt fun c hc => ?_)
    have hc' : c ≠ ⊤ := (hc.trans_le le_top).ne
    rw [ENNReal.lt_ofReal_iff_toReal_lt hc'] at hc
    obtain ⟨r, h1, h2⟩ := exists_between hc
    refine lt_of_lt_of_le ((ENNReal.lt_ofReal_iff_toReal_lt hc').2 h1) (le_gau ?_)
    refine lt_of_le_of_ne ((mass_mono h h2.le).trans e.le) fun e' => h2.ne (hu r ⟨ENNReal.toReal_nonneg.trans_lt h1, ?_⟩)
    rw [size_eq, ← mass_eq H, ← tot_eq H, e']
  refine ⟨by rw [hg]; exact ENNReal.ofReal_pos.2 hx, by rw [hg]; exact ENNReal.ofReal_lt_top, ?_⟩
  rw [hg, ENNReal.toReal_ofReal hx.le, e]

theorem shift_zero {U : Window} (h : Fld U) : shift h 0 = h := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [S03F1.shift_eval]; ring

theorem halfChart_eq {h : HField} (H : Rule γ h) (K : Has γ h) : halfChart γ h = nrm γ h := by
  obtain ⟨h1, h2, h3⟩ := K
  have h0 : 0 < (gau γ h).toReal := ENNReal.toReal_pos h1.ne' h2.ne
  have hs : ∀ a, Gauge.area.size γ univ h a = Mass γ h a := fun a => by rw [size_eq, mass_eq H]
  have ht := tot_eq H
  have e : halfScale γ h = (gau γ h).toReal := by
    unfold halfScale scaleOf
    have hm : (gau γ h).toReal ∈ {a : ℝ | 0 < a ∧ ENNReal.ofReal a < ⊤ ∧ Gauge.area.size γ univ h a = qArea γ h univ / 2} :=
      ⟨h0, ENNReal.ofReal_lt_top, by rw [hs, h3, ht]⟩
    rw [ite_eq_left ⟨_, hm⟩]
    refine IsLeast.csInf_eq ⟨hm, fun a ha => le_of_not_gt fun hlt => ?_⟩
    have := lt_gau (γ := γ) (h := h) (r := a) ((ENNReal.ofReal_lt_iff_lt_toReal ha.1.le h2.ne).2 hlt)
    rw [← hs, ha.2.2, ht] at this
    exact lt_irrefl _ this
  unfold halfChart rescale nrm
  rw [e, ite_eq_left h0, shift_zero]; unfold dl; rfl

end MoT.S09D2
