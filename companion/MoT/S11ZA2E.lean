import MoT.S11ZA2A
import MoT.S11ZA2C
import MoT.S04L5

/-!
# 11.Za2, part E: almost surely the last-zero chart is good, and the length of the model exists
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11ZA2

open Anc S04L4
open MoT.Sk03 (EdgeGood)

variable {γ d : ℝ}

/-- The wedge of drift `d`: its weight. -/
def wt (γ d : ℝ) : ℝ := γ * d + γ ^ 2 / 2

theorem drift_wt (hγ : γ ∈ Ioo 0 2) (d : ℝ) : wedgeDrift γ (wt γ d) = d := by
  have := hγ.1.ne'
  unfold wedgeDrift wt; field_simp; ring

theorem wt_ge (hγ : γ ∈ Ioo 0 2) (hd : 0 ≤ d) : γ ^ 2 / 2 ≤ wt γ d := le_add_of_nonneg_left (mul_nonneg hγ.1.le hd)

/-- Almost every thick wedge is good. Uses 3.A2 (`S03A2.edge_class`, `S03A2M.class_test`) and 4.L5 (`S04L5.two_ends`). -/
theorem ae_thick (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) : ∀ᵐ h ∂thickField γ W, Good γ h := by
  have hJ := flat _ open0
  have hL := (S03S2.thick γ W).2
  filter_upwards [S03A2.edge_class hγ hWin _ _ hJ hL, S03A2M.class_test.2.1 hWin _ _ hJ hL, (S04L5.two_ends hγ).1 W hW] with h h1 h2 h3
  refine ⟨⟨h1.self.lim, h1.self.bands, h2⟩, fun s => ?_⟩
  have := h3.2 s
  rwa [show (fun x => bankLen γ h s (Ioc 0 x)) = len γ s h from funext (bankLen_Ioc γ h s)] at this

abbrev muF (d : ℝ) : Measure (C(ℝ, ℝ) × HField) := (radF 2 d).prod (gaussField hWin latH)
abbrev muZ (d : ℝ) : Measure (C(ℝ, ℝ) × HField) := (radZ 2 d).prod (gaussField hWin latH)

theorem thick_eq (hγ : γ ∈ Ioo 0 2) (d : ℝ) : thickField γ (wt γ d) = (muF d).map (fieldOf γ) := by
  have := (firstHit_law γ .strip d).2
  unfold thickField
  rw [drift_wt hγ]
  exact this

theorem ae_goodF (hγ : γ ∈ Ioo 0 2) (hd : 0 ≤ d) : ∀ᵐ q ∂muF d, Good γ (fieldOf γ q) := by
  have h := ae_thick hγ (wt_ge hγ hd)
  rw [thick_eq hγ] at h
  exact ae_of_ae_map (measurable_fieldOf γ).aemeasurable h

/-- The way back from the last-zero chart to the first-hit chart. -/
def back (q : C(ℝ, ℝ) × HField) : C(ℝ, ℝ) × HField := (recF q.1, dil hWin (fz q.1) q.2)

theorem mp_back (hd : 0 < d) : MeasurePreserving back (muZ d) (muF d) := mp_skew .strip (mp_recF two_pos hd) measurable_fz

theorem fieldOf_back {q : C(ℝ, ℝ) × HField} (hq : Tme q.1) : fieldOf γ (back q) = chg γ hWin (mulChart (Real.exp (fz q.1))) (fieldOf γ q) := by
  have h := fieldOf_chart γ .strip hq (fz q.1) 0 q.2
  rw [shift_zero] at h
  exact h.symm

theorem ae_goodZ (hγ : γ ∈ Ioo 0 2) (hd : 0 < d) : ∀ᵐ q ∂muZ d, Good γ (fieldOf γ q) := by
  filter_upwards [(mp_back hd).quasiMeasurePreserving.ae (ae_goodF hγ hd.le), Measure.quasiMeasurePreserving_fst.ae (ae_tme_Z 2 d)] with q h1 h2
  rw [fieldOf_back h2] at h1
  have h3 := h1.dil hγ (Real.exp_pos (-fz q.1))
  have hc : ∀ T : ℝ, Conf (mulChart (Real.exp T)) hWin hWin := conf_dil .strip
  rw [chg_comp γ (hc _) (hc _)] at h3
  have e : mulChart (Real.exp (fz q.1)) ∘ mulChart (Real.exp (-fz q.1)) = id := by
    funext z
    show ((Real.exp (fz q.1) : ℝ) : ℂ) * (((Real.exp (-fz q.1) : ℝ) : ℂ) * z) = z
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  rwa [e, chg_id] at h3

theorem ae_good_lz (hγ : γ ∈ Ioo 0 2) (hd : 0 < d) : ∀ᵐ p ∂Smp, Good γ (lzF γ d p) :=
  (mp_lz d).quasiMeasurePreserving.ae (ae_goodZ hγ hd)

/-- **The coupling.** Almost surely the last-zero chart is good, the length of the model exists, and the two are equal on radius `1`. -/
theorem ae_couple (hγ : γ ∈ Ioo 0 2) {θ : ℝ} (hθ : θ < Q γ) :
    ∀ᵐ p ∂Smp, Good γ (lzF γ (Q γ - θ) p) ∧ Lm γ (modF θ p) ∧ near 1 (modF θ p) = near 1 (lzF γ (Q γ - θ) p) := by
  filter_upwards [ae_good_lz hγ (sub_pos.2 hθ), ae_mod_lz γ θ] with p h1 h2
  have hc := continuous_bump 2 (Q γ - θ) p.1
  refine ⟨h1, ?_, ?_⟩
  · have h3 := (good_add h1.edge hc.neg).lim
    have e : lzF γ (Q γ - θ) p + regular hWin (fun z => -bump 2 (Q γ - θ) p.1 z) = modF θ p := by
      rw [h2]
      refine S03S2.fext fun φ => ?_
      rw [S03S2.add_app, S03S2.add_app, S03S2.reg_apply (S03S2.loc_cont hc.continuousOn),
        S03S2.reg_apply (g := fun z => -bump 2 (Q γ - θ) p.1 z) (S03S2.loc_cont hc.neg.continuousOn)]
      simp only [neg_mul, integral_neg]
      ring
    have h3 : Lm γ (lzF γ (Q γ - θ) p + regular hWin (fun z => -bump 2 (Q γ - θ) p.1 z)) := h3
    rwa [e] at h3
  · rw [h2, S11ZG.near_add]
    have h4 : near 1 (regular hWin (bump 2 (Q γ - θ) p.1)) = 0 := by
      unfold near
      rw [S03S2.rest_reg (S11ZG.ballWin_le hWin 1) (S03S2.loc_cont hc.continuousOn),
        S03S2.reg_congr (g := fun _ => 0) fun z hz => bump_zero 2 _ p.1 (mem_ballH.1 hz).1]
      refine S03S2.fext fun φ => ?_
      rw [S03S2.reg_apply (S03S2.loc_cont continuousOn_const)]
      simp
    rw [h4, add_zero]

end MoT.S11ZA2
