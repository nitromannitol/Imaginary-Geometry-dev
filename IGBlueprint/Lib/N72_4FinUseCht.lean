import IGBlueprint.Lib.N72_4FinUseWrd
import IGBlueprint.Lib.N72_5FinLoc
import IGBlueprint.Lib.N72_5FinJou
import IGBlueprint.Lib.N72_2FinChG
import IGBlueprint.Lib.N65_1FinSam

/-!
# Node 72.4, the restarts: the two charts of the half disc

`ln r z = (r/2) z` is the chart of the restarted path, `le z = z/2/(1+(z/2)²)` the chart of the new sample; both on the disc of radius 2.
`ae_new`: for each ready word `tw h h' a b` almost every field has a partner: a field `g` of the word `nw`, whose sample is in a given full set, and
the two fields agree in the charts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Use

attribute [-instance] curveTopology

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (ee sE sym_sE sE_real sE_eq transfer)

variable {r : ℝ}

/-- The chart of the restarted path. -/
def ln (r : ℝ) (z : ℂ) : ℂ := ((r/2 : ℝ) : ℂ) * z
/-- The logarithm of its derivative. -/
def ln' (r : ℝ) (_ : ℂ) : ℂ := (Real.log (r/2) : ℝ)
/-- The chart of the new sample. -/
def le (z : ℂ) : ℂ := sE (z/2)
/-- The logarithm of its derivative. -/
def le' (z : ℂ) : ℂ := Complex.log (1 - (z/2)^2) - 2 * Complex.log (1 + (z/2)^2) - (Real.log 2 : ℝ)

theorem half_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 2) : z/2 ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_div]; norm_num; linarith

theorem sq_small {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 1 - w^2 ∈ Complex.slitPlane ∧ 1 + w^2 ∈ Complex.slitPlane := by
  have h1 : ‖w^2‖ < 1 := by
    rw [norm_pow]; have := mem_ball_zero_iff.1 hw; nlinarith [norm_nonneg w]
  have h2 := abs_lt.1 ((Complex.abs_re_le_norm (w^2)).trans_lt h1)
  constructor
  · exact Or.inl (by rw [Complex.sub_re, Complex.one_re]; linarith)
  · exact Or.inl (by rw [Complex.add_re, Complex.one_re]; linarith)

theorem sym_ln (hr : 0 < r) : N5_2Fin.Sym 2 (ln r) where
  pos := two_pos
  diff := by unfold ln; fun_prop
  inj := fun z _ w _ h => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)) h
  real x _ := by unfold ln; rw [← Complex.ofReal_mul, Complex.ofReal_im]
  up z _ hz := by unfold ln; rw [Complex.im_ofReal_mul]; positivity
  zero := by simp [ln]

theorem sym_le : N5_2Fin.Sym 2 le where
  pos := two_pos
  diff := sym_sE.diff.comp (by fun_prop) fun z hz => half_mem hz
  inj := fun z hz w hw h => by
    have := sym_sE.inj (half_mem hz) (half_mem hw) h
    linear_combination 2 * this
  real x hx := by
    have := sym_sE.real (x/2) (by rw [abs_div, abs_two]; linarith)
    unfold le; push_cast at this; exact this
  up z hz h := sym_sE.up _ (half_mem hz) (by
    have : (z/2).im = z.im / 2 := by simp
    rw [this]; positivity)
  zero := by simp [le, sym_sE.zero]

theorem ln_deriv (r : ℝ) (z : ℂ) : HasDerivAt (ln r) ((r/2 : ℝ) : ℂ) z := by
  have := (hasDerivAt_id z).const_mul (((r/2 : ℝ)) : ℂ)
  rwa [mul_one] at this

theorem le_deriv {z : ℂ} (hz : z ∈ ball (0 : ℂ) 2) : HasDerivAt le (Complex.exp (le' z)) z := by
  obtain ⟨h1, h2⟩ := sq_small (half_mem hz)
  have n1 := Complex.slitPlane_ne_zero h1
  have n2 := Complex.slitPlane_ne_zero h2
  have h3 : HasDerivAt (fun w : ℂ => w / (1 + w^2)) ((1 * (1 + (z/2)^2) - (z/2) * (2 * (z/2))) / (1 + (z/2)^2)^2) (z/2) := by
    have h4 : HasDerivAt (fun w : ℂ => 1 + w^2) (2 * (z/2)) (z/2) := by
      have := ((hasDerivAt_id (z/2)).pow 2).const_add 1
      simpa using this
    exact (hasDerivAt_id (z/2)).div h4 n2
  have h5 := h3.comp z ((hasDerivAt_id z).div_const 2)
  have e : le = (fun w : ℂ => w / (1 + w^2)) ∘ fun z => id z / 2 := by
    funext w; show sE (w/2) = _; rw [sE_eq]; rfl
  rw [e]
  refine h5.congr_deriv (Eq.symm ?_)
  show Complex.exp (Complex.log (1 - (z/2)^2) - 2 * Complex.log (1 + (z/2)^2) - (Real.log 2 : ℝ)) = _
  rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_log n1, two_mul, Complex.exp_add, Complex.exp_log n2, ← Complex.ofReal_exp, Real.exp_log two_pos]
  push_cast
  field_simp
  ring

theorem le'_diff : DifferentiableOn ℂ le' (ball 0 2) := by
  intro z hz
  obtain ⟨h1, h2⟩ := sq_small (half_mem hz)
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold le'
  have d1 : DifferentiableAt ℂ (fun z : ℂ => 1 - (z/2)^2) z := by fun_prop
  have d2 : DifferentiableAt ℂ (fun z : ℂ => 1 + (z/2)^2) z := by fun_prop
  exact ((d1.clog h1).sub ((d2.clog h2).const_mul 2)).sub_const _

theorem le'_real {x : ℝ} (hx : |x| < 2) : (le' x).im = 0 := by
  have h1 : (x/2)^2 < 1 := by have := abs_lt.1 hx; nlinarith [this.1, this.2]
  have e1 : (1 : ℂ) - ((x : ℂ)/2)^2 = ((1 - (x/2)^2 : ℝ) : ℂ) := by push_cast; ring
  have e2 : (1 : ℂ) + ((x : ℂ)/2)^2 = ((1 + (x/2)^2 : ℝ) : ℂ) := by push_cast; ring
  have e3 : le' x = ((Real.log (1 - (x/2)^2) - 2 * Real.log (1 + (x/2)^2) - Real.log 2 : ℝ) : ℂ) := by
    unfold le'
    rw [e1, e2, ← Complex.ofReal_log (by linarith), ← Complex.ofReal_log (by positivity)]
    push_cast; rfl
  rw [e3, Complex.ofReal_im]

theorem lift_ln (hr : 0 < r) : Lift (ball 0 2) (ln r) (fun u => (ln' r u).im) := by
  refine ⟨by unfold ln'; simp only [Complex.ofReal_im]; exact continuousOn_const, fun z _ => ?_⟩
  rw [(ln_deriv r z).deriv]
  refine ⟨Complex.ofReal_ne_zero.2 (by positivity), ?_⟩
  unfold ln' cis
  rw [Complex.ofReal_im, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; simp

theorem lift_le : Lift (ball 0 2) le (fun u => (le' u).im) := by
  refine ⟨Complex.continuous_im.comp_continuousOn le'_diff.continuousOn, fun z hz => ?_⟩
  rw [(le_deriv hz).deriv]
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [Complex.norm_exp, cis, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

theorem big {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : z ∈ ball (0 : ℂ) 2 := ball_subset_ball (by norm_num) hz

/-- The charts in the form of 63.6. -/
theorem symB_ln (hr : 0 < r) : N63_6Fin.Sym (ln r) (ln' r) where
  hol := (sym_ln hr).diff.mono fun _ h => big h
  inj := (sym_ln hr).inj.mono fun _ h => big h
  zero := (sym_ln hr).zero
  maps _ hz := (sym_ln hr).up _ (big hz.2) hz.1
  thol := by unfold ln'; fun_prop
  texp z _ := by
    rw [(ln_deriv r z).deriv]; unfold ln'
    rw [← Complex.ofReal_exp, Real.exp_log (by positivity)]
  treal := N62_8Fin.real_jets (by unfold ln'; fun_prop) fun _ _ => Complex.ofReal_im _

theorem symB_le : N63_6Fin.Sym le le' where
  hol := sym_le.diff.mono fun _ h => big h
  inj := sym_le.inj.mono fun _ h => big h
  zero := sym_le.zero
  maps z hz := sym_le.up z (big hz.2) hz.1
  thol := le'_diff.mono fun _ h => big h
  texp z hz := (le_deriv (big hz)).deriv.symm
  treal := N62_8Fin.real_jets (le'_diff.mono fun _ h => big h) fun x hx => le'_real (hx.trans one_lt_two)

/-- **The partner field.** -/
def Loc (k h h' r : ℝ) (S : Set (Word × (Curve × HField))) (a b : ℝ) (g₁ : HField) : Prop :=
  ∃ g : HField, (nw h h' r a b, (jointGraph ((k, nw h h' r a b), g), g)) ∈ S ∧
    coordField (hCap 1) (ln r) (fun u => (ln' r u).im) (chi k) g₁ = coordField (hCap 1) le (fun u => (le' u).im) (chi k) g

variable {k h h' a b : ℝ} {S : Set (Word × (Curve × HField))}

theorem ae_new (hk : 0 < k) (hr : 0 < r) (hh : -2 < h) (hh' : -2 < h') (ha : a ≤ 0) (har : -r < a) (hb : 0 ≤ b)
    (hS : ∀ W : Word, W.ready → ∀ᵐ u ∂paired k W, (W, u) ∈ S) : ∀ᵐ u ∂paired k (tw h h' a b), Loc k h h' r S a b u.2 := by
  have hw := tw_ready hh hh' ha hb
  have hv := nw_ready hr hh hh' ha hb
  have hP : ∀ᵐ g ∂(nw h h' r a b).field k, (nw h h' r a b, (jointGraph ((k, nw h h' r a b), g), g)) ∈ S := by
    filter_upwards [N5_2Fin.ae_graph hk hv.1 (hS _ hv), N72_2Fin.Ch.graphs_eq hk hv.1] with g h1 h2
    rw [h2]; exact h1
  have hm := N5_2Fin.lau_matches (R := 2) (r₁ := 1/2) (r₂ := 1) (r₃ := 3/2) (by norm_num) (w := tw h h' a b) (v := nw h h' r a b)
    (lift_ln hr) (fun _ _ => by unfold ln'; exact Complex.ofReal_im _) lift_le (fun x hx => le'_real hx) k fun x hx => by
      have hx2 : x/2 ∈ Ioo (-1 : ℝ) 1 := by have := abs_lt.1 hx; constructor <;> linarith [this.1, this.2]
      have e1 : (ln r x).re = r * (x/2) := by unfold ln; rw [← Complex.ofReal_mul, Complex.ofReal_re]; ring
      have e2 : (le x).re = ee (x/2) := by
        rw [← sE_real]; unfold le; push_cast; rfl
      rw [e1, e2]
      exact nw_match hr ha har hb k hx2
  have ht := transfer hk hw hv (sym_ln hr) sym_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (lift_ln hr) lift_le hm hP
    (G := fun y => pt (le (((r/2 : ℝ) : ℂ)⁻¹ * value y))) fun z _ => by
      show pt (le (((r/2 : ℝ) : ℂ)⁻¹ * (((r/2 : ℝ) : ℂ) * z))) = _
      rw [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 (by positivity))]
  rw [← N37_3.paired_snd hk hw.1] at ht
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable ht] with u hu
  obtain ⟨g, h1, h2, -⟩ := hu
  exact ⟨g, h1, h2⟩

end IGBlueprint.Lib.N72_4Fin.Use
