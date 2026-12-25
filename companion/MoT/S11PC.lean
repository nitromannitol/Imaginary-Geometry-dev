import MoT.S11PB
import MoT.S11PA

/-!
# 11.P1, part C: the local field of a half-disk against the model; smoothness of the potentials

`cell_model`: for a splitting of a pinned field into half-disks, the local field of the half-disk about `a i`, seen from `a i` and with the insertion
`-θ log|z|`, has near the root the null sets of the model `G - θ log|z|`. The step between the roots goes through the field pinned at `σ`: `σ` lives high,
so its translates only see the remainder of the splitting.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11P

open MoT.Anc MoT.S03F2 MoT.S03F4

variable {γ r ρ θ : ℝ} {σ : Test hWin}

theorem equi_trans {β : Type} [MeasurableSpace β] {μ ν κ : Measure β} (h : Equi μ ν) (h' : Equi ν κ) : Equi μ κ :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem equi_symm {β : Type} [MeasurableSpace β] {μ ν : Measure β} (h : Equi μ ν) : Equi ν μ := ⟨h.2, h.1⟩

theorem atRoot_comp (γ x : ℝ) (h : HField) : atRoot γ x h = S03F1.comp hWin (fun z : ℂ => z + x) h := by
  unfold atRoot chg S03F1.comp
  congr 1
  funext z
  simp [corr]

theorem free_root (γ x : ℝ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} (hh : S03F1.IsFree hWin S03F1.kerH P h) :
    S03F1.IsFree hWin S03F1.kerH P fun ω => atRoot γ x (h ω) := by
  have := S03F1.free_half_half (a := 1) (b := x) (c := 0) (d := 1) (by norm_num) hh
  simp only [atRoot_comp]
  simpa using this

theorem atRoot_shift (γ x : ℝ) (h : HField) (c : ℝ) : atRoot γ x (shift h c) = shift (atRoot γ x h) c :=
  S03S2.chg_add γ (S11S4.conf_add x) h continuousOn_const

theorem atRoot_log (γ θ x : ℝ) (h : HField) :
    atRoot γ x (h + regular hWin fun z => -θ * Real.log ‖z - x‖) = atRoot γ x h + regular hWin fun z => -θ * Real.log ‖z‖ := by
  unfold atRoot
  rw [S03S2.chg_add γ (S11S4.conf_add x) h (cont_logx θ x)]
  simp

section Cells

variable {μ : Measure HField} {ι : Type} {a : ι → ℝ} {Z : ∀ i, HField → Fld (Cell.half (a i) ρ).dom} {R : HField → HField}

theorem indep_one [IsProbabilityMeasure μ] (H : Splits μ id (fun i => Cell.half (a i) ρ) Z R) (i : ι) : IndepFun (Z i) (fun h => (R h, ())) μ :=
  H.rest.comp (measurable_pi_apply i) (measurable_id.prodMk measurable_const)

/-- One half-disk of a splitting: the field near its centre, against the local field. -/
theorem cell_equi [IsProbabilityMeasure μ] (hr : 0 < r) (hrρ : r < ρ) (H : Splits μ id (fun i => Cell.half (a i) ρ) Z R) (i : ι)
    {K : HField → ℝ} (hK : Measurable K) :
    Equi (μ.map fun h => near r (atRoot γ (a i) (shift h (K (R h)) + regular hWin fun z => -θ * Real.log ‖z - a i‖)))
      (μ.map fun h => mvL γ θ (a i) r (restrictField (hd (a i) r) (Z i h))) := by
  have hZ : (Cell.half (a i) ρ).IsLocal μ (Z i) := H.loc i
  have hZm : Measurable (Z i) := isLocal_measurable hZ
  have h0 : (Cell.half (a i) ρ).Reg fun _ => 0 := (LocallyLipschitz.const (0 : ℝ)).locallyLipschitzOn
  have hE := one_cell (β := Unit) hr hrρ hZ H.meas (W := fun _ => ()) measurable_const (indep_one H i) (H.harm i) hK
    (v := fun _ => 0) measurable_const h0
  have hf : Measurable fun q : Unit × Fld (hd (a i) r) => mvL γ θ (a i) r q.2 := (measurable_mvL γ θ (a i) r).comp measurable_snd
  have hr1 : Measurable (restrictField (hd (a i) r) : Fld (hd (a i) ρ) → _) := Lib.N2_3R.measurable_restrictField (hd_mono (a i) hrρ.le)
  have hA : Measurable fun h => addP (a i) ρ (fun _ => 0) (R h) (K (R h)) :=
    (measurable_addP (a i) ρ measurable_const (reg_v h0)).comp (H.meas.prodMk (hK.comp H.meas))
  have m1 : Measurable fun h => ((), restrictField (hd (a i) r) (Z i h + addP (a i) ρ (fun _ => 0) (R h) (K (R h)))) :=
    measurable_const.prodMk (hr1.comp (S03S2.meas_add hZm hA))
  have m2 : Measurable fun h => ((), restrictField (hd (a i) r) (Z i h)) := measurable_const.prodMk (hr1.comp hZm)
  have h3 := S03F4.Equi.map hE hf
  have e1 := Measure.map_map (μ := μ) hf m1
  have e2 := Measure.map_map (μ := μ) hf m2
  rw [e1, e2] at h3
  have e3 : (μ.map fun h => near r (atRoot γ (a i) (shift h (K (R h)) + regular hWin fun z => -θ * Real.log ‖z - a i‖))) =
      μ.map ((fun q : Unit × Fld (hd (a i) r) => mvL γ θ (a i) r q.2) ∘
        fun h => ((), restrictField (hd (a i) r) (Z i h + addP (a i) ρ (fun _ => 0) (R h) (K (R h))))) := by
    refine Measure.map_congr ?_
    filter_upwards [H.inside i] with h hi
    exact rep hrρ.le hi (S03S2.loc_cont (cont_logx θ (a i))) (reg_v h0) (fun z _ => by simp) _
  rw [e3]; exact h3

/-- The field pinned at `σ`, with the insertion, against the local field of any half-disk. -/
theorem cell_sigma [IsProbabilityMeasure μ] (hμ : S03F1.IsFree hWin S03F1.kerH μ id) (h1 : ∫ z, σ z = 1)
    (h4 : tsupport σ ⊆ {z : ℂ | 4 < z.im}) (hr : 0 < r) (hrρ : r < ρ) (hρ : ρ ≤ 1 / 2)
    (H : Splits μ id (fun i => Cell.half (a i) ρ) Z R) (i : ι) :
    Equi (((gaussField hWin (S03F1.pinT S03F1.kerH σ)).map fun G => G + regular hWin fun z => -θ * Real.log ‖z‖).map (near r))
      (μ.map fun h => mvL γ θ (a i) r (restrictField (hd (a i) r) (Z i h))) := by
  have hG := S03F1.free_pin_smooth .half σ h1 (free_root γ (a i) hμ)
  have hae : ∀ᵐ h ∂μ, atRoot γ (a i) h σ = atRoot γ (a i) (R h) σ := by
    filter_upwards [H.outside] with h hh
    exact eval_hi γ h4 (a i) fun ψ hψ => hh ψ fun j => far_cell hρ hψ
  have hK : Measurable fun k : HField => -(atRoot γ (a i) k σ) :=
    ((S03F1.measurable_eval σ).comp (measurable_chg γ (S11S4.conf_add (a i)))).neg
  have hE := cell_equi (γ := γ) (θ := θ) hr hrρ H i hK
  have hn := (S11ZG.measurable_near (U := hWin) r)
  have ha := meas_addF (regular hWin fun z => -θ * Real.log ‖z‖)
  have e : ((gaussField hWin (S03F1.pinT S03F1.kerH σ)).map fun G => G + regular hWin fun z => -θ * Real.log ‖z‖).map (near r) =
      μ.map fun h => near r (atRoot γ (a i) (shift h (-(atRoot γ (a i) (R h) σ)) + regular hWin fun z => -θ * Real.log ‖z - a i‖)) := by
    rw [← hG.map_eq, Measure.map_map hn ha, AEMeasurable.map_map_of_aemeasurable (hn.comp ha).aemeasurable hG.meas]
    refine Measure.map_congr ?_
    filter_upwards [hae] with h hh
    rw [atRoot_log, atRoot_shift, ← hh]; rfl
  rw [e]; exact hE

end Cells

theorem semi_ball (hρ : ρ ≤ 1) : S03F1.semi (points (Cell.half 0 ρ).full) = 0 := by
  have h : ∀ᵐ w ∂S03F1.semi, w ∉ points (Cell.half 0 ρ).full := by
    filter_upwards [S03F1.semi_norm] with w hw h
    have h2 : dist w ((0 : ℝ) : ℂ) < ρ := h
    rw [Complex.ofReal_zero, dist_zero_right] at h2
    linarith
  simpa [ae_iff] using h

/-- **The local field against the model.** -/
theorem cell_model {μ : Measure HField} [IsProbabilityMeasure μ] {ι : Type} {a : ι → ℝ} {Z : ∀ i, HField → Fld (Cell.half (a i) ρ).dom}
    {R : HField → HField} (hμ : S03F1.IsFree hWin S03F1.kerH μ id) (h1 : ∫ z, σ z = 1) (h4 : tsupport σ ⊆ {z : ℂ | 4 < z.im})
    (hr : 0 < r) (hrρ : r < ρ) (hρ : ρ ≤ 1 / 2) (H : Splits μ id (fun i => Cell.half (a i) ρ) Z R) (i : ι) :
    Equi (μ.map fun h => mvL γ θ (a i) r (restrictField (hd (a i) r) (Z i h))) ((modelH θ).map (near r)) := by
  have hE := cell_sigma (γ := γ) (θ := θ) hμ h1 h4 hr hrρ hρ H i
  obtain ⟨hS, hF⟩ := S03S2.free_pinned .half S03F1.semi_pin.1
  obtain ⟨Z', R', H'⟩ := S03F2.split .half S03F1.semi_pin.1 hS (fun _ : Unit => Cell.half ((fun _ : Unit => (0 : ℝ)) ()) ρ) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) fun _ => semi_ball (by linarith)
  have hE' := cell_sigma (γ := γ) (θ := θ) (a := fun _ : Unit => (0 : ℝ)) hF h1 h4 hr hrρ hρ H' ()
  have hM := cell_equi (γ := γ) (θ := θ) (a := fun _ : Unit => (0 : ℝ)) hr hrρ H' () (K := fun _ => 0) measurable_const
  have e : ((gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)).map fun h => near r (atRoot γ 0 (shift h 0 +
      regular hWin fun z => -θ * Real.log ‖z - (0 : ℝ)‖))) = (modelH θ).map (near r) := by
    rw [modelH, Measure.map_map (S11ZG.measurable_near r) (meas_addF _)]
    refine congrArg (fun f => Measure.map f _) (funext fun h => ?_)
    have e0 : shift h 0 = h := by
      refine S03S2.fext fun φ => ?_
      rw [S03F1.shift_eval, zero_mul, add_zero]
    show near r (chg γ hWin (fun z : ℂ => z + (0 : ℝ)) _) = _
    rw [S11S4.chg_zero, e0]; simp
  rw [e] at hM
  exact equi_trans (equi_symm hE) (equi_trans hE' (equi_symm hM))

/-! ## The potentials -/

open LQGMetric.MarkovGermVer in
/-- The potential of a test is smooth on the whole plane. -/
theorem potT_smooth (σ : Test hWin) : ContDiff ℝ 1 (S03F1.potT S03F1.kerH σ) := by
  set φ : PlaneTest := asTest ⊤ σ
  have hφ : ∀ z, φ z = σ z := S03F1.asTest_apply le_top σ
  have hs : ContDiff ℝ 1 (logPot φ) := (contDiff_logPot φ).of_le (by exact_mod_cast le_top)
  have hc : ContDiff ℝ 1 fun z : ℂ => star z := Complex.conjCLE.contDiff
  have hi : ∀ z : ℂ, Integrable fun w => -Real.log ‖z - w‖ * φ w := S11ZG.int_kerC φ
  convert hs.add (hs.comp hc) using 1
  funext z
  show ∫ w, S03F1.kerH z w * σ w = (∫ w, -Real.log ‖z - w‖ * φ w) + ∫ w, -Real.log ‖star z - w‖ * φ w
  rw [← integral_add (hi z) (hi (star z))]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have e : ‖z - star w‖ = ‖star z - w‖ := by rw [← norm_star (z - star w), star_sub, star_star]
  simp only [S03F1.kerH, hφ, e]; ring

/-- `log|z - a|` is regular in a half-disk which does not contain `a`. -/
theorem reg_log {x ρ : ℝ} (c a : ℝ) (h : ρ ≤ |x - a|) : (Cell.half x ρ).Reg fun z : ℂ => c * Real.log ‖z - a‖ := by
  refine S03F4.reg_of_contDiffOn (.half x ρ) (contDiffOn_const.mul (ContDiffOn.log (fun z hz => ?_) fun z hz => ?_))
  all_goals
    have h1 : dist z (x : ℂ) < ρ := hz.1
    have h2 : z - a ≠ 0 := fun h0 => by
      rw [sub_eq_zero.1 h0, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h1
      linarith
  · exact ((contDiffAt_norm ℝ h2).comp z (contDiffAt_id.sub contDiffAt_const)).contDiffWithinAt
  · exact norm_ne_zero_iff.2 h2

end MoT.S11P
