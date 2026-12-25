import MoT.S15A52C
import MoT.S03F2
import MoT.S03F4
import MoT.S11ZA2A

/-!
# 15.A52, part D: near the contact the field is absolutely continuous with respect to the model `G`

3.F2 (splitting in a half-disk) and 3.F4 (b) (regular additions): two free fields with pins off the half-disk of radius `r`, each with a smooth
addition, have equivalent laws on every smaller half-disk about `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A52

open MoT.Anc MoT.Sk15 MoT.S03F1
open MoT.S03F2 (Cell IsMixed)
open MoT.S03F4 (Equi)

variable {σ σ' : Measure ℂ} {r s : ℝ} {g g' : ℂ → ℝ}

theorem dom_le (r : ℝ) : (Cell.half 0 r).dom ≤ hWin := inf_le_right

theorem dom_mono (h : s ≤ r) : (Cell.half 0 s).dom ≤ (Cell.half 0 r).dom :=
  inf_le_inf_right _ (Metric.ball_subset_ball h)

theorem dom_eq (r : ℝ) : ballWin hWin r = (Cell.half 0 r).dom := by
  refine SetLike.ext fun z => (S11ZA2.mem_ballH (r := r) (z := z)).trans ?_
  show _ ↔ z ∈ Metric.ball ((0 : ℝ) : ℂ) r ∧ 0 < z.im
  rw [Complex.ofReal_zero, mem_ball_zero_iff]

/-- In a half-disk off the pin the field with a smooth addition is equivalent to the mixed field. -/
theorem cell_equi (hσ : IsPin hWin σ) (hs : 0 < s) (hsr : s < r) (h0 : σ (Metric.ball 0 r) = 0) (hgc : ContinuousOn g (points hWin))
    (hg : ContDiffOn ℝ 1 g (Cell.half 0 r).body) :
    ∃ Z : HField → Fld (Cell.half 0 r).dom, IsMixed 0 r (gaussField hWin (pinKer kerH σ)) Z ∧
      Equi ((gaussField hWin (pinKer kerH σ)).map fun h => restrictField (Cell.half 0 s).dom (h + regular hWin g))
        ((gaussField hWin (pinKer kerH σ)).map fun h => restrictField (Cell.half 0 s).dom (Z h)) := by
  have hG := isGauss_id.2 (isGaussField_pin Flat.half hσ)
  set P := gaussField hWin (pinKer kerH σ)
  have := hG.prob
  obtain ⟨Z, R, S⟩ := S03F2.split Flat.half hσ hG (ι := Unit) (fun _ => Cell.half 0 r) (fun _ => rfl)
    (fun i j h => absurd (Subsingleton.elim i j) h) (fun _ => by
      show σ (Metric.ball ((0 : ℝ) : ℂ) r) = 0
      rw [Complex.ofReal_zero]; exact h0)
  have hZ : IsMixed 0 r P (Z ()) := S.loc ()
  refine ⟨Z (), hZ, ?_⟩
  have hle := dom_le r
  have hss := dom_mono hsr.le
  let A : HField → Fld (Cell.half 0 r).dom := fun k => restrictField (Cell.half 0 r).dom k + regular (Cell.half 0 r).dom g
  have hA : Measurable A := (S11ZG.measurable_add_fld _).comp (Lib.N2_3R.measurable_restrictField hle)
  have hgD : LocallyIntegrableOn g (points (Cell.half 0 r).dom) := S03S2.loc_cont (hgc.mono hle)
  have hr' : ∀ᵐ ω ∂P, ∃ k, (Cell.half 0 r).Reg k ∧ A (R ω) = regular (Cell.half 0 r).dom k := by
    filter_upwards [S.harm ()] with ω ⟨g0, hg0, e⟩
    have hc : ContDiffOn ℝ 1 g0 (Cell.half 0 r).body := fun z hz =>
      ((hg0.1 z hz.1).1.of_le (by norm_num)).contDiffWithinAt
    have hcD : ContinuousOn g0 (points (Cell.half 0 r).dom) := hc.continuousOn.mono fun z hz => ⟨hz.1, (show 0 < z.im from hz.2).le⟩
    refine ⟨fun z => g0 z + g z, S03F4.reg_of_contDiffOn _ (hc.add hg), ?_⟩
    show restrictField (Cell.half 0 r).dom (R ω) + regular (Cell.half 0 r).dom g = _
    rw [e, S03S2.reg_add (S03S2.loc_cont hcD) hgD]
  have hi : IndepFun (Z ()) (fun ω => (A (R ω), ())) P :=
    S.rest.comp (measurable_pi_apply ()) (hA.prodMk measurable_const)
  have hmA : Measurable fun ω => A (R ω) := hA.comp S.meas
  have h := (S03F4.local_equiv_cond (Cell.half 0 r) hs hsr hZ hmA.aemeasurable (W := fun _ => ()) aemeasurable_const hi hr').2
  have hrs := Lib.N2_3R.measurable_restrictField (V := (Cell.half 0 s).dom) hss
  have m1 : Measurable fun ω => restrictField (Cell.half 0 s).dom (Z () ω + A (R ω)) := hrs.comp (S03S2.meas_add hZ.1 hmA)
  have m2 : Measurable fun ω => restrictField (Cell.half 0 s).dom (Z () ω) := hrs.comp hZ.1
  have p1 : ∀ B : HField → Fld (Cell.half 0 s).dom, Measurable B →
      Measure.map Prod.snd (Measure.map (fun ω => ((A (R ω), ()), B ω)) P) = Measure.map B P := fun B hB =>
    Measure.map_map measurable_snd ((hmA.prodMk measurable_const).prodMk hB)
  have q1 := h.1.map measurable_snd
  have q2 := h.2.map measurable_snd
  have e0 : P.map (fun h => restrictField (Cell.half 0 s).dom (h + regular hWin g)) =
      P.map fun ω => restrictField (Cell.half 0 s).dom (Z () ω + A (R ω)) := by
    refine Measure.map_congr ?_
    filter_upwards [S.inside ()] with ω hω
    have hω' : restrictField (Cell.half 0 r).dom ω = Z () ω + restrictField (Cell.half 0 r).dom (R ω) := hω
    rw [← S03S2.rest_rest hss hle, S03S2.rest_add hle, S03S2.rest_reg hle (S03S2.loc_cont hgc), hω', add_assoc]
  rw [e0]
  constructor
  · have := q1; erw [p1 _ m1, p1 _ m2] at this; exact this
  · have := q2; erw [p1 _ m1, p1 _ m2] at this; exact this

/-- **Two pinned fields near `0`.** -/
theorem near_ac (hσ : IsPin hWin σ) (hσ' : IsPin hWin σ') (hs : 0 < s) (hsr : s < r) (h0 : σ (Metric.ball 0 r) = 0)
    (h0' : σ' (Metric.ball 0 r) = 0) (hgc : ContinuousOn g (points hWin)) (hg : ContDiffOn ℝ 1 g (Cell.half 0 r).body)
    (hgc' : ContinuousOn g' (points hWin)) (hg' : ContDiffOn ℝ 1 g' (Cell.half 0 r).body) :
    ((gaussField hWin (pinKer kerH σ)).map fun h => near s (h + regular hWin g)) ≪
      (gaussField hWin (pinKer kerH σ')).map fun h => near s (h + regular hWin g') := by
  obtain ⟨Z, hZ, h1, -⟩ := cell_equi hσ hs hsr h0 hgc hg
  obtain ⟨Z', hZ', -, h2⟩ := cell_equi hσ' hs hsr h0' hgc' hg'
  have hl : (gaussField hWin (pinKer kerH σ)).map Z = (gaussField hWin (pinKer kerH σ')).map Z' := by
    rw [(S03A1A.mixed_gauss hZ).map_eq, (S03A1A.mixed_gauss hZ').map_eq]
  have hrs := Lib.N2_3R.measurable_restrictField (V := (Cell.half 0 s).dom) (dom_mono hsr.le)
  have h3 : ((gaussField hWin (pinKer kerH σ)).map fun h => restrictField (Cell.half 0 s).dom (Z h)) =
      (gaussField hWin (pinKer kerH σ')).map fun h => restrictField (Cell.half 0 s).dom (Z' h) := by
    have := congrArg (Measure.map (restrictField (Cell.half 0 s).dom)) hl
    rwa [Measure.map_map hrs hZ.1, Measure.map_map hrs hZ'.1] at this
  rw [h3] at h1
  have key : ∀ W : Window, W = (Cell.half 0 s).dom →
      ((gaussField hWin (pinKer kerH σ)).map fun h => restrictField W (h + regular hWin g)) ≪
        (gaussField hWin (pinKer kerH σ')).map fun h => restrictField W (h + regular hWin g') := by
    rintro W rfl; exact h1.trans h2
  exact key _ (dom_eq s)

/-- **Near the contact the field in the chart is absolutely continuous with respect to the model `G`.** -/
theorem fld_ac {x γ θ : ℝ} (hx : 0 < x) (hs : 0 < s) (hsx : s < 1 - x) :
    ((modelH θ).map (chg γ hWin (fromContact x))).map (near s) ≪ (modelH 0).map (near s) := by
  have hx1 : 0 < 1 - x := hs.trans hsx
  have h0 : semi (Metric.ball 0 (1 - x)) = 0 := by
    have : ∀ᵐ w ∂semi, w ∉ Metric.ball (0 : ℂ) (1 - x) := by
      filter_upwards [semi_norm] with w hw
      rw [mem_ball_zero_iff, hw]; linarith
    exact measure_eq_zero_iff_ae_notMem.2 this
  have h0' : pin x (Metric.ball 0 (1 - x)) = 0 := by
    have : ∀ᵐ w ∂pin x, w ∉ Metric.ball (0 : ℂ) (1 - x) := by
      filter_upwards [pin_radius hx] with w hw
      rw [mem_ball_zero_iff]
      have h := norm_sub_norm_le (1 : ℂ) w
      rw [norm_one, norm_sub_rev, hw] at h
      linarith
    exact measure_eq_zero_iff_ae_notMem.2 this
  have hsm : ContDiffOn ℝ 1 (gx γ θ x) (Cell.half 0 (1 - x)).body := by
    refine contDiffOn_const.add (contDiffOn_const.mul (ContDiffOn.log (ContDiffOn.norm ℝ (contDiffOn_const.sub contDiffOn_id) ?_) ?_))
    all_goals
      intro z hz
      have h1 : ‖z‖ < 1 - x := by have := hz.1; rwa [Complex.ofReal_zero, mem_ball_zero_iff] at this
      have h2 : (1 : ℂ) - z ≠ 0 := fun h => by
        rw [← sub_eq_zero.1 h, norm_one] at h1; linarith
      first | exact h2 | exact norm_ne_zero_iff.2 h2
  have mn := S11ZG.measurable_near (U := hWin) s
  have e : ∀ (μ : Measure HField) (f : HField), (μ.map fun h => h + f).map (near s) = μ.map fun h => near s (h + f) := fun μ f =>
    Measure.map_map mn (S11ZG.measurable_add_fld f)
  have hz : (fun z : ℂ => -(0 : ℝ) * Real.log ‖z‖) = fun _ => 0 := by funext z; simp
  rw [fld_law hx]
  unfold modelH Gx
  rw [e, e, hz]
  exact near_ac (isPin_pin hx) semi_isPin hs hsx h0' h0 gx_cont hsm continuousOn_const contDiffOn_const

end MoT.S15A52
