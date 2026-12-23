import IGBlueprint.Lib.N56_1FinTrn
import IGBlueprint.Lib.N24_2FinPath
import IGBlueprint.Lib.N27_3FinReaderB
import IGBlueprint.Lib.N28_1FinSide

/-!
# Node 56.1: the disk statement for almost every initial gap

As in 38.6 (`gapStep`), but `Dk` is not known to be measurable: it holds on a measurable set of full measure for the law of the reciprocal
path (standard Borel codes), and this set is used for the kernel of the future.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N73_1Fin (fut measurable_fut fut_radial wp_given stP st word stP_past)

variable {q ρ μ : ℝ}

/-- The law of the gap at the cut `0`. -/
theorem gap_law (hq : 0 < q) (hρ : -2 < ρ) : (wpLaw q ρ μ).map (fun a => a.X 0) = gapLaw q ρ μ := by
  have hst0 : Measurable fun a : PlaneRay => st 0 a := N73_1Fin.measurable_st 0
  have := (N73_1Fin.wp_law μ hq hρ).1
  have h6 := N73_1Fin.wp_state (μ := μ) hq hρ 0
  have hg1 := (N20_0.gapLaw_probability (μ := μ) hq hρ).1
  have hU : uniformPhase univ = 1 := by
    have h7 : (wpLaw q ρ μ).map (st 0) univ = 1 := by
      rw [Measure.map_apply hst0 MeasurableSet.univ, preimage_univ]; exact measure_univ
    rw [h6, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := gapLaw q ρ μ), mul_one] at h7
    exact h7
  have h9 := congrArg (fun Q : Measure (ℂ × ℝ) => Q.map Prod.snd) h6
  change ((wpLaw q ρ μ).map (st 0)).map Prod.snd = (uniformPhase.prod (gapLaw q ρ μ)).map Prod.snd at h9
  rw [Measure.map_map measurable_snd hst0, Measure.map_snd_prod, hU, one_smul] at h9
  exact h9

/-- An almost sure property of the reciprocal path passes to its law. -/
theorem ae_inward (hq : 0 < q) (hρ : -2 < ρ) {p : Radial → Prop} (h : ∀ᵐ a ∂wpLaw q ρ μ, p (a.inward 0)) :
    ∀ᵐ r ∂(wpLaw q ρ μ).map (fun a => a.inward 0), p r := by
  obtain ⟨-, -, -, -, S, mS, bS, Q, hQ, f, hf, he⟩ := N73_1Fin.exists_disint μ hq hρ
  have hm : AEMeasurable (fun a : PlaneRay => a.inward 0) (wpLaw q ρ μ) := (wp_given (μ := μ) hq hρ 0).2.1
  have hgen := N73_1Fin.wp_gen (μ := μ) hq hρ
  have hC : ∀ᵐ r ∂(wpLaw q ρ μ).map (fun a => a.inward 0), r ∈ N21_3.Cset := by
    refine (ae_map_iff hm N21_3.measurableSet_Cset).2 (hgen.mono fun a ha => ?_)
    have hW := (N28_1Fin.inward_allGen ha.1 0).cont
    refine ⟨hW, fun i => ?_⟩
    by_cases hi : i = 0
    · have e : (a.inward 0).V i = fun t : ℝ≥0 => (a.inward 0).W t - a.X (0 + t) := by
        funext t; simp [PlaneRay.inward, hi]
      rw [e]
      exact hW.sub (ha.2.comp (continuous_const.add NNReal.continuous_coe))
    · have e : (a.inward 0).V i = fun _ => 0 := by funext t; simp [PlaneRay.inward, hi]
      rw [e]; exact continuous_const
  have hs := N24_2Fin.stdAe_radial hC
  rw [he] at h hm hs ⊢
  have h1 := ae_of_ae_map hf.aemeasurable h
  rw [AEMeasurable.map_map_of_aemeasurable hm hf.aemeasurable] at hs ⊢
  exact N27_3Fin.ae_map_std' (N24_2Fin.stdAe_std Q) (hm.comp_measurable hf) hs h1

/-- `Dk` does not depend on the turn in which the force is counted. -/
theorem dk_Sh {r : Radial} (hA : AllGen r.W) (h : Dk (N20_1R.Sh (-(2 * π)) r)) : Dk r := by
  refine dk_of (c := 0) (s := N20_1R.Sh (-(2 * π)) r) hA hA (funext fun t => (zero_add _).symm) (fun t => ?_) h
  have e : (N20_1R.Sh (-(2 * π)) r).V 0 t = r.V 0 t + -(2 * π) := by simp [N20_1R.Sh]
  have e1 : cis (-(2 * π)) = 1 := by
    have h1 := N38_6Fin.cis_mul (2 * π) (-(2 * π))
    have h2 : cis (2 * π) = 1 := by
      unfold cis; push_cast
      exact Complex.exp_two_pi_mul_I
    rw [add_neg_cancel, cis_zero', h2, one_mul] at h1
    exact h1.symm
  rw [e, N38_6Fin.cis_mul, e1, cis_zero', one_mul, mul_one]

/-- **`GapStep` holds.** -/
theorem gapStep : GapStep := by
  intro q ρ μ hq hρ h
  have hpi := Real.pi_pos
  have hP := N73_1Fin.wp_law μ hq hρ
  have := hP.1
  have hgen : ∀ᵐ a ∂wpLaw q ρ μ, a.generated := hP.2.1.mono fun _ h => h.1
  obtain ⟨S, hS, hSD, hS0⟩ := exists_full (ae_inward hq hρ h)
  have hG := wp_given (μ := μ) hq hρ 0
  have h1 := hG.2.2.2.2 univ _ MeasurableSet.univ hS.compl
  have h2 : wpLaw q ρ μ {a | a.past 0 ∈ univ ∧ a.inward 0 ∈ Sᶜ} = 0 := by
    rw [Measure.map_apply_of_aemeasurable hG.2.1 hS.compl] at hS0
    exact measure_mono_null (fun a ha => ha.2) hS0
  rw [h2, preimage_univ, Measure.restrict_univ] at h1
  have hst0 : Measurable fun a : PlaneRay => st 0 a := N73_1Fin.measurable_st 0
  have hkm : Measurable fun z : ℂ × ℝ => fut q ρ μ z Sᶜ := (Measure.measurable_coe hS.compl).comp (measurable_fut hq hρ)
  have h3 : ∀ᵐ a ∂wpLaw q ρ μ, fut q ρ μ (st 0 a) Sᶜ = 0 := by
    have h4 : ∫⁻ a, fut q ρ μ (st 0 a) Sᶜ ∂wpLaw q ρ μ = 0 := by
      rw [h1]
      refine lintegral_congr fun a => ?_
      show _ = fut q ρ μ (stP 0 (a.past 0)) _
      rw [stP_past a le_rfl]
    exact (lintegral_eq_zero_iff (hkm.comp hst0)).1 h4
  -- from the state to the gap
  have h5 : ∀ᵐ a ∂wpLaw q ρ μ, ∀ w, ∀ᵐ r ∂OneRadial q ρ (-μ) w (2 * π - a.X 0), Dk r := by
    filter_upwards [h3, hgen] with a ha hg
    have hX : a.X 0 ∈ Icc 0 (2 * π) := N73_1Fin.mem_Icc_of_generated hg 0
    set v : ℝ := -(st 0 a).1.arg with hv
    have hx' : 2 * π - a.X 0 ∈ Icc 0 (2 * π) := ⟨by linarith [hX.2], by linarith [hX.1]⟩
    have e : v - a.X 0 + 2 * π - v = 2 * π - a.X 0 := by ring
    have h6 := N28_1Fin.radial_reciprocal_map (q := q) (μ := -μ) (w := v) (v := v - a.X 0) hρ (by rw [e]; exact hx')
    rw [e] at h6
    rw [fut_radial hq hρ hX] at ha
    refine ae_turn hq hρ hx' (w := v) (fun c r => tn_dk) ?_
    have hS' : MeasurableSet (N20_1R.Sh (-(2 * π)) ⁻¹' S) := N20_1R.measurable_Sh _ hS
    have h7 : ∀ᵐ r ∂OneRadial q ρ (-μ) v (2 * π - a.X 0), r ∈ N20_1R.Sh (-(2 * π)) ⁻¹' S := by
      rw [← h6]
      refine (ae_map_iff (N20_1R.measurable_Sh _).aemeasurable hS').2 ?_
      refine (measure_eq_zero_iff_ae_notMem.1 ha).mono fun r hr => ?_
      show N20_1R.Sh (-(2 * π)) (N20_1R.Sh (2 * π) r) ∈ S
      rw [N20_1R.Sh_Sh]; exact not_not.1 hr
    filter_upwards [h7, N23_1Fin.ae_allGen (w := v) (μ := -μ) hq hρ hx'] with r h8 h9
    exact dk_Sh h9 (hSD _ h8)
  have hXm : Measurable fun a : PlaneRay => a.X 0 := measurable_snd.comp hst0
  have h6 : ∀ᵐ y ∂gapLaw q ρ μ, ∀ w, ∀ᵐ r ∂OneRadial q ρ (-μ) w (2 * π - y), Dk r := by
    obtain ⟨-, -, -, -, S, mS, bS, Q, hQ, f, hf, he⟩ := N73_1Fin.exists_disint μ hq hρ
    rw [← gap_law hq hρ]
    rw [he] at h5 ⊢
    rw [Measure.map_map hXm hf]
    exact N27_3Fin.ae_map_std' (N24_2Fin.stdAe_std Q) (hXm.comp hf).aemeasurable (N24_2Fin.stdAe_std _)
      (ae_of_ae_map hf.aemeasurable h5)
  have h7 := (N38_6Fin.restrict_ac_gapLaw μ hq hρ).ae_le h6
  rw [ae_restrict_iff' measurableSet_Ioo]
  have h7' := (ae_restrict_iff' measurableSet_Ioo).1 h7
  filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume (2 * π)).ae h7'] with x hx hxm
  have h9 := hx ⟨by linarith [hxm.2], by linarith [hxm.1]⟩
  rwa [sub_sub_cancel] at h9

end IGBlueprint.Lib.N56_1Fin
