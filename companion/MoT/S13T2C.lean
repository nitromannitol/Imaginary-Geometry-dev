import IGBlueprint.Lib.N72_7FinAcsMea
import MoT.S13T2D

/-!
# 13.V1, part C: a gauge for every decorated bead, thick or thin

`sc`: the first radius with the area `min (half of the total area) 1`, made from the areas in all dilated charts at once (`Mass`, `Tot`), so it
is Borel and follows dilations for EVERY field. `Nrm`: the decorated field in the chart of this radius, a Borel function of the bead.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13T2

open MoT.Anc

variable {γ : ℝ} {n : ℕ}

/-! ## The radius -/

def lev (γ : ℝ) (h : HField) : ℝ≥0∞ := min (Tot γ h / 2) 1

theorem lev_dl (h : HField) {t : ℝ} (ht : 0 < t) : lev γ (dl γ t h) = lev γ h := by unfold lev; rw [tot_dl h ht]

/-- The supremum of the radii with less area than `lev`. -/
def sc (γ : ℝ) (h : HField) : ℝ≥0∞ := ⨆ q : ℚ, if 0 < (q : ℝ) ∧ Mass γ h q < lev γ h then ENNReal.ofReal q else 0

theorem le_sc {h : HField} {r : ℝ} (hr : Mass γ h r < lev γ h) : ENNReal.ofReal r ≤ sc γ h := by
  refine le_of_forall_lt fun c hc => ?_
  have hc' : c ≠ ⊤ := (hc.trans_le le_top).ne
  rw [ENNReal.lt_ofReal_iff_toReal_lt hc'] at hc
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hc
  have h0 : 0 < (q : ℝ) := ENNReal.toReal_nonneg.trans_lt h1
  refine lt_of_lt_of_le ((ENNReal.lt_ofReal_iff_toReal_lt hc').2 h1) (le_iSup_of_le q ?_)
  rw [ite_eq_left ⟨h0, (mass_mono h h2.le).trans_lt hr⟩]

theorem sc_le {h : HField} {r : ℝ} (hr : lev γ h ≤ Mass γ h r) : sc γ h ≤ ENNReal.ofReal r := by
  refine iSup_le fun q => ?_
  split_ifs with h1
  · exact ENNReal.ofReal_le_ofReal (le_of_not_gt fun hlt => (hr.trans (mass_mono h hlt.le)).not_gt h1.2)
  · exact zero_le

theorem sc_dl_le (h : HField) {t : ℝ} (ht : 0 < t) : ENNReal.ofReal t * sc γ (dl γ t h) ≤ sc γ h := by
  conv_lhs => unfold sc
  rw [ENNReal.mul_iSup]
  refine iSup_le fun q => ?_
  split_ifs with h1
  · rw [← ENNReal.ofReal_mul ht.le]
    refine le_sc ?_
    have := h1.2
    rwa [mass_dl h ht, lev_dl h ht] at this
  · simp

theorem sc_dl (h : HField) {t : ℝ} (ht : 0 < t) : sc γ (dl γ t h) = ENNReal.ofReal t⁻¹ * sc γ h := by
  have hi := inv_pos.2 ht
  have e : dl γ t⁻¹ (dl γ t h) = h := by rw [dl_dl hi ht, mul_inv_cancel₀ ht.ne', dl_one]
  refine le_antisymm ?_ ?_
  · have h1 := mul_le_mul_right (sc_dl_le (γ := γ) h ht) (ENNReal.ofReal t⁻¹)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul hi.le, inv_mul_cancel₀ ht.ne', ENNReal.ofReal_one, one_mul] at h1
  · have h1 := sc_dl_le (γ := γ) (dl γ t h) hi
    rwa [e] at h1

theorem measurable_sc (γ : ℝ) : Measurable (sc γ) := by
  refine Measurable.iSup fun q => Measurable.ite ?_ measurable_const measurable_const
  exact (MeasurableSet.const _).inter (measurableSet_lt ((measurable_mass γ).comp measurable_prodMk_right)
    (((measurable_tot γ).div_const 2).min measurable_const))

/-! ## The decorated field in the chart of the radius -/

theorem conf_real {a : ℝ} (ha : 0 < a) : (a : ℂ) ≠ 0 ∧ Conf (mulChart a) hWin hWin := ⟨Complex.ofReal_ne_zero.2 ha.ne', conf_mul_half ha⟩

theorem measurable_read {A B Z : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Z] {m : A × ℝ → Z} (hm : Measurable m) :
    Measurable fun q : (A × B) × ℝ => m (q.1.1, q.2) :=
  hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

theorem measurable_choose {A Z : Type} [MeasurableSpace A] [MeasurableSpace Z] {m : A × ℝ → Z} (hm : Measurable m) {s : A → ℝ} (hs : Measurable s)
    (z : Z) : Measurable fun p => if 0 < s p then m (p, Real.log (s p)) else z :=
  Measurable.ite (measurableSet_lt measurable_const hs) (hm.comp (measurable_id.prodMk (Real.measurable_log.comp hs))) measurable_const

theorem measurable_mulDec (γ : ℝ) (n : ℕ) : Measurable fun q : Dec hWin n × ℝ => mulDec γ ((Real.exp q.2 : ℝ) : ℂ) q.1 := by
  have h0 : Measurable fun q : Dec hWin n × ℝ => dl γ (Real.exp q.2) q.1.1 :=
    measurable_read (measurable_dl γ)
  refine Measurable.prodMk h0 (measurable_pi_iff.2 fun i => ?_)
  have h1 := _root_.IGBlueprint.Lib.N72_7Fin.Acs.dil_meas (Ω := Dec hWin n × ℝ) (N := fun q => q.1.2 i) (a := fun q => (Real.exp q.2)⁻¹)
    ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)) (Real.measurable_exp.comp measurable_snd).inv fun q => inv_pos.2 (Real.exp_pos _)
  refine (congrArg Measurable (funext fun q => ?_)).mp h1
  show (q.1.2 i).map (dilation _) = (q.1.2 i).map (atInfinity (mulChart ((Real.exp q.2 : ℝ) : ℂ)⁻¹))
  rw [← Complex.ofReal_inv]; rfl

def Nrm (γ : ℝ) (p : Dec hWin n) : Dec hWin n := if 0 < (sc γ p.1).toReal then mulDec γ (((sc γ p.1).toReal : ℝ) : ℂ) p else (0, fun _ => default)

theorem nrm_mulDec (p : Dec hWin n) {t : ℝ} (ht : 0 < t) : Nrm γ (mulDec γ (t : ℂ) p) = Nrm γ p := by
  have hi := inv_pos.2 ht
  have e : (sc γ (mulDec γ (t : ℂ) p).1).toReal = t⁻¹ * (sc γ p.1).toReal := by
    show (sc γ (dl γ t p.1)).toReal = _
    rw [sc_dl _ ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal hi.le]
  unfold Nrm
  rw [e]
  by_cases h0 : 0 < (sc γ p.1).toReal
  · have h1 := mul_pos hi h0
    rw [ite_eq_left h0, ite_eq_left h1, mulDec_mul γ (conf_real ht).1 (conf_real h1).1 (conf_real ht).2 (conf_real h1).2, ← Complex.ofReal_mul,
      mul_inv_cancel_left₀ ht.ne']
  · rw [ite_eq_right h0, ite_eq_right fun h => h0 (pos_of_mul_pos_right h hi.le)]

theorem mk_nrm {p : Dec hWin n} (h : 0 < (sc γ p.1).toReal) : DBead.mk γ (Nrm γ p) = DBead.mk γ p := by
  refine ((DBead.mk_eq_iff γ _ _).2 ⟨_, h, ?_⟩).symm
  unfold Nrm; rw [ite_eq_left h]

theorem measurable_radius (γ : ℝ) : Measurable fun p : Dec hWin n => (sc γ p.1).toReal := ((measurable_sc γ).comp measurable_fst).ennreal_toReal

theorem nrm_eq (γ : ℝ) (p : Dec hWin n) : Nrm γ p =
    if 0 < (sc γ p.1).toReal then mulDec γ ((Real.exp (Real.log (sc γ p.1).toReal) : ℝ) : ℂ) p else (0, fun _ => default) := by
  unfold Nrm
  split_ifs with h
  · rw [Real.exp_log h]
  · rfl

theorem measurable_Nrm (γ : ℝ) : Measurable (Nrm γ (n := n)) :=
  (congrArg Measurable (funext (nrm_eq γ))).mpr (measurable_choose (measurable_mulDec γ n) (measurable_radius γ) _)

/-! ## The radius is positive and finite for good fields -/

theorem radius_pos {h : HField} (H : AreaReadings γ h) (hf : ∀ x, qArea γ h (Metric.ball 0 x) < ⊤) (hT : 0 < qArea γ h univ) :
    0 < (sc γ h).toReal := by
  have hT' : 0 < lev γ h := by unfold lev; rw [tot_eq H]; exact lt_min (ENNReal.half_pos hT.ne') one_pos
  have hL : lev γ h < qArea γ h univ := by
    unfold lev; rw [tot_eq H]
    by_cases ht : qArea γ h univ = ⊤
    · rw [ht]; exact (min_le_right _ _).trans_lt ENNReal.one_lt_top
    · exact (min_le_left _ _).trans_lt (ENNReal.half_lt_self hT.ne' ht)
  have h1 : Tendsto (fun k : ℕ => qArea γ h (Metric.ball 0 (1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
    have h2 : (⋂ k : ℕ, Metric.ball (0 : ℂ) (1 / ((k : ℝ) + 1))) = {0} := by
      ext z
      simp only [mem_iInter, mem_ball_zero_iff, mem_singleton_iff]
      refine ⟨fun hz => ?_, fun hz k => by rw [hz, norm_zero]; positivity⟩
      by_contra h0
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.2 h0)
      exact (hz k).not_gt hk
    have h3 : qArea γ h {0} = 0 := le_antisymm ((measure_mono fun z hz => by
      rw [mem_singleton_iff.1 hz]; exact fun h0 => lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from h0)).trans (qArea_compl h).le) zero_le
    rw [← h3, ← h2]
    refine tendsto_measure_iInter_atTop (fun k => measurableSet_ball.nullMeasurableSet) (fun a b hab => ?_) ⟨0, (hf _).ne⟩
    exact Metric.ball_subset_ball (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab))
  have h4 : Tendsto (fun k : ℕ => qArea γ h (Metric.ball 0 (k : ℝ))) atTop (𝓝 (qArea γ h univ)) := by
    rw [← Metric.iUnion_ball_nat (0 : ℂ)]
    exact tendsto_measure_iUnion_atTop fun a b hab => Metric.ball_subset_ball (by exact_mod_cast hab)
  obtain ⟨k, hk⟩ := (h1.eventually_lt_const hT').exists
  obtain ⟨m, hm⟩ := (h4.eventually_const_lt hL).exists
  rw [← mass_eq H] at hk hm
  refine ENNReal.toReal_pos ((ENNReal.ofReal_pos.2 ?_).trans_le (le_sc hk)).ne' ((sc_le hm.le).trans_lt ENNReal.ofReal_lt_top).ne
  positivity

end MoT.S13T2
