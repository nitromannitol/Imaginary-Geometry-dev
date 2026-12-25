import MoT.S03A10AI
import MoT.S03F4J

/-!
# A10a, part M: the averages of the field tend to the field

`smooth_lim`: `∫ φ(w) Z_ε(w) dw → Z φ` in `L²` for a zero boundary field on a disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint TopologicalSpace
open scoped NNReal ENNReal Real

namespace MoT.S03A10A

open MoT.Anc MoT.S03A1A MoT.S03S2 MoT.Sk03

theorem mt_sm {U : Window} (hU : Bornology.IsBounded (points U)) {ε : ℝ} (hε : 0 < ε) {y : ℂ} (h1 : S03A3.cut U ε y = 1)
    (hy : Metric.closedBall y (Real.exp (-(-Real.log ε))) ⊆ points U) : mt U rb (-Real.log ε) y = S03A3.sm hU hε y := by
  ext x
  rw [mt_coe isMoll_rb hy, S03A3.sm_apply, h1, one_mul]
  unfold atScale S03A3.mol
  rw [Real.exp_neg, Real.exp_log hε, inv_pow]
  congr 1

theorem bump_of {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) {R : ℝ} (hR : 0 < R) (h : ∀ y, R < ‖y‖ → φ y = 0) :
    ∃ A, 0 ≤ A ∧ S03A3.IsBump 0 R A φ := by
  obtain ⟨L, hL⟩ := hφ.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hφ.continuous
  refine ⟨max B (L * R), le_max_of_le_right (by positivity), fun w hw => h w (by simpa using hw), fun w => (hB w).trans (le_max_left _ _), fun w w' => ?_⟩
  have h1 := hL.dist_le_mul w w'
  rw [Real.dist_eq, dist_eq_norm] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [le_div_iff₀ hR]; exact le_max_right _ _

theorem smooth_lim {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {z : ℂ} {r : ℝ} {Z : Ω → Fld (ballW z r)} (hZ : GFF P Z fun _ => 0)
    (φ : Test (ballW z r)) :
    (∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ T : Fld (ballW z r), Integrable fun w => φ w * ev (ballW z r) rb ((-Real.log ε, w), T)) ∧
      Tendsto (fun ε : ℝ => eLpNorm (fun ω => (∫ w, φ w * ev (ballW z r) rb ((-Real.log ε, w), Z ω)) - Z ω φ) 2 P) (𝓝[>] 0) (𝓝 0) := by
  have hU : Bornology.IsBounded (points (ballW z r)) := Metric.isBounded_ball
  have hKc : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport
  obtain ⟨δ, hδ, hδV⟩ := hKc.exists_cthickening_subset_open (ballW z r).isOpen φ.tsupport_subset
  let K' : Compacts ℂ := ⟨Metric.cthickening δ (tsupport (φ : ℂ → ℝ)), hKc.cthickening⟩
  obtain ⟨R₀, hR0⟩ := hKc.isBounded.subset_closedBall 0
  set R := max R₀ 1 with hRdef
  have hRp : 0 < R := lt_max_of_lt_right one_pos
  have hR : ∀ y, R < ‖y‖ → φ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => by
    have := hR0 h; rw [Metric.mem_closedBall, dist_zero_right] at this; linarith [le_max_left R₀ 1]
  have hφs : ∀ y, φ y ≠ 0 → y ∈ tsupport (φ : ℂ → ℝ) := fun y hy => subset_tsupport _ hy
  obtain ⟨A, hA0, hA⟩ := bump_of (φ.contDiff.of_le (by exact_mod_cast le_top)) φ.hasCompactSupport hRp hR
  obtain ⟨C, hC0, hC⟩ := S03A3.var_le hU
  have hnear : ∀ {ε : ℝ}, ε ≤ δ / 3 → ∀ y x, φ y ≠ 0 → ‖x - y‖ ≤ 3 * ε → x ∈ Metric.cthickening δ (tsupport (φ : ℂ → ℝ)) := fun {ε} h y x hy hyx =>
    Metric.mem_cthickening_of_dist_le x y δ _ (hφs y hy) (by rw [dist_eq_norm]; linarith)
  have hcut : ∀ {ε : ℝ}, 0 < ε → ε ≤ δ / 3 → ∀ y, φ y ≠ 0 → S03A3.cut (ballW z r) ε y = 1 := fun {ε} hε h y hy =>
    S03A3.cut_one hε (S03A3.le_infDist_of hU fun x hx => hδV (hnear h y x hy (by rw [← dist_eq_norm, dist_comm]; exact hx.le)))
  have heq : ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ δ / 3 → ∀ (T : Fld (ballW z r)) (w : ℂ),
      φ w * ev (ballW z r) rb ((-Real.log ε, w), T) = φ w * T (S03A3.sm hU hε w) := by
    intro ε hε h T w
    by_cases h0 : φ w = 0
    · rw [h0, zero_mul, zero_mul]
    have hb : Metric.closedBall w (Real.exp (-(-Real.log ε))) ⊆ points (ballW z r) := by
      rw [exp_sl hε]
      exact fun x hx => hδV (hnear h w x h0 (by have := mem_closedBall_iff_norm.1 hx; linarith))
    rw [ev_eq hb, mt_sm hU hε (hcut hε h w h0) hb]
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ δ / 3 ∧ ε ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < δ / 3 by positivity)),
      nhdsWithin_le_nhds (Iic_mem_nhds (one_pos (α := ℝ)))] with ε a b c using ⟨a, b, c⟩
  refine ⟨hsmall.mono fun ε h T => ?_, ?_⟩
  · simp_rw [heq h.1 h.2.1 T]
    have hcont : Continuous fun w => φ w * T (S03A3.sm hU h.1 w) := φ.contDiff.continuous.mul (T.continuous.comp (S03A3.sm_cont hU h.1))
    exact hcont.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
  · have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal √(C * (A * ε / R) ^ 2 * (R + 2) ^ 15)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun ε : ℝ => ENNReal.ofReal √(C * (A * ε / R) ^ 2 * (R + 2) ^ 15) := ENNReal.continuous_ofReal.comp (by fun_prop)
      have h0 := hc.tendsto 0
      simp only [mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, Real.sqrt_zero, ENNReal.ofReal_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun _ => zero_le) (hsmall.mono ?_)
    rintro ε ⟨hε, h1, h2⟩
    have hp := fun T : Fld (ballW z r) => S03A3.pair_cv hU T φ.contDiff.continuous (K := K') hδV hR hε
      (fun y x hy hyx => hnear h1 y x hy (by linarith)) (hcut hε h1)
    obtain ⟨I, hI, -⟩ := hp 0
    have hI' : ∀ T : Fld (ballW z r), T I = ∫ y, φ y * T (S03A3.sm hU hε y) := fun T => by
      obtain ⟨J, hJ, e⟩ := hp T
      rw [← e]; congr 1
      ext x; rw [hI, hJ]
    have e1 : (fun ω => (∫ w, φ w * ev (ballW z r) rb ((-Real.log ε, w), Z ω)) - Z ω φ) = fun ω => Z ω (I - φ) := by
      funext ω
      simp_rw [heq hε h1 (Z ω)]
      rw [← hI' (Z ω), map_sub]
    rw [e1, eLpNorm_eq_sqrt ((gau_zb hZ).memLp (ker_zb z r) (φ := I - φ) trivial).integrable_sq, S03F4.zb_sq (gff_iff_zb.1 hZ).2]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    have e2 : ∀ x, (I - φ) x = I x - φ x := fun x => rfl
    refine hC (I - φ) 0 (R + 2) (A * ε / R) (by positivity) (by positivity) (fun x => ?_) fun x hx => ?_
    · rw [e2, hI, abs_sub_comm]
      exact S03A3.cv_sub_le hA hRp φ.contDiff.continuous hε x
    · have h4 : R + 2 ≤ (R + 2) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      rw [sub_zero] at hx
      rw [e2, hI, hR x (by linarith), S03A3.cv_supp hA hε (by rw [sub_zero]; linarith), sub_zero]

end MoT.S03A10A
