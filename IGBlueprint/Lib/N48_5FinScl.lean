import IGBlueprint.Lib.N48_5FinPai
import IGBlueprint.Lib.N36_2FinScl
import IGBlueprint.Lib.N49_2FinUni

/-!
# Node 48.5: the rule at fixed centres

`Gd K z`: at the fixed point `z` the order of the plain filling is the rule, for almost every second point. It holds for almost every `z`, and it does not
depend on the scale. So it holds at the centres `N49_2Fin.cen s ε` for a sequence of `ε` with the limit zero (`exists_levels`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N48_5Fin.Cen

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (Cts RT Crd)

variable {K : ℝ}

/-- At the point `z` the order of the plain filling is the rule. -/
def Gd (K : ℝ) (z : ℂ) : Prop := ∀ᵐ g ∂Word.bare.field K, ∀ᵐ w ∂HA, (Prior (plainFill K g) w z ↔ Rule K z w g)

/-- The triples with the order of the rule. -/
def Mt (K : ℝ) : Set ((ℂ × ℂ) × HField) := {q | Prior (plainFill K q.2) q.1.2 q.1.1 ↔ q ∈ Rst K}

theorem meas_Mt (S : N49_2Fin.Steps) (hK : narrow K) : MeasurableSet (Mt K) :=
  ((((S.sort K hK).1.1.comp measurable_snd).prodMk measurable_fst) N49_2Fin.meas_prior).iff (S.measP K hK).2

theorem gd_iff (S : N49_2Fin.Steps) (hK : narrow K) {z : ℂ} (hz : z ∈ H) :
    Gd K z ↔ ∀ᵐ g ∂Word.bare.field K, ∀ᵐ w ∂HA, ((z, w), g) ∈ Mt K := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> filter_upwards [h, cts_ae S hK hz] with g a b <;> filter_upwards [a, N36_2Fin.Fub.HA_mem] with w c d
  · exact c.trans (mem_Rst hz d b).symm
  · exact c.trans (mem_Rst hz d b)

theorem gd_ae (S : N49_2Fin.Steps) (hK : narrow K) : ∀ᵐ z ∂HA, Gd K z := by
  filter_upwards [Measure.ae_ae_of_ae_prod (pairStep S K hK), N36_2Fin.Fub.HA_mem] with z a hz
  rw [gd_iff S hK hz]
  have hm : MeasurableSet {p : ℂ × HField | ((z, p.1), p.2) ∈ Mt K} :=
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) (meas_Mt S hK)
  refine (Measure.ae_ae_comm (p := fun w g => ((z, w), g) ∈ Mt K) hm).1 ?_
  filter_upwards [a, N36_2Fin.Fub.HA_mem] with w b hw
  filter_upwards [b, cts_ae S hK hz] with g c d
  exact c.trans (mem_Rst hz hw d).symm

theorem crd_scale {t : ℝ} (ht : 0 < t) : Crd (fun z : ℂ => (t : ℂ) * z) :=
  ⟨(N36_2Fin.Scl.bij_scale ht).1, (N36_2Fin.Scl.bij_scale ht).2.injOn, (N36_2Fin.Scl.bij_scale ht).2.mapsTo⟩

/-- **The scale.** -/
theorem gd_scale (S6 : N36_2Fin.Steps) (S : N49_2Fin.Steps) (hK : narrow K) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ∈ H) (h : Gd K (t * z)) : Gd K z := by
  obtain ⟨hm, hl⟩ := N36_2Fin.Scl.law_scale K ht
  have hz' : (t : ℂ) * z ∈ H := (crd_scale ht).maps hz
  have hset : MeasurableSet {g : HField | ∀ᵐ w ∂HA, ((z, w), g) ∈ Mt K} := by
    have hm2 : MeasurableSet {p : HField × ℂ | ((z, p.2), p.1) ∈ Mt K} :=
      ((measurable_const.prodMk measurable_snd).prodMk measurable_fst) (meas_Mt S hK)
    exact N49_2Fin.ae_meas hm2
  have hc : ∀ᵐ g ∂Word.bare.field K, Cts (RT K z (scaleField t g)) ∧ N36_2Fin.Sparse (plainFill K (scaleField t g)) ∧
      (plainFill K (scaleField t g)).trace = closure half := by
    have h1 : ∀ᵐ g ∂N36_2Fin.J K, Cts (RT K z g) ∧ N36_2Fin.Sparse (plainFill K g) ∧ (plainFill K g).trace = closure half := by
      filter_upwards [cts_ae S hK hz, (S.sort K hK).2, (S.sort K hK).1.2.2.1] with g a b c using ⟨a, b.2, c.2.2.2.1⟩
    rw [← hl] at h1
    exact ae_of_ae_map hm.aemeasurable h1
  rw [gd_iff S hK hz]
  change ∀ᵐ g ∂N36_2Fin.J K, _
  rw [← hl, ae_map_iff hm.aemeasurable hset]
  filter_upwards [h, (S6.repaired K hK.1).1.2.2.1 t ht, hc] with g a b ⟨c, c2, c3⟩
  filter_upwards [N49_1Fin.ae_chart (crd_scale ht) a, N36_2Fin.Fub.HA_mem] with w d hw
  have h2 : Prior (plainFill K (scaleField t g)) w z ↔ Prior (plainFill K g) (t * w) (t * z) := by
    rw [← b]; exact (N36_2Fin.Scl.prior_dil ht c2 c3 hz hw).symm
  exact h2.trans (d.trans ((N36_2Fin.Scl.rule_scale K ht hz w g).symm.trans (mem_Rst hz hw c).symm))

/-- A horizontal line with good points almost everywhere. -/
theorem exists_line (S : N49_2Fin.Steps) (hK : narrow K) : ∃ y : ℝ, 0 < y ∧ ∀ᵐ x : ℝ, Gd K (x + y * Complex.I) := by
  have h1 := gd_ae S hK
  rw [ae_restrict_iff' N36_2Fin.isOpen_H.measurableSet] at h1
  have h2 := (Complex.volume_preserving_equiv_real_prod.symm).quasiMeasurePreserving.ae h1
  have h3 := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h2)
  have h4 : ∃ᶠ y in ae (volume : Measure ℝ), 0 < y := by
    rw [frequently_ae_iff]
    show volume (Ioi (0:ℝ)) ≠ 0
    simp
  obtain ⟨y, hy, h5⟩ := (h4.and_eventually h3).exists
  refine ⟨y, hy, h5.mono fun x hx => ?_⟩
  have e : Complex.measurableEquivRealProd.symm (x, y) = x + y * Complex.I := by
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
  have h6 := hx
  simp only [Prod.swap] at h6
  rw [e] at h6
  exact h6 (by show 0 < Complex.im _; simpa using hy)

theorem pick {p : ℝ → Prop} (h : ∀ᵐ x : ℝ, p x) (a : ℝ) : ∃ x ∈ Ioo a (a + 1), p x := by
  have h4 : ∃ᶠ x in ae (volume : Measure ℝ), x ∈ Ioo a (a + 1) := by
    rw [frequently_ae_iff]
    show volume (Ioo a (a + 1)) ≠ 0
    simp
  obtain ⟨x, h1, h2⟩ := (h4.and_eventually h).exists
  exact ⟨x, h1, h2⟩

/-- The argument of a point far on the right is small. -/
theorem arg_lim {y : ℝ} {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) : Tendsto (fun n => ((x n : ℂ) + y * Complex.I).arg) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => (1 : ℂ) + (y / x n : ℝ) * Complex.I) atTop (𝓝 (1 + (0 : ℝ) * Complex.I)) :=
    tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto _).comp (hx.const_div_atTop y)).mul tendsto_const_nhds)
  have h2 : Tendsto (fun n => ((1 : ℂ) + (y / x n : ℝ) * Complex.I).arg) atTop (𝓝 0) := by
    have := (Complex.continuousAt_arg (x := 1) (by simp)).tendsto
    rw [Complex.arg_one] at this
    refine this.comp ?_
    simpa using h1
  refine h2.congr' ?_
  filter_upwards [hx.eventually_gt_atTop 0] with n hn
  have e : (x n : ℂ) + y * Complex.I = (x n : ℂ) * (1 + (y / x n : ℝ) * Complex.I) := by
    have : (x n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
    push_cast; field_simp
  rw [e, Complex.arg_real_mul _ hn]

/-- The direction of a good point is good. -/
theorem gd_dir (S6 : N36_2Fin.Steps) (S : N49_2Fin.Steps) (hK : narrow K) {z : ℂ} (hz : z ∈ H) (h : Gd K z) : Gd K (cis z.arg) := by
  have h0 : z ≠ 0 := fun e => by rw [e] at hz; exact lt_irrefl (0:ℝ) hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  have e : (‖z‖ : ℂ) * cis z.arg = z := Complex.norm_mul_exp_arg_mul_I z
  refine gd_scale S6 S hK hn ?_ (by rw [e]; exact h)
  have h1 : (‖z‖ * (cis z.arg).im) = z.im := by
    have := congrArg Complex.im e; simpa using this
  have h2 : 0 < z.im := hz
  exact pos_of_mul_pos_right (h1 ▸ h2) hn.le

/-- **Good centres for small cuts.** -/
theorem exists_levels (S6 : N36_2Fin.Steps) (S : N49_2Fin.Steps) (hK : narrow K) (s : Side) :
    ∃ ε : ℕ → ℝ, (∀ n, ε n ∈ Ioo 0 fullTurn) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ n, Gd K (N49_2Fin.cen s (ε n)) := by
  obtain ⟨y, hy, h⟩ := exists_line S hK
  have hH : ∀ x : ℝ, (x : ℂ) + y * Complex.I ∈ H := fun x => by show 0 < Complex.im _; simpa using hy
  have ha : ∀ x : ℝ, ((x : ℂ) + y * Complex.I).arg ∈ Ioo 0 π := fun x => by
    have h1 := hH x
    have h2 : 0 < ((x : ℂ) + y * Complex.I).im := h1
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h2.le) fun e => ?_, lt_of_le_of_ne (Complex.arg_le_pi _) fun e => ?_⟩
    · exact h2.ne' (Complex.arg_eq_zero_iff.1 e.symm).2.symm.symm
    · exact h2.ne' (Complex.arg_eq_pi_iff.1 e).2
  have hf : fullTurn = 2 * π := rfl
  cases s with
  | left =>
    choose x hx hx' using fun n : ℕ => pick h n
    have hl : Tendsto x atTop atTop := tendsto_atTop_mono (fun n => (hx n).1.le) tendsto_natCast_atTop_atTop
    refine ⟨fun n => 2 * ((x n : ℂ) + y * Complex.I).arg, fun n => ⟨by linarith [(ha (x n)).1], by rw [hf]; linarith [(ha (x n)).2]⟩, ?_, fun n => ?_⟩
    · simpa using (arg_lim (y := y) hl).const_mul 2
    · have e : N49_2Fin.cen .left (2 * ((x n : ℂ) + y * Complex.I).arg) = cis ((x n : ℂ) + y * Complex.I).arg := by
        unfold N49_2Fin.cen; congr 1; show (fullTurn - (fullTurn - _)) / 2 = _; ring
      rw [e]; exact gd_dir S6 S hK (hH _) (hx' n)
  | right =>
    choose x hx hx' using fun n : ℕ => pick h (-(n : ℝ) - 1)
    have hl : Tendsto (fun n => -x n) atTop atTop := tendsto_atTop_mono (fun n => by linarith [(hx n).2]) tendsto_natCast_atTop_atTop
    refine ⟨fun n => fullTurn - 2 * ((x n : ℂ) + y * Complex.I).arg, fun n => ⟨by rw [hf]; linarith [(ha (x n)).2], by linarith [(ha (x n)).1]⟩, ?_, fun n => ?_⟩
    · have h1 := (arg_lim (y := -y) hl).const_mul (-2)
      rw [mul_zero] at h1
      refine h1.congr fun n => ?_
      have h2 : 0 < ((x n : ℂ) + y * Complex.I).im := hH _
      have e : ((-x n : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I = -((x n : ℂ) + y * Complex.I) := by push_cast; ring
      rw [e, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h2, hf]; ring
    · have e : N49_2Fin.cen .right (fullTurn - 2 * ((x n : ℂ) + y * Complex.I).arg) = cis ((x n : ℂ) + y * Complex.I).arg := by
        unfold N49_2Fin.cen; congr 1; show (fullTurn - (fullTurn - _)) / 2 = _; ring
      rw [e]; exact gd_dir S6 S hK (hH _) (hx' n)

end IGBlueprint.Lib.N48_5Fin.Cen
