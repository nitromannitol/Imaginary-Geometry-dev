import MoT.S03F3F
import MoT.S03F1B

/-!
# F3, part G: the lateral field as a series; existence

`Sys.exists_syn`: a measurable map which sends the modes to the field `∑ a_i(x) e_i(y)`.
`latC_exists`, `latH_exists`: the lateral fields exist.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical ContDiff Distributions

namespace MoT.S03F3
open S03F1

/-! ## Limits of distributions -/

theorem dist_of_lim {ι : Type} [Countable ι] {U : Window} {g : Finset ι → Fld U} {f : Test U → ℝ}
    (h : ∀ φ, Tendsto (fun s => g s φ) atTop (𝓝 (f φ))) : ∃ T : Fld U, ∀ φ, T φ = f φ := by
  refine ⟨TestFunction.mkCLM ℝ f (fun φ ψ => ?_) (fun c φ => ?_) (fun K hK => ?_), fun φ => rfl⟩
  · refine tendsto_nhds_unique (h (φ + ψ)) ?_
    simp only [map_add]
    exact (h φ).add (h ψ)
  · refine tendsto_nhds_unique (h (c • φ)) ?_
    simp only [map_smul]
    exact (h φ).const_smul c
  · let G : Finset ι → (ContDiffMapSupportedIn ℂ ℝ ⊤ K →L[ℝ] ℝ) := fun s =>
      ContinuousLinearMap.comp (g s) (TestFunction.ofSupportedInCLM ℝ hK)
    have hG : Tendsto (fun s x => G s x) atTop (𝓝 (f ∘ TestFunction.ofSupportedIn hK)) :=
      tendsto_pi_nhds.2 fun x => h (TestFunction.ofSupportedIn hK x)
    exact (continuousLinearMapOfTendsto G hG).continuous

theorem fld_sum {ι : Type} {U : Window} (s : Finset ι) (g : ι → Fld U) (φ : Test U) :
    (∑ i ∈ s, g i) φ = ∑ i ∈ s, g i φ := by
  let ev : Fld U →+ ℝ := { toFun := fun h => h φ, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact map_sum ev g s

theorem test_bdf {U : Window} (φ : Test U) : ∃ M : ℝ, ∃ R : ℕ, Bdf U M R φ := by
  obtain ⟨M, -, hM⟩ := exists_bdd φ
  obtain ⟨R, hR0, hR⟩ := exists_ball φ
  obtain ⟨N, hN⟩ := exists_nat_gt R
  exact ⟨M, N, φ.continuous.measurable, hR0.trans_lt hN, hM, fun z hz => hR z (hN.trans_le hz), fun z hz => test_off φ hz⟩

/-! ## The integrals of the modes over disks -/

theorem measurable_norm_path : Measurable fun p : C(ℝ, ℝ) × ℂ => ‖p.1 (Real.log ‖p.2‖)‖ₑ :=
  (measurable_evalP.comp (measurable_fst.prodMk (measurable_logn.comp measurable_snd))).enorm

section Series
variable {ι : Type} [Countable ι] {e : ι → ℕ × Bool} {v : ℝ} {U : Window} {K : ℂ → ℂ → ℝ}

theorem mode_disk (hv : 0 ≤ v) (n : ℕ) (R : ℝ) :
    ∫⁻ X : C(ℝ, ℝ), (∫⁻ z : ℂ in Metric.ball (0 : ℂ) R, ‖X (Real.log ‖z‖)‖ₑ) ∂modeLaw v (n + 1) ≤
      ENNReal.ofReal √v * volume (Metric.ball (0 : ℂ) R) := by
  have H := gpath_mode hv n.succ_pos
  rw [lintegral_lintegral_swap measurable_norm_path.aemeasurable]
  calc _ ≤ ∫⁻ z in Metric.ball (0 : ℂ) R, ENNReal.ofReal √v := by
        refine lintegral_mono fun z => ?_
        dsimp only
        rw [← ofReal_integral_norm_eq_lintegral_enorm ((H.memLp _).integrable one_le_two)]
        refine ENNReal.ofReal_le_ofReal ((H.abs_coord_le _).trans (Real.sqrt_le_sqrt ?_))
        unfold covO
        rw [sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
        exact div_le_self hv (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

theorem Sys.ae_fine (S : Sys e v U K) : ∀ᵐ a ∂mlaw e v, Fine (fun i => (e i).1) a := by
  refine ae_all_iff.2 fun R => ?_
  set w : ι → ℝ := fun i => 1 / (((e i).1 : ℝ) + 1) ^ 2 with hw
  have w0 : ∀ i, 0 < w i := fun i => by positivity
  set N : ι → (ι → C(ℝ, ℝ)) → ℝ≥0∞ := fun i a => ∫⁻ z in Metric.ball (0 : ℂ) R, ‖a i (Real.log ‖z‖)‖ₑ with hN
  have mN0 : Measurable fun X : C(ℝ, ℝ) => ∫⁻ z in Metric.ball (0 : ℂ) R, ‖X (Real.log ‖z‖)‖ₑ :=
    measurable_norm_path.lintegral_prod_right'
  have mN : ∀ i, Measurable (N i) := fun i => mN0.comp (measurable_pi_apply i)
  have hfin : ∫⁻ a, ∑' i, ENNReal.ofReal (w i) * N i a ∂mlaw e v ≠ ⊤ := by
    rw [lintegral_tsum fun i => ((mN i).const_mul _).aemeasurable]
    refine ne_top_of_le_ne_top (b := ∑' i, ENNReal.ofReal (w i) * (ENNReal.ofReal √v * volume (Metric.ball (0 : ℂ) R)))
      ?_ (ENNReal.tsum_le_tsum fun i => ?_)
    · rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_ne_top S.sum_fr.tsum_ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
    · rw [lintegral_const_mul _ (mN i)]
      refine mul_le_mul_right (le_trans (le_of_eq ?_) (mode_disk S.pos.le (e i).1 R)) _
      rw [← (fam_eval (v := v) (fr := fun i => (e i).1) i).map_eq, lintegral_map mN0 (measurable_pi_apply i)]
  filter_upwards [ae_lt_top (Measurable.tsum fun i => (mN i).const_mul _) hfin] with a ha
  have hi : ∀ i, N i a ≠ ⊤ := fun i h => by
    have h1 : ENNReal.ofReal (w i) * N i a ≠ ⊤ := ((ENNReal.le_tsum i).trans_lt ha).ne
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (w0 i)).ne'] at h1
    exact h1 rfl
  have hint : ∀ i, IntegrableOn (fun z : ℂ => a i (Real.log ‖z‖)) (Metric.ball 0 R) := fun i =>
    ⟨(measurable_path (a i)).aestronglyMeasurable, lt_top_iff_ne_top.2 (hi i)⟩
  refine ⟨hint, (ENNReal.summable_toReal ha.ne).congr fun i => ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (w0 i).le, hN]
  dsimp only
  rw [← ofReal_integral_norm_eq_lintegral_enorm (hint i),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _), hw]
  dsimp only
  rw [one_div, ← div_eq_inv_mul]
  rfl

omit [Countable ι] in
theorem cf_summable {a : ι → C(ℝ, ℝ)} (ha : Fine (fun i => (e i).1) a) (φ : Test U) :
    Summable fun i => cf e φ i (a i) := by
  obtain ⟨M, R, hR⟩ := test_bdf φ
  obtain ⟨C, hC0, hC⟩ := coef_le (φ.contDiff.of_le (by norm_num)) hR.off
  refine Summable.of_norm_bounded (((ha R).2).mul_left C) fun i => ?_
  have h := hC (e i) (a i) ((ha R).1 i)
  simp only [mul_assoc] at h
  exact h.trans (le_of_eq (by ring))

omit [Countable ι] in
theorem loc_mode {a : ι → C(ℝ, ℝ)} (ha : Fine (fun i => (e i).1) a) (i : ι) :
    LocallyIntegrable fun z : ℂ => a i (Real.log ‖z‖) * ang (e i) z.arg := by
  have hb : ∀ R : ℕ, IntegrableOn (fun z : ℂ => a i (Real.log ‖z‖) * ang (e i) z.arg) (Metric.ball 0 R) := fun R =>
    ((ha R).1 i).mul_bdd (c := 1) ((measurable_ang _).comp Complex.measurable_arg).aestronglyMeasurable
      (Eventually.of_forall fun z => abs_ang_le _ _)
  intro z
  obtain ⟨R, hR⟩ := exists_nat_gt ‖z‖
  exact ⟨_, Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hR), hb R⟩

theorem Sys.exists_syn (S : Sys e v U K) : ∃ T : (ι → C(ℝ, ℝ)) → Fld U, Measurable T ∧
    ∀ᵐ a ∂mlaw e v, Fine (fun i => (e i).1) a ∧ Tame (fun i => (e i).1) a ∧
      ∀ φ : Test U, HasSum (fun i => cf e φ i (a i)) (T a φ) := by
  obtain ⟨G, hG, mG, hGF⟩ := S.ae_fine.exists_measurable_mem
  have hex : ∀ a ∈ G, ∃ T : Fld U, ∀ φ : Test U, T φ = ∑' i, cf e φ i (a i) := by
    intro a ha
    refine dist_of_lim (g := fun s => ∑ i ∈ s, regular U fun z => a i (Real.log ‖z‖) * ang (e i) z.arg) fun φ => ?_
    refine (cf_summable (hGF a ha) φ).hasSum.congr fun s => ?_
    rw [fld_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Lib.N25_2.regular_apply ((loc_mode (hGF a ha) i).locallyIntegrableOn _)]
    simp only [cf, mul_assoc]
  choose! T hT using hex
  refine ⟨G.indicator T, Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_, ?_⟩
  · obtain ⟨M, R, hR⟩ := test_bdf φ
    refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset ι))
      (f := fun s a => G.indicator (fun a => ∑ i ∈ s, cf e φ i (a i)) a) (fun s => ?_) ?_
    · exact (Finset.measurable_sum s fun i _ => (measurable_cf hR i).comp (measurable_pi_apply i)).indicator mG
    · refine tendsto_pi_nhds.2 fun a => ?_
      by_cases ha : a ∈ G
      · simp only [indicator_of_mem ha, hT a ha]
        exact (cf_summable (hGF a ha) φ).hasSum
      · simp only [indicator_of_notMem ha]; exact tendsto_const_nhds
  · filter_upwards [hG, ae_tame S.pos.le S.sum_fr] with a ha ht
    refine ⟨hGF a ha, ht, fun φ => ?_⟩
    rw [indicator_of_mem ha, hT a ha]
    exact (cf_summable (hGF a ha) φ).hasSum

theorem Sys.gauss_syn (S : Sys e v U K) {T : (ι → C(ℝ, ℝ)) → Fld U} (mT : Measurable T)
    (hT : ∀ᵐ a ∂mlaw e v, ∀ φ : Test U, HasSum (fun i => cf e φ i (a i)) (T a φ)) :
    IsGauss U K (mlaw e v) T := by
  refine ⟨inferInstance, mT.aemeasurable, fun φ => ?_⟩
  obtain ⟨M, R, hR⟩ := test_bdf φ
  exact S.char_series hR (hT.mono fun a ha => ha φ)

end Series

theorem latC_exists : ∃ P, IsGaussField ⊤ latC P := by
  obtain ⟨T, mT, hT⟩ := sys_plane.exists_syn
  exact ⟨_, isGaussField_of_exists (sys_plane.gauss_syn mT (hT.mono fun a h => h.2.2))⟩

theorem latH_exists : ∃ P, IsGaussField hWin latH P := by
  obtain ⟨T, mT, hT⟩ := sys_half.exists_syn
  exact ⟨_, isGaussField_of_exists (sys_half.gauss_syn mT (hT.mono fun a h => h.2.2))⟩

end MoT.S03F3
