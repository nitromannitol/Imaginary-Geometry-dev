import IGBlueprint.Lib.N29_8FinFib
import IGBlueprint.Lib.N26_1FinPlate

/-!
# Node 29.8: conditional means and covariances at clock times

`Fib.meanProc`, `Fib.extCov`: at fixed clock times the force mean is the conditional mean of the field and the
exterior covariance is its conditional covariance, given the clock information.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {J : ℚ → MeasurableSpace Ω}
  {I : Ω → Set ℝ} {Z : Ω → ℝ → ℂ} {f : Ω → HField} {q b : ℝ} {w : Word} {W : Ω → ℝ≥0 → ℝ} {M : ℚ → Ω → HField}

/-- The tested force means along the path. -/
def Mm (I : Ω → Set ℝ) (Z : Ω → ℝ → ℂ) (q : ℝ) (w : Word) (b : ℝ) (W : Ω → ℝ≥0 → ℝ) : ChordMeans Ω :=
  fun ω t φ => ∫ z, (pth I Z ω).forceMean q w b t (W ω t) 0 z * φ z

/-- The exterior energy. -/
def Vv (I : Ω → Set ℝ) (Z : Ω → ℝ → ℂ) (t : ℝ≥0) (φ : HTest) (ω : Ω) : ℝ := greenCov ((pth I Z ω).exterior t) φ φ

theorem adm : LQGMetric.ZBAdmissible hWin := LQGMetric.zbAdmissible_of_subset_H (fun _ h => h)

theorem surv_smul {a : HalfPath} {t : ℝ≥0} {φ : HTest} (hs : a.survives φ t) (l : ℝ) : a.survives (l • φ) t :=
  (tsupport_smul_subset_right (fun _ => l) (φ : ℂ → ℝ)).trans hs

theorem surv_add {a : HalfPath} {t : ℝ≥0} {φ ψ : HTest} (hs : a.survives φ t) (hs' : a.survives ψ t) :
    a.survives (φ + ψ) t := (tsupport_add (φ : ℂ → ℝ) ψ).trans (union_subset hs hs')

omit mΩ in
theorem mm_smul (ω : Ω) (t : ℝ≥0) (φ : HTest) (l : ℝ) : Mm I Z q w b W ω t (l • φ) = l * Mm I Z q w b W ω t φ := by
  unfold Mm
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show _ * (l * φ z) = _
  ring

section
variable (h : Fib P J I Z f q w b W M)
include h

/-- The mean density is locally integrable against surviving tests. -/
theorem Fib.int_mean (ω : Ω) {t : ℝ≥0} {φ : HTest} (hs : (pth I Z ω).survives φ t) :
    Integrable fun z => (pth I Z ω).forceMean q w b t (W ω t) 0 z * φ z := by
  have ha := h.val ω
  have hc := Nz_space (q := q) (w := w) (b := b) (e := 0) ha t (W ω t)
  have hO : IsOpen (QuantumZipper.H \ Kf (pth I Z ω) t) := (hull ha t).isOpen
  have hs' : tsupport φ ⊆ QuantumZipper.H \ Kf (pth I Z ω) t := by
    have : tsupport φ ⊆ (pth I Z ω).exterior t := hs
    rwa [ext_eq ha] at this
  have h1 : Continuous fun z => Nz (pth I Z ω) q w b t (W ω t) 0 z * φ z := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport φ
    · exact ((hc z (hs' hz)).continuousAt (hO.mem_nhds (hs' hz))).mul φ.contDiff.continuous.continuousAt
    · have h2 : ∀ᶠ y in 𝓝 z, Nz (pth I Z ω) q w b t (W ω t) 0 y * φ y = 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
      exact (continuousAt_const (y := (0 : ℝ))).congr (h2.mono fun y hy => hy.symm)
  have h2 : HasCompactSupport fun z => Nz (pth I Z ω) q w b t (W ω t) 0 z * φ z :=
    φ.hasCompactSupport.mul_left
  refine (h1.integrable_of_hasCompactSupport h2).congr (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ tsupport φ
  · simp only [forceMean_eq ha q w b _ 0 (hs hz)]
  · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]

theorem Fib.mm_add (ω : Ω) {t : ℝ≥0} {φ ψ : HTest} (hs : (pth I Z ω).survives φ t) (hs' : (pth I Z ω).survives ψ t) :
    Mm I Z q w b W ω t (φ + ψ) = Mm I Z q w b W ω t φ + Mm I Z q w b W ω t ψ := by
  unfold Mm
  rw [← integral_add (h.int_mean ω hs) (h.int_mean ω hs')]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show _ * (φ z + ψ z) = _
  ring

theorem Fib.vv_smul (ω : Ω) (t : ℝ≥0) (φ : HTest) (l : ℝ) : Vv I Z t (l • φ) ω = l ^ 2 * Vv I Z t φ ω := by
  have h1 : (⟨(pth I Z ω).exterior t, ext_open (h.val ω) t⟩ : Window) ≤ hWin := ext_sub_H (h.val ω) t
  have h2 := N26_1Fin.greenCov_smul_left adm h1 l φ (l • φ)
  have h3 := N26_1Fin.greenCov_smul_left adm h1 l φ φ
  rw [N26_1Fin.greenCov_comm adm h1 φ (l • φ), h3] at h2
  exact h2.trans (by ring_nf; rfl)

theorem Fib.vv_add (ω : Ω) (t : ℝ≥0) (φ ψ : HTest) : Vv I Z t (φ + ψ) ω =
    Vv I Z t φ ω + Vv I Z t ψ ω + 2 * greenCov ((pth I Z ω).exterior t) φ ψ := by
  have h1 : (⟨(pth I Z ω).exterior t, ext_open (h.val ω) t⟩ : Window) ≤ hWin := ext_sub_H (h.val ω) t
  have h2 := N26_1Fin.greenCov_quad adm h1 1 φ ψ
  rw [one_smul] at h2
  refine h2.trans ?_
  show 1 ^ 2 * Vv I Z t φ ω + 2 * 1 * greenCov ((pth I Z ω).exterior t) φ ψ + Vv I Z t ψ ω = _
  ring

theorem Fib.ch_smul (ω : Ω) (t : ℝ≥0) (φ : HTest) (l : ℝ) : Ch I Z q w b W (l • φ) ω t =
    charGaussian (l * Mm I Z q w b W ω t φ) (l ^ 2 * Vv I Z t φ ω) := by
  rw [← mm_smul, ← h.vv_smul]; rfl

theorem Fib.surv_F (u : ℝ≥0) (φ : HTest) : MeasurableSet[obsF h.obs u] {ω | (pth I Z ω).survives φ u} := by
  have key : ∀ t, MeasurableSet[J t] ({ω | (pth I Z ω).survives φ u} ∩ pastT I Z (fun _ => u) t) := fun t => by
    have e : {ω | (pth I Z ω).survives φ u} ∩ pastT I Z (fun _ => u) t = pastT I Z (fun _ => u) t ∩
        ⋃ q : {q : ℚ // q ≤ t}, pastT I Z (fun _ => u) q ∩
          {ω | ((q : ℚ) : ℝ) ∈ I ω ∧ tsupport φ ⊆ (pth I Z ω).exterior (ckt I Z q ω)} := by
      ext ω
      have hr := h.obs.run ω
      simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq]
      rw [and_comm]
      refine and_congr_right fun ht => ⟨fun hs => ?_, ?_⟩
      · obtain ⟨v, hv, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one u)).1 (surv_right (h.dr ω _) hs)
        have hv' : (0 : ℝ) < min ((v : ℝ) - u) (ck (I ω) (Z ω) t - u) :=
          lt_min (sub_pos.2 (NNReal.coe_lt_coe.2 hv)) (sub_pos.2 ht.2)
        obtain ⟨q, h1, h2, h3, -⟩ := ex_elig hr u hv'
        have h4 : ck (I ω) (Z ω) q < v := by linarith [min_le_left ((v : ℝ) - u) (ck (I ω) (Z ω) t - u)]
        have h5 : ck (I ω) (Z ω) q < ck (I ω) (Z ω) t := by
          linarith [min_le_right ((v : ℝ) - u) (ck (I ω) (Z ω) t - u)]
        have h0 : (0 : ℝ) ≤ ck (I ω) (Z ω) q := u.coe_nonneg.trans h2.le
        refine ⟨⟨q, by exact_mod_cast (((ck_mono hr).lt_iff_lt h1 ht.1).1 h5).le⟩, ⟨h1, h2⟩, h1, hsub ⟨?_, ?_⟩⟩
        · rw [← NNReal.coe_lt_coe]; unfold ckt; rw [Real.coe_toNNReal _ h0]; exact h2
        · rw [← NNReal.coe_lt_coe]; unfold ckt; rw [Real.coe_toNNReal _ h0]; exact h4
      · rintro ⟨q, h1, -, h2⟩
        refine surv_anti (h.val ω) ?_ h2
        rw [← NNReal.coe_le_coe]; unfold ckt
        rw [Real.coe_toNNReal _ (u.coe_nonneg.trans h1.2.le)]; exact h1.2.le
    rw [e]
    refine @MeasurableSet.inter _ (J t) _ _ (past_const h.obs u t) (@MeasurableSet.iUnion _ _ (J t) _ _ fun q => ?_)
    exact h.obs.mono q.2 _ (@MeasurableSet.inter _ (J q) _ _ (past_const h.obs u q)
      (surv_meas h.obs q φ.hasCompactSupport.isCompact))
  exact ⟨mem_of_past h.obs key, key⟩

/-- **The mean and the energy are known at fixed clock times.** -/
theorem Fib.mom_meas [IsProbabilityMeasure P] (hw : w.legal) (u : ℝ≥0) (φ : HTest) : ∃ m v : Ω → ℝ, Measurable[obsF h.obs u] m ∧
    Measurable[obsF h.obs u] v ∧ ∀ᵐ ω ∂P, (pth I Z ω).survives φ u →
      m ω = Mm I Z q w b W ω u φ ∧ v ω = Vv I Z u φ ω := by
  obtain ⟨G, hG, hG'⟩ := h.chr_meas hw u φ
  choose g hg hg' using fun n : ℕ => h.chr_meas hw u (((n : ℝ) + 1)⁻¹ • φ)
  have h1 : Measurable[obsF h.obs u] fun ω => limUnder atTop fun n : ℕ => ((n : ℝ) + 1) * Complex.arg (g n ω) :=
    @meas_lim Ω (obsF h.obs u) _ fun n => (Complex.measurable_arg.comp (hg n)).const_mul _
  refine ⟨_, fun ω => -2 * Real.log ‖G ω‖, h1, ?_, ?_⟩
  · exact (Real.measurable_log.comp (continuous_norm.measurable.comp hG)).const_mul _
  · filter_upwards [hG', ae_all_iff.2 hg'] with ω h2 h3 hs
    refine ⟨Tendsto.limUnder_eq ?_, ?_⟩
    · set m := Mm I Z q w b W ω u φ with hm
      obtain ⟨N, hN⟩ := exists_nat_gt (|m| / π)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [h3 n (surv_smul hs _), h.ch_smul]
      have h4 : |((n : ℝ) + 1)⁻¹ * m| < π := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hn0), inv_mul_lt_iff₀ hn0]
        rw [div_lt_iff₀ Real.pi_pos] at hN
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
      have h5 : charGaussian (((n : ℝ) + 1)⁻¹ * m) (((n : ℝ) + 1)⁻¹ ^ 2 * Vv I Z u φ ω) =
          (Real.exp (-(((n : ℝ) + 1)⁻¹ ^ 2 * Vv I Z u φ ω) / 2) : ℂ) *
            Complex.exp (((((n : ℝ) + 1)⁻¹ * m : ℝ) : ℂ) * Complex.I) := by
        unfold charGaussian
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [h5, Complex.arg_real_mul _ (Real.exp_pos _), Complex.arg_exp_mul_I,
        (toIocMod_eq_self _).2 ⟨(abs_lt.1 h4).1, by rw [two_mul]; linarith [(abs_lt.1 h4).2]⟩]
      field_simp
    · rw [h2 hs]
      show -2 * Real.log ‖charGaussian _ _‖ = _
      rw [norm_cg, Real.log_exp]
      unfold Vv; ring

end

end IGBlueprint.Lib.N29_8Fin
