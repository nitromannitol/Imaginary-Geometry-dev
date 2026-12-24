import IGBlueprint.Lib.N72_7FinKgrMrk

/-!
# Node 72.7, `GridP`: the mean over a shift of the grid

`past_cT`: the gap at time `b` depends on the path up to any `a ≥ b`. `mean_inv`: `E ∫ 1/T` is finite. `exists_shift`: some
shift of a grid is at most as large as the mean. `grid`: for each mesh there is a shift such that the probabilities of
`T ≤ M` at the points of the grid add up to at most `M I / δ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE
open InteractingSLE.Sec2.Assembly2 (pastC futC measurable_pastC measurable_futC)
open QuantumZipper.RS (CPath canonBM measurable_canonBM continuous_canonBM)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Ksi.Kgr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_7Fin.Ksi
open IGBlueprint.Lib.ExtMillerWu (cT cD BesG ae_BesG)

variable {K ρ : ℝ}

theorem meas_cT (hK : 0 < K) (hρ : -2 < ρ) (b : ℝ≥0) : Measurable[Bessel.natFilt measurable_canonBM b] fun f => cT K ρ f b :=
  (Bessel.besselProc_measurable (Bessel.natFilt measurable_canonBM) (fun t => (Bessel.natFilt_adapted measurable_canonBM t).neg)
    (fun f => (continuous_canonBM f).neg) (div_pos (by linarith) hK) b).const_mul _

theorem meas_cT' (hK : 0 < K) (hρ : -2 < ρ) (b : ℝ≥0) : Measurable fun f => cT K ρ f b :=
  (meas_cT hK hρ b).mono ((Bessel.natFilt measurable_canonBM).le b) le_rfl

/-- The gap depends on the past only. -/
theorem past_cT (hK : 0 < K) (hρ : -2 < ρ) {a b : ℝ≥0} (hb : b ≤ a) (f : CPath) : cT K ρ (pastC a f) b = cT K ρ f b := by
  have h1 : (Bessel.natFilt measurable_canonBM b : MeasurableSpace CPath) ≤ MeasurableSpace.comap (pastC a) inferInstance := by
    refine iSup₂_le fun r hr => ?_
    rintro _ ⟨S, hS, rfl⟩
    refine ⟨canonBM r ⁻¹' S, measurable_canonBM r hS, ?_⟩
    ext g
    show g.1 (min r a) ∈ S ↔ g.1 r ∈ S
    rw [min_eq_left (hr.trans hb)]
  have h2 := ((meas_cT hK hρ b).mono h1 le_rfl).factorsThrough
  refine h2 (Subtype.ext (funext fun r => ?_))
  show f.1 (min (min r a) a) = f.1 (min r a)
  rw [min_eq_left (min_le_right _ _)]

/-- The gap is measurable in the path and the time. -/
theorem meas_joint (hK : 0 < K) (hρ : -2 < ρ) : Measurable fun p : CPath × ℝ => cT K ρ p.1 p.2.toNNReal := by
  have hc : 0 < (ρ + 2) / K := div_pos (by linarith) hK
  have h : ∀ n, Measurable (Function.uncurry fun (s : ℝ≥0) (f : CPath) =>
      Bessel.regProc ((ρ + 2) / K) (Bessel.besselEps ((ρ + 2) / K) n) 0 (fun t f => -canonBM t f) s f) := fun n =>
    measurable_uncurry_of_continuous_of_measurable
      (fun f => Bessel.continuous_regProc (fun f => (continuous_canonBM f).neg) hc.le (Bessel.besselEps_pos _ n) f)
      (fun t => Bessel.regProc_measurable' (fun r => (measurable_canonBM r).neg) (fun f => (continuous_canonBM f).neg) hc.le (Bessel.besselEps_pos _ n) t)
  have h2 : Measurable fun p : CPath × ℝ => (p.2.toNNReal, p.1) := (measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst
  exact (Measurable.iSup fun n => (h n).comp h2).const_mul _

/-- The mean of the gap is finite. -/
theorem mean_gap (hK : 0 < K) (hρ : -2 < ρ) {ν : Measure CPath} (hν : IsBrownianReal canonBM ν) (N : ℝ≥0) :
    ∫⁻ f, ENNReal.ofReal (cT K ρ f N) ∂ν < ∞ := by
  have := ExtYuOne.bm_prob hν
  set c := (ρ + 2) / K
  have hc : 0 < c := div_pos (by linarith) hK
  set B : ℝ≥0 → CPath → ℝ := fun t f => -canonBM t f
  have hB : IsPreBrownianReal B ν := hν.toIsPreBrownianReal.neg
  have hBc : ∀ f, Continuous (B · f) := fun f => (continuous_canonBM f).neg
  have hBm : ∀ r, Measurable (B r) := fun r => (measurable_canonBM r).neg
  have hw := Bessel.continuous_realPath hBc
  set A : ℕ → CPath → ℝ := fun n f => Bessel.regA c (Bessel.besselEps c n) 0 B N f
  have hAm : ∀ n, Measurable (A n) := fun n => Bessel.regA_measurable hBm hBc hc.le (Bessel.besselEps_pos c n) N
  set R := 1 + ∫ f, |0 + B N f| ∂ν + 2 * (c / Bessel.besselLevel c * N)
  have h1 : ∫⁻ f, ⨆ n, ENNReal.ofReal (A n f) ∂ν ≤ ENNReal.ofReal R := by
    rw [lintegral_iSup (fun n => (hAm n).ennreal_ofReal) (fun n m hnm f => ENNReal.ofReal_le_ofReal
      (Bessel.seqA_mono (hw f) hc.le (Bessel.besselEps_pos c) (Bessel.besselEps_anti c) N hnm))]
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (Bessel.integrable_regA hBm hBc hc.le (Bessel.besselEps_pos c n) N)
      (ae_of_all _ fun f => Bessel.regA_nonneg hc.le (Bessel.besselEps_pos c n) N f)]
    exact ENNReal.ofReal_le_ofReal (Bessel.integral_regA_le hB hBc hBm hc le_rfl (Bessel.besselEps_pos c n) (Bessel.besselEps_le c n) N)
  have h2 : ∫⁻ f, ENNReal.ofReal |0 + B N f| ∂ν < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (Bessel.integrable_abs_add_eval hB 0 N) (ae_of_all _ fun f => abs_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have h3 : ∀ f, ENNReal.ofReal (cT K ρ f N) ≤ ENNReal.ofReal √K * (ENNReal.ofReal |0 + B N f| + ⨆ n, ENNReal.ofReal (A n f)) := by
    intro f
    show ENNReal.ofReal (√K * ⨆ n, Bessel.seqSol c 0 (Bessel.besselEps c) (Bessel.realPath B f) n N) ≤ _
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    gcongr
    rcases eq_or_ne (⨆ n, ENNReal.ofReal (A n f)) ∞ with h | h
    · rw [h, add_top]; exact le_top
    rw [← ENNReal.ofReal_toReal h, ← ENNReal.ofReal_add (abs_nonneg _) ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal (ciSup_le fun n => ?_)
    rw [Bessel.seqSol_eq (hw f) hc.le (Bessel.besselEps_pos c) n N]
    have h4 : A n f ≤ (⨆ n, ENNReal.ofReal (A n f)).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal h).1 (le_iSup (fun n => ENNReal.ofReal (A n f)) n)
    have h5 : Bessel.seqA c 0 (Bessel.besselEps c) (Bessel.realPath B f) n N = A n f := rfl
    have h6 : 0 + Bessel.realPath B f N = 0 + B N f := by simp [Bessel.realPath]
    rw [h5, h6]
    exact add_le_add (le_abs_self _) h4
  refine (lintegral_mono h3).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨h2, h1.trans_lt ENNReal.ofReal_lt_top⟩)

/-- **The mean of `∫ 1/T` is finite.** -/
theorem mean_inv (hK : 0 < K) (hρ : -2 < ρ) {ν : Measure CPath} (hν : IsBrownianReal canonBM ν) {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ r in Ioc 0 q, ∫⁻ f, (ENNReal.ofReal (cT K ρ f r.toNNReal))⁻¹ ∂ν < ∞ := by
  have := ExtYuOne.bm_prob hν
  have h2 : (0 : ℝ) < ρ + 2 := by linarith
  rw [lintegral_lintegral_swap (((meas_joint hK hρ).comp measurable_swap).ennreal_ofReal.inv.aemeasurable)]
  have key : ∀ᵐ f ∂ν, ∫⁻ r in Ioc 0 q, (ENNReal.ofReal (cT K ρ f r.toNNReal))⁻¹ ≤
      ENNReal.ofReal (ρ + 2)⁻¹ * (ENNReal.ofReal (cT K ρ f q.toNNReal) + ENNReal.ofReal √K * ENNReal.ofReal |canonBM q.toNNReal f|) := by
    filter_upwards [ae_BesG hK hρ hν] with f hf
    have hf' : Bessel.IsBesselPath (ρ + 2) 0 (fun t => -(√K * canonBM t f)) (cT K ρ f) := hf
    have h3 := hf'.2.2.2.1 q.toNNReal
    have h4 := hf'.2.2.2.2 q.toNNReal
    rw [Real.coe_toNNReal _ hq] at h3 h4
    have e1 : ∫⁻ r in Ioc 0 q, (ENNReal.ofReal (cT K ρ f r.toNNReal))⁻¹ = ENNReal.ofReal (∫ r in (0 : ℝ)..q, (cT K ρ f r.toNNReal)⁻¹) := by
      rw [intervalIntegral.integral_of_le hq, ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hq).1 h3)
        (ae_of_all _ fun r => inv_nonneg.2 (hf'.2.1 _))]
      refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).2 ?_)
      filter_upwards [hf'.ae_pos] with r hr hr'
      rw [ENNReal.ofReal_inv_of_pos (hr hr'.1.le)]
    have e2 : ∫ r in (0 : ℝ)..q, (cT K ρ f r.toNNReal)⁻¹ = (ρ + 2)⁻¹ * (cT K ρ f q.toNNReal + √K * canonBM q.toNNReal f) := by
      simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul] at h4
      rw [eq_inv_mul_iff_mul_eq₀ h2.ne']
      linarith
    rw [e1, e2, ENNReal.ofReal_mul (inv_nonneg.2 h2.le), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_add (hf'.2.1 _) (by positivity)]
    gcongr
    exact le_abs_self _
  refine (lintegral_mono_ae key).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left ((meas_cT' hK hρ _).ennreal_ofReal), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h5 : ∫⁻ f, ENNReal.ofReal |canonBM q.toNNReal f| ∂ν < ∞ := by
    have := (hν.toIsPreBrownianReal.integrable_eval q.toNNReal).abs
    rw [← ofReal_integral_eq_lintegral_ofReal this (ae_of_all _ fun f => abs_nonneg _)]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨mean_gap hK hρ hν _, ENNReal.mul_lt_top ENNReal.ofReal_lt_top h5⟩)

/-- The cells of a grid fill the interval. -/
theorem sum_cells {g : ℝ → ℝ≥0∞} {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∫⁻ θ in Ioc 0 δ, g (θ + j * δ) = ∫⁻ r in Ioc 0 (n * δ), g r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : (0 : ℝ) ≤ n * δ := by positivity
    have h1 : (n : ℝ) * δ ≤ ((n + 1 : ℕ) : ℝ) * δ := by push_cast; nlinarith
    rw [Finset.sum_range_succ, ih, ← Ioc_union_Ioc_eq_Ioc h0 h1, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
    congr 1
    have h2 := (measurePreserving_add_right (volume : Measure ℝ) (n * δ)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight (n * δ)) g (Ioc (n * δ) (((n + 1 : ℕ) : ℝ) * δ))
    rw [← h2]
    congr 2
    ext x
    simp only [mem_Ioc, mem_preimage]
    push_cast
    constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith

/-- **A shift of the grid which is at most the mean.** -/
theorem exists_shift {g : ℝ → ℝ≥0∞} (hg : Measurable g) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ θ ∈ Ioc 0 δ, ∑ j ∈ Finset.range n, g (θ + j * δ) ≤ (∫⁻ r in Ioc 0 (n * δ), g r) / ENNReal.ofReal δ := by
  have e : ∫⁻ θ in Ioc 0 δ, ∑ j ∈ Finset.range n, g (θ + j * δ) = ∫⁻ r in Ioc 0 (n * δ), g r := by
    rw [lintegral_finsetSum (f := fun (j : ℕ) θ => g (θ + j * δ)) _ fun j _ => hg.comp (measurable_id.add_const _)]
    exact sum_cells hδ.le n
  have hv : volume (Ioc 0 δ) = ENNReal.ofReal δ := by rw [Real.volume_Ioc, sub_zero]
  obtain ⟨θ, h1, h2⟩ := exists_le_setLAverage (μ := volume) (s := Ioc 0 δ) (f := fun θ => ∑ j ∈ Finset.range n, g (θ + j * δ))
    (by rw [hv]; exact (ENNReal.ofReal_pos.2 hδ).ne') (by rw [hv]; exact ENNReal.ofReal_ne_top)
    ((Finset.measurable_sum _ fun j _ => hg.comp (measurable_id.add_const _)).aemeasurable)
  rw [setLAverage_eq, e, hv] at h2
  exact ⟨θ, h1, h2⟩

/-- **The grid.** -/
theorem grid (hK : 0 < K) (hρ : -2 < ρ) {ν : Measure CPath} (hν : IsBrownianReal canonBM ν) {q : ℝ} (hq : 0 < q) :
    ∃ I : ℝ≥0∞, I ≠ ∞ ∧ ∀ n : ℕ, 0 < n → ∃ θ ∈ Ioc 0 (q / n), ∀ M : ℝ, 0 < M →
      ∑ j ∈ Finset.range n, ν {f | cT K ρ f (θ + j * (q / n)).toNNReal ≤ M} ≤ ENNReal.ofReal M * (I / ENNReal.ofReal (q / n)) := by
  have := ExtYuOne.bm_prob hν
  set g : ℝ → ℝ≥0∞ := fun r => ∫⁻ f, (ENNReal.ofReal (cT K ρ f r.toNNReal))⁻¹ ∂ν
  have hg : Measurable g := Measurable.lintegral_prod_right' (f := fun p : ℝ × CPath => (ENNReal.ofReal (cT K ρ p.2 p.1.toNNReal))⁻¹)
    (((meas_joint hK hρ).comp measurable_swap).ennreal_ofReal.inv)
  refine ⟨∫⁻ r in Ioc 0 q, g r, (mean_inv hK hρ hν hq.le).ne, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (n : ℝ) * (q / n) = q := by field_simp
  obtain ⟨θ, h1, h2⟩ := exists_shift hg (div_pos hq hn') n
  rw [e] at h2
  refine ⟨θ, h1, fun M hM => ?_⟩
  refine le_trans ?_ (mul_le_mul_right h2 _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h3 := mul_meas_ge_le_lintegral (μ := ν) (f := fun f => (ENNReal.ofReal (cT K ρ f (θ + j * (q / n)).toNNReal))⁻¹)
    ((meas_cT' hK hρ _).ennreal_ofReal.inv) (ENNReal.ofReal M)⁻¹
  have h4 : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.2 hM).ne'
  refine le_trans ?_ (mul_le_mul_right h3 _)
  rw [← mul_assoc, ENNReal.mul_inv_cancel h4 ENNReal.ofReal_ne_top, one_mul]
  exact measure_mono fun f hf => ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hf)

end IGBlueprint.Lib.N72_7Fin.Ksi.Kgr
