import IGBlueprint.Lib.ExtYuFlowTail
import IGBlueprint.Lib.ExtZhanLaw

/-! # Events on which the plain flow from `0⁺` is uniformly controlled -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (drive)
open QuantumZipper.RS (CPath canonBM measurable_canonBM)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYuFlow

open IGBlueprint.Lib.ExtYuOne
open IGBlueprint.Lib.ExtZhan

variable {κ s ε : ℝ} {μ : Measure CPath} {β Z : ℝ → ℝ}

theorem tk_of_limP {U W : ℝ → ℝ} (h : LimP (2 + κ * 0) β U W) : Tk β 0 U :=
  ⟨h.contU, h.U0, h.pos, h.int, fun t ht => by have := h.eqU t ht; simp only [mul_zero, add_zero] at this; linarith⟩

theorem pint (hZ : Tk β 0 Z) (p : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun r => Z r ^ p) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  exact hZ.cont.continuousOn.rpow_const fun r hr => Or.inl (hZ.pos r (ha.trans_le hr.1)).ne'

theorem pint_mono (hZ : Tk β 0 Z) (p : ℝ) {a b a' b' : ℝ} (ha : 0 < a') (h1 : a' ≤ a) (h2 : a ≤ b)
    (h3 : b ≤ b') : ∫ r in a..b, Z r ^ p ≤ ∫ r in a'..b', Z r ^ p := by
  refine intervalIntegral.integral_mono_interval h1 h2 h3 ?_ (pint hZ p ha (h1.trans (h2.trans h3)))
  exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr =>
    Real.rpow_nonneg (hZ.pos r (ha.trans hr.1)).le _)

theorem meas_int {f : CPath → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ∀ c, ContinuousOn (f c) (Icc a b))
    (hm : ∀ r ∈ Icc a b, Measurable fun c => f c r) : Measurable fun c => ∫ r in a..b, f c r := by
  have h := measurable_integral_of_cont (f := fun c r => f c (a + r)) (T := b - a) (by linarith)
    (fun c => (hc c).comp (by fun_prop) fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    fun r hr => hm _ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have e : (fun c => ∫ r in a..b, f c r) = fun c => ∫ r in (0 : ℝ)..(b - a), f c (a + r) := by
    funext c
    simp
  rw [e]; exact h

theorem ev {r : CPath → CPath} (hr : LimR κ 0 μ r) {A : ℕ → Set CPath} (hA : ∀ n, MeasurableSet (A n))
    (hm : Monotone A) (hae : ∀ᵐ c ∂μ, ∃ n, c ∈ A n) (hε : 0 < ε) :
    ∃ (n : ℕ) (E : Set CPath), MeasurableSet E ∧ μ.real Eᶜ ≤ ε ∧ ∀ c ∈ E, c ∈ A n ∧ r c = c := by
  have hP := hr.bm.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hr.ae)
  let E : ℕ → Set CPath := fun n => A n \ N
  have hE : ∀ n, MeasurableSet (E n) := fun n => (hA n).diff hNm
  have h1 : Tendsto (fun n => μ (E n)ᶜ) atTop (𝓝 (μ (⋂ n, (E n)ᶜ))) := by
    refine tendsto_measure_iInter_atTop (fun n => (hE n).compl.nullMeasurableSet) ?_
      ⟨0, measure_ne_top _ _⟩
    exact fun n k hnk => compl_subset_compl.2 (sdiff_subset_sdiff_left (hm hnk))
  have h2 : μ (⋂ n, (E n)ᶜ) = 0 := by
    have h3 : ∀ᵐ c ∂μ, c ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    refine measure_mono_null ?_ (ae_iff.1 (hae.and h3))
    rintro c hc ⟨⟨n, hn⟩, hcN⟩
    exact mem_iInter.1 hc n ⟨hn, hcN⟩
  rw [h2] at h1
  obtain ⟨n, hn⟩ := (h1.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
  refine ⟨n, E n, hE n, ENNReal.toReal_le_of_le_ofReal hε.le hn.le, fun c hc => ⟨hc.1, ?_⟩⟩
  by_contra h
  exact hc.2 (hN h)

theorem lc_le (hκ : 0 < κ) (hκ4 : κ < 4) : lc κ ≤ 0 := by
  have : 1 / 2 ≤ 2 / κ := by rw [div_le_div_iff₀ two_pos hκ]; linarith
  unfold lc; linarith

theorem measurable_drive (t : ℝ) : Measurable fun c : CPath => drive κ canonBM c t :=
  (measurable_canonBM _).const_mul _

/-- The tail integral from a fixed time is bounded. -/
theorem ev_tail (hκ : 0 < κ) (hκ4 : κ < 4) (hμ : IsBrownianReal canonBM μ) (hs : 0 < s)
    (hs1 : κ * (1 + s) < 4) {t₀ : ℝ} (ht₀ : 0 < t₀) (hε : 0 < ε) :
    ∃ (E : Set CPath) (M : ℝ), MeasurableSet E ∧ μ.real Eᶜ ≤ ε ∧ 0 ≤ M ∧ ∀ c ∈ E,
      Tk (drive κ canonBM c) 0 (UP κ 0 c) ∧ ∀ t, t₀ ≤ t → ∫ r in t₀..t, UP κ 0 c r ^ (-(2 + s)) ≤ M := by
  obtain ⟨r, hr⟩ := exists_limR hκ (lc_le hκ hκ4) hμ
  have hZ : ∀ c, Tk (drive κ canonBM (r c)) 0 (UP κ 0 (r c)) := fun c => tk_of_limP (hr.good c)
  have hle : ∀ k : ℕ, t₀ ≤ t₀ + k := fun k => by linarith [k.cast_nonneg (α := ℝ)]
  obtain ⟨n, E, h1, h2, h3⟩ := ev hr
    (A := fun n => ⋂ k : ℕ, {c | ∫ q in t₀..(t₀ + k), UP κ 0 (r c) q ^ (-(2 + s)) ≤ (n : ℝ)})
    (fun n => MeasurableSet.iInter fun k => measurableSet_le (meas_int (hle k)
      (fun c => (hZ c).cont.continuousOn.rpow_const fun q hq =>
        Or.inl ((hZ c).pos q (ht₀.trans_le hq.1)).ne')
      fun q _ => ((measurable_UP hκ (lc_le hκ hκ4) q).comp hr.meas).pow_const _) measurable_const)
    (fun n m hnm c hc => mem_iInter.2 fun k => by
      have h := mem_iInter.1 hc k
      rw [mem_ofPred_eq] at h ⊢
      exact h.trans (by exact_mod_cast hnm)) (by
      filter_upwards [hr.ae, zero_tail hκ hκ4 hμ hs hs1 ht₀] with c hc h
      obtain ⟨M, hM⟩ := h _ (by have := hZ c; rwa [hc] at this)
      obtain ⟨n, hn⟩ := exists_nat_ge M
      refine ⟨n, mem_iInter.2 fun k => ?_⟩
      change ∫ q in t₀..(t₀ + k), UP κ 0 (r c) q ^ (-(2 + s)) ≤ (n : ℝ)
      rw [hc]; exact (hM _ (hle k)).trans hn) hε
  refine ⟨E, n, h1, h2, n.cast_nonneg, fun c hc => ?_⟩
  obtain ⟨h4, h5⟩ := h3 c hc
  have h6 := hZ c
  rw [h5] at h6
  refine ⟨h6, fun t ht => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (t - t₀)
  have h7 : ∫ q in t₀..(t₀ + k), UP κ 0 (r c) q ^ (-(2 + s)) ≤ (n : ℝ) := mem_iInter.1 h4 k
  rw [h5] at h7
  exact (pint_mono h6 _ ht₀ le_rfl ht (by linarith)).trans h7

/-- The tail integral from a late time is small. -/
theorem ev_small (hκ : 0 < κ) (hκ4 : κ < 4) (hμ : IsBrownianReal canonBM μ) (hs : 0 < s)
    (hs1 : κ * (1 + s) < 4) {ε' : ℝ} (hε' : 0 < ε') (hε : 0 < ε) :
    ∃ (E : Set CPath) (T : ℝ), MeasurableSet E ∧ μ.real Eᶜ ≤ ε ∧ 1 ≤ T ∧ ∀ c ∈ E,
      Tk (drive κ canonBM c) 0 (UP κ 0 c) ∧ ∀ t, T ≤ t → ∫ r in T..t, UP κ 0 c r ^ (-(2 + s)) ≤ ε' := by
  obtain ⟨r, hr⟩ := exists_limR hκ (lc_le hκ hκ4) hμ
  have hZ : ∀ c, Tk (drive κ canonBM (r c)) 0 (UP κ 0 (r c)) := fun c => tk_of_limP (hr.good c)
  have hn0 : ∀ n : ℕ, (0 : ℝ) < 1 + n := fun n => by positivity
  have hle : ∀ n k : ℕ, (1 + n : ℝ) ≤ 1 + n + k := fun n k => by linarith [k.cast_nonneg (α := ℝ)]
  obtain ⟨n, E, h1, h2, h3⟩ := ev hr
    (A := fun n => ⋂ k : ℕ, {c | ∫ q in (1 + n : ℝ)..(1 + n + k), UP κ 0 (r c) q ^ (-(2 + s)) ≤ ε'})
    (fun n => MeasurableSet.iInter fun k => measurableSet_le (meas_int (hle n k)
      (fun c => (hZ c).cont.continuousOn.rpow_const fun q hq =>
        Or.inl ((hZ c).pos q ((hn0 n).trans_le hq.1)).ne')
      fun q _ => ((measurable_UP hκ (lc_le hκ hκ4) q).comp hr.meas).pow_const _) measurable_const)
    (fun n m hnm c hc => mem_iInter.2 fun k => by
      have h := mem_iInter.1 hc (m + k)
      rw [mem_ofPred_eq] at h ⊢
      refine le_trans ?_ h
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      have := n.cast_nonneg (α := ℝ)
      exact pint_mono (hZ c) _ (hn0 n) (by linarith) (hle m k) (by push_cast; linarith)) (by
      filter_upwards [hr.ae, zero_tail hκ hκ4 hμ hs hs1 one_pos] with c hc h
      have h6 := hZ c
      rw [hc] at h6
      obtain ⟨M, hM⟩ := h _ h6
      let I : ℕ → ℝ := fun n => ∫ q in (1 : ℝ)..(1 + n), UP κ 0 c q ^ (-(2 + s))
      have hbdd : BddAbove (range I) := ⟨M, by
        rintro _ ⟨n, rfl⟩; exact hM _ (by linarith [n.cast_nonneg (α := ℝ)])⟩
      obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup (show (⨆ n, I n) - ε' < ⨆ n, I n by linarith)
      refine ⟨n, mem_iInter.2 fun k => ?_⟩
      change ∫ q in (1 + n : ℝ)..(1 + n + k), UP κ 0 (r c) q ^ (-(2 + s)) ≤ ε'
      rw [hc]
      have h7 := le_ciSup hbdd (n + k)
      have h8 : I n + ∫ q in (1 + n : ℝ)..(1 + n + k), UP κ 0 c q ^ (-(2 + s)) = I (n + k) := by
        have := intervalIntegral.integral_add_adjacent_intervals
          (pint h6 (-(2 + s)) one_pos (show (1 : ℝ) ≤ 1 + n by linarith [n.cast_nonneg (α := ℝ)]))
          (pint h6 (-(2 + s)) (hn0 n) (hle n k))
        simp only [I, Nat.cast_add, ← add_assoc]; exact this
      linarith) hε
  refine ⟨E, 1 + n, h1, h2, by linarith [n.cast_nonneg (α := ℝ)], fun c hc => ?_⟩
  obtain ⟨h4, h5⟩ := h3 c hc
  have h6 := hZ c
  rw [h5] at h6
  refine ⟨h6, fun t ht => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (t - (1 + n))
  have h7 : ∫ q in (1 + n : ℝ)..(1 + n + k), UP κ 0 (r c) q ^ (-(2 + s)) ≤ ε' := mem_iInter.1 h4 k
  rw [h5] at h7
  exact (pint_mono h6 _ (hn0 n) le_rfl ht (by linarith)).trans h7

/-- Uniform bounds on a compact time interval. -/
theorem ev_box (hκ : 0 < κ) (hκ4 : κ < 4) (hμ : IsBrownianReal canonBM μ) {T a : ℝ} (hT : 0 ≤ T)
    (ha : 0 < a) (hε : 0 < ε) :
    ∃ (E : Set CPath) (S : ℝ), MeasurableSet E ∧ μ.real Eᶜ ≤ ε ∧ 0 ≤ S ∧ ∀ c ∈ E,
      Tk (drive κ canonBM c) 0 (UP κ 0 c) ∧
      (∀ t ∈ Icc 0 T, 1 / max (UP κ 0 c t) (a - drive κ canonBM c t) ≤ S) ∧
      ∫ r in (0 : ℝ)..T, 1 / UP κ 0 c r ≤ S := by
  obtain ⟨r, hr⟩ := exists_limR hκ (lc_le hκ hκ4) hμ
  have hP := hμ.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hZ : ∀ c, Tk (drive κ canonBM (r c)) 0 (UP κ 0 (r c)) := fun c => tk_of_limP (hr.good c)
  have hUm : ∀ t, Measurable fun c => UP κ 0 (r c) t := fun t =>
    (measurable_UP hκ (lc_le hκ hκ4) t).comp hr.meas
  have hdm : ∀ t, Measurable fun c => drive κ canonBM (r c) t := fun t =>
    (measurable_drive t).comp hr.meas
  have hdc : ∀ c : CPath, Continuous (drive κ canonBM c) := fun c => drive_cont c.2
  obtain ⟨S1, hS1, E1, m1, p1, b1⟩ := box (μ := μ)
    (Y := fun t c => 1 / max (UP κ 0 (r c) t) (a - drive κ canonBM (r c) t)) hT
    (fun t _ => ((hUm t).max ((hdm t).const_sub a)).const_div 1) (fun c => continuousOn_const.div
      ((hZ c).cont.max (continuous_const.sub (hdc _))).continuousOn fun t ht =>
        (low_pos (hZ c) ha ht.1).ne') (half_pos (half_pos hε))
  obtain ⟨S2, hS2, E2, m2, p2, b2⟩ := box (μ := μ)
    (Y := fun t c => (UP κ 0 (r c) t + drive κ canonBM (r c) t) / 2) hT
    (fun t _ => ((hUm t).add (hdm t)).div_const 2) (fun c =>
      (((hZ c).cont.add (hdc _)).div_const 2).continuousOn) (half_pos (half_pos hε))
  obtain ⟨n, E3, m3, p3, b3⟩ := ev hr (A := fun _ => univ) (fun _ => MeasurableSet.univ)
    monotone_const (ae_of_all _ fun _ => ⟨0, mem_univ _⟩) (half_pos hε)
  refine ⟨E1 ∩ E2 ∩ E3, max S1 S2, (m1.inter m2).inter m3, ?_, le_max_of_le_left hS1, ?_⟩
  · rw [compl_inter, compl_inter]
    have h1 := measureReal_union_le (μ := μ) (E1ᶜ ∪ E2ᶜ) E3ᶜ
    have h2 := measureReal_union_le (μ := μ) E1ᶜ E2ᶜ
    linarith
  · rintro c ⟨⟨h1, h2⟩, h3⟩
    have hc := (b3 c h3).2
    have h6 := hZ c
    have h7 := b1 c h1
    have h8 := b2 c h2 T ⟨hT, le_rfl⟩
    simp only [hc] at h6 h7 h8
    refine ⟨h6, fun t ht => (h7 t ht).trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
    have := h6.eq T hT
    linarith

/-- Everything is small at small times. -/
theorem ev_early (hκ : 0 < κ) (hκ4 : κ < 4) (hμ : IsBrownianReal canonBM μ) {a : ℝ} (ha : 0 < a)
    (hε : 0 < ε) : ∃ (E : Set CPath) (t : ℝ), MeasurableSet E ∧ μ.real Eᶜ ≤ ε ∧ 0 < t ∧ ∀ c ∈ E,
      Tk (drive κ canonBM c) 0 (UP κ 0 c) ∧
      ∀ s ∈ Icc 0 t, |drive κ canonBM c s| ≤ a ∧ ∫ r in (0 : ℝ)..s, 1 / UP κ 0 c r ≤ a := by
  obtain ⟨r, hr⟩ := exists_limR hκ (lc_le hκ hκ4) hμ
  have hZ : ∀ c, Tk (drive κ canonBM (r c)) 0 (UP κ 0 (r c)) := fun c => tk_of_limP (hr.good c)
  have hUm : ∀ t, Measurable fun c => UP κ 0 (r c) t := fun t =>
    (measurable_UP hκ (lc_le hκ hκ4) t).comp hr.meas
  have hdm : ∀ t, Measurable fun c => drive κ canonBM (r c) t := fun t =>
    (measurable_drive t).comp hr.meas
  have hdc : ∀ c : CPath, Continuous (drive κ canonBM c) := fun c => drive_cont c.2
  have hcc : ∀ c, Continuous fun t => -(|drive κ canonBM (r c) t| + UP κ 0 (r c) t) := fun c =>
    ((hdc _).abs.add (hZ c).cont).neg
  have hn0 : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  obtain ⟨n, E, h1, h2, h3⟩ := ev hr (A := fun n => {c | ∀ t ∈ Icc (0 : ℝ) (1 / ((n : ℝ) + 1)),
      -a < -(|drive κ canonBM (r c) t| + UP κ 0 (r c) t)})
    (fun n => InteractingSLE.OneForce.measurableSet_forall_Icc_lt (hn0 n).le
      (fun t _ => ((hdm t).abs.add (hUm t)).neg) (fun c => (hcc c).continuousOn) _)
    (fun n m hnm c hc t ht => hc t ⟨ht.1, ht.2.trans (by
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      gcongr)⟩) (ae_of_all _ fun c => by
      have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), -a < -(|drive κ canonBM (r c) t| + UP κ 0 (r c) t) :=
        (hcc c).continuousAt.eventually_const_lt (by
          beta_reduce; rw [(hZ c).zero, Tk.drive_zero (hZ c)]; simpa using ha)
      obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 h1
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      refine ⟨n, fun t ht => hb ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hn) hε
  refine ⟨E, _, h1, h2, hn0 n, fun c hc => ?_⟩
  obtain ⟨h4, h5⟩ := h3 c hc
  have h6 := hZ c
  have h7 : ∀ t ∈ Icc (0 : ℝ) (1 / ((n : ℝ) + 1)),
      -a < -(|drive κ canonBM (r c) t| + UP κ 0 (r c) t) := h4
  simp only [h5] at h6 h7
  refine ⟨h6, fun s hs => ?_⟩
  have h8 := h7 s hs
  have h9 := Tk.nonneg h6 le_rfl hs.1
  have h10 := h6.eq s hs.1
  have h11 := le_abs_self (drive κ canonBM c s)
  have h12 := abs_nonneg (drive κ canonBM c s)
  exact ⟨by linarith, by linarith⟩

/-- An admissible exponent. -/
theorem exists_exp (hκ : 0 < κ) (hκ4 : κ < 4) : ∃ s, 0 < s ∧ s ≤ 1 ∧ κ * (1 + s) < 4 := by
  refine ⟨min 1 ((4 - κ) / (2 * κ)), lt_min one_pos (div_pos (by linarith) (by linarith)),
    min_le_left _ _, ?_⟩
  have h1 : κ * min 1 ((4 - κ) / (2 * κ)) ≤ (4 - κ) / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hκ.le).trans (le_of_eq ?_)
    field_simp
  linarith

end IGBlueprint.Lib.ExtYuFlow
