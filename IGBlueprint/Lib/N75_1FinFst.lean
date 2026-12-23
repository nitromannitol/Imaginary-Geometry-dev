import IGBlueprint.Lib.N75_1FinBm
import IGBlueprint.Lib.N75_1FinRev
import IGBlueprint.Lib.N75_0FinTime

/-!
# Node 75.1: the noise at first visits

`aemeasurable_yn`: the noise between first visits is measurable up to a null set. `yn_osc`: it differs from the noise between the times `-n` and
`n` by the oscillation of the noise near these times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N75_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 IGBlueprint.Lib.N73_1Fin
open QuantumZipper (bmOsc)

variable {q ρ : ℝ}

/-- The largest modulus up to time `t`. -/
def top (t : ℝ) (e : PlaneRay) : ℝ≥0∞ := ⨆ u : {u : ℚ // u ≤ 0}, ENNReal.ofReal ‖e.η (t+(u : ℚ))‖

theorem measurable_top (t : ℝ) : Measurable (top t) := by
  refine Measurable.iSup fun u => ENNReal.measurable_ofReal.comp ?_
  exact ((measurable_pi_apply _).comp measurable_planeη).norm

theorem first_le {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) {R : ℝ} (hR : 0 < R) (t : ℝ) :
    e.firstRadius R ≤ t ↔ ENNReal.ofReal R ≤ top t e := by
  obtain ⟨-,-,h1,h2⟩ := N75_0Fin.timeStep e hg ht R hR
  have hη : Continuous fun t => ‖e.η t‖ := (N24_5.continuous_η_of_generated hg).norm
  have h0 : Tendsto (fun t => ‖e.η t‖) atBot (𝓝 0) := by simpa using (hg 0).1.norm
  constructor
  · intro h
    refine le_of_forall_lt fun c hc => ?_
    have hc' : c.toReal < R := by
      rw [← ENNReal.toReal_ofReal hR.le]
      exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hc
    have hce : c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc.ne_top).symm
    have h3 : ∀ᶠ s in 𝓝 (e.firstRadius R), c.toReal < ‖e.η s‖ := hη.continuousAt.eventually (lt_mem_nhds (hc'.trans_eq h1.symm))
    obtain ⟨δ,hδ,h4⟩ := Metric.eventually_nhds_iff.1 h3
    obtain ⟨u,hu1,hu2⟩ := exists_rat_btwn (show e.firstRadius R - t - δ < e.firstRadius R - t by linarith)
    have hu0 : u ≤ 0 := by
      have : (u : ℝ) < 0 := by linarith
      exact_mod_cast this.le
    refine lt_of_lt_of_le ?_ (le_iSup (fun u : {u : ℚ // u ≤ 0} => ENNReal.ofReal ‖e.η (t+(u : ℚ))‖) ⟨u,hu0⟩)
    have h5 := h4 (y := t+u) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [hce]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt h5)).2 h5
  · intro h
    by_contra! hn
    obtain ⟨a,ha⟩ := eventually_atBot.1 (h0.eventually (gt_mem_nhds (half_pos hR)))
    obtain ⟨m,hm,hmax⟩ := (isCompact_Icc (a := min a t) (b := t)).exists_isMaxOn ⟨t, min_le_right _ _, le_rfl⟩ hη.continuousOn
    have h3 : ‖e.η m‖ < R := h2 m (hm.2.trans_lt hn)
    have h4 : top t e ≤ ENNReal.ofReal (max (R/2) ‖e.η m‖) := by
      refine iSup_le fun u => ENNReal.ofReal_le_ofReal ?_
      have hu : ((u : ℚ) : ℝ) ≤ 0 := by exact_mod_cast u.2
      rcases le_total (t+(u : ℚ)) (min a t) with h5 | h5
      · exact (ha _ (h5.trans (min_le_left _ _))).le.trans (le_max_left _ _)
      · exact (hmax ⟨h5, by linarith⟩ : ‖e.η _‖ ≤ ‖e.η m‖).trans (le_max_right _ _)
    have h5 := (ENNReal.ofReal_le_ofReal_iff (le_max_of_le_left (half_pos hR).le)).1 (h.trans h4)
    rcases le_max_iff.1 h5 with h6 | h6 <;> linarith

theorem aem_of_Iic {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ} {g : ℝ → Ω → ℝ≥0∞} (hg : ∀ t, Measurable (g t)) (c : ℝ≥0∞)
    (h : ∀ᵐ x ∂P, ∀ t, f x ≤ t ↔ c ≤ g t x) : AEMeasurable f P := by
  have h0 (t : ℝ) : NullMeasurableSet (f ⁻¹' Iic t) P := by
    have h1 : NullMeasurableSet {x | c ≤ g t x} P := (measurableSet_le measurable_const (hg t)).nullMeasurableSet
    refine h1.congr (Filter.eventuallyEq_set.2 ?_)
    filter_upwards [h] with x hx
    exact (hx t).symm
  have h1 : @Measurable (NullMeasurableSpace Ω P) ℝ _ _ f := measurable_of_Iic h0
  exact NullMeasurable.aemeasurable h1

theorem aemeasurable_first {P : Measure PlaneRay} {b : Prop} (hP : ∀ᵐ r ∂P, Good b r) {R : ℝ} (hR : 0 < R) :
    AEMeasurable (fun e : PlaneRay => e.firstRadius R) P :=
  aem_of_Iic measurable_top (ENNReal.ofReal R) (hP.mono fun _ he t => first_le he.gen he.trans hR t)

theorem aem_at {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {u : ℝ → Ω → ℝ} (hc : ∀ x, Continuous (u · x)) (hm : ∀ t, Measurable (u t))
    {T : Ω → ℝ} (hT : AEMeasurable T P) : AEMeasurable (fun x => u (T x) x) P :=
  (measurable_uncurry_of_continuous_of_measurable hc hm).comp_aemeasurable (hT.prodMk aemeasurable_id)

/-- **The noise between first visits is measurable.** -/
theorem aemeasurable_yn {P : Measure PlaneRay} {b : Prop} (hP : ∀ᵐ r ∂P, Good b r ∧ Continuous r.X) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') :
    AEMeasurable (yn q ρ R R') P := by
  have hc (e : PlaneRay) : Continuous fun t : ℝ => ns q ρ (planeContinuous e) t := ns_cont e
  have hm (t : ℝ) : Measurable fun e : PlaneRay => ns q ρ (planeContinuous e) t := ns_meas t
  have key (S : ℝ) (hS : 0 < S) : AEMeasurable (fun e => ns q ρ (planeContinuous e) (e.firstRadius S)) P :=
    aem_at (u := fun t e => ns q ρ (planeContinuous e) t) hc hm (aemeasurable_first (hP.mono fun _ h => h.1) hS)
  refine ((key R' hR').sub (key R hR)).congr ?_
  filter_upwards [hP] with e he
  simp only [Pi.sub_apply]
  rw [pc_eq ⟨he.1.gen, he.2⟩]
  rfl

/-- **The noise between first visits and the noise between fixed times.** -/
theorem yn_osc {e : PlaneRay} (hg : e.generated) (hX : Continuous e.X) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) {n : ℕ} (hn : 3 ≤ n) :
    |yn q ρ (4*Real.exp (-(n : ℝ))) (4*Real.exp (-(n : ℝ)))⁻¹ e - (ns q ρ e n - ns q ρ e (-(n : ℝ)))| ≤
      bmOsc (bn q ρ (-n)) 0 3 e + 2*bmOsc (bn q ρ (-n)) (2*n-3 : ℝ).toNNReal 3 e := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he := Real.exp_pos (-(n : ℝ))
  have h16 : Real.log 16 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (3 : ℝ) = 1+1+1 by norm_num, Real.exp_add, Real.exp_add]
    have := Real.exp_one_gt_d9
    nlinarith [mul_pos (Real.exp_pos 1) (Real.exp_pos 1), mul_self_nonneg (Real.exp 1 - 2.7)]
  have h4 : Real.log 4 ≤ 3 := (Real.log_le_log (by norm_num) (by norm_num)).trans h16
  have h4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  set R := 4*Real.exp (-(n : ℝ)) with hR
  have hRp : 0 < R := by positivity
  obtain ⟨a1,a2,-,-⟩ := N75_0Fin.timeStep e hg ht R hRp
  obtain ⟨b1,b2,-,-⟩ := N75_0Fin.timeStep e hg ht R⁻¹ (inv_pos.2 hRp)
  rw [show R/4 = Real.exp (-(n : ℝ)) by rw [hR]; ring, Real.log_exp] at a1
  have lR : Real.log R = Real.log 4 - n := by rw [hR, Real.log_mul (by norm_num) he.ne', Real.log_exp]; ring
  rw [lR] at a2
  rw [Real.log_inv, lR] at b2
  rw [show R⁻¹/4 = (16*Real.exp (-(n : ℝ)))⁻¹ by rw [hR]; field_simp; norm_num, Real.log_inv, Real.log_mul (by norm_num) he.ne', Real.log_exp] at b1
  set T := e.firstRadius R
  set T' := e.firstRadius R⁻¹
  have hc : planeContinuous e = e := pc_eq ⟨hg,hX⟩
  have hB (t : ℝ) (h0 : -(n : ℝ) ≤ t) : bn q ρ (-n) (t+n).toNNReal e = ns q ρ e t - ns q ρ e (-(n : ℝ)) := by
    unfold bn
    rw [hc, Real.coe_toNNReal _ (by linarith), show -(n : ℝ)+(t+n) = t by ring]
  have hB0 : bn q ρ (-n) 0 e = 0 := by simp [bn]
  have c1 : |bn q ρ (-n) (T+n).toNNReal e - bn q ρ (-n) 0 e| ≤ _ := le_osc (s := 3) (bn_cont (-(n : ℝ)) e) ⟨zero_le, by
    rw [Real.toNNReal_le_iff_le_coe]; push_cast; linarith⟩
  have hu (t : ℝ) (h1 : (n : ℝ)-3 ≤ t) (h2 : t ≤ n) :
      |bn q ρ (-n) (t+n).toNNReal e - bn q ρ (-n) (2*n-3 : ℝ).toNNReal e| ≤ bmOsc (bn q ρ (-n)) (2*n-3 : ℝ).toNNReal 3 e :=
    le_osc (bn_cont (-(n : ℝ)) e) ⟨Real.toNNReal_le_toNNReal (by linarith), by
      rw [Real.toNNReal_le_iff_le_coe]; push_cast; rw [Real.coe_toNNReal _ (by linarith)]; linarith⟩
  have c2 := hu T' (by linarith) (by linarith)
  have c3 := hu n (by linarith) le_rfl
  rw [hB0, hB T a1] at c1
  rw [hB T' (by linarith)] at c2
  rw [hB n (by linarith)] at c3
  unfold yn
  rw [abs_le] at c1 c2 c3 ⊢
  constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]

end IGBlueprint.Lib.N75_1Fin
