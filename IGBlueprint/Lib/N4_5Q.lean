import IGBlueprint.Lib.N4_5P
import IGBlueprint.Lib.N4_5N
import IGBlueprint.Lib.N4_7Dim

/-!
# Node 4.5: the covariance along the growing trace (`TraceCov`)

Along times increasing to the lifetime, the domains off the trace decrease. By the Hilbert part
(`N4_5O`) their variances converge to the variance off the whole trace as soon as no nonzero
gradient vector lies in the closure of every domain and is orthogonal to the closure of the
limit domain. Such a vector is approximated by gradients of test functions of a domain at a late
time; cutting these off near the end point (or near infinity when the lifetime is infinite) gives
test functions off the whole trace. The cost of the cut is controlled by the Poincaré inequality
on circles (`N4_5P`), since every such circle meets the trace before the late time or the real
line, and by the smallness of the vector near the end point.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set Topology Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N4_5Q

open QuantumZipper QuantumZipper.K3 IGBlueprint.Lib.N4_5O IGBlueprint.Lib.N4_5P

local notation "QH" => QuantumZipper.H

/-! ### One cut -/

theorem mem_zeroSpace_mul {f w : ℂ → ℝ} {U : Set ℂ} (hf : f ∈ zeroSpace U)
    (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w) : f * w ∈ zeroSpace U :=
  ⟨hf.1.mul hw, hf.2.1.mul_right, (tsupport_mul_subset_left).trans hf.2.2⟩

/-- **One cut**: the pairing of a vector orthogonal to the test functions of `W` with a gradient
of a test function `f` is controlled by the part of the vector in `S`. -/
theorem step (d : GradSpace QH) {S W : Set ℂ} (hS : MeasurableSet S) {f w : ℂ → ℝ}
    (hf : f ∈ zeroSpace QH) (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w) {p : ℂ} {a b K : ℝ}
    (ha : 0 < a) (hw1 : ∀ z, |w z| ≤ 1) (hwS : ∀ z, w z ≠ 0 → z ∈ S)
    (hdw : ∀ z, ‖fderiv ℝ w z‖ ≤ K) (hdwA : ∀ z, fderiv ℝ w z ≠ 0 → z ∈ ann p a b)
    (hAS : ann p a b ⊆ S) (hz : ∀ r ∈ Icc a b, ∃ z, ‖z - p‖ = r ∧ f z = 0)
    (hloc : ∀ z ∉ S, fderiv ℝ (f * w) z = 0) (hg : f * (fun z => 1 - w z) ∈ zeroSpace W)
    (hd : d ∈ (KV W)ᗮ) :
    ⟪d, gradFeat QH (f * fun z => 1 - w z)⟫ = 0 ∧
      |⟪d, gradFeat QH f - gradFeat QH (f * fun z => 1 - w z)⟫| ≤
        ‖restr hS d‖ * (√(2 + 8 * π ^ 2 * K ^ 2 * b ^ 2) * (‖restr hS d‖ + ‖d - gradFeat QH f‖)) := by
  have hfw : f * w ∈ zeroSpace QH := mem_zeroSpace_mul hf hw
  have hgH : f * (fun z => 1 - w z) ∈ zeroSpace QH := mem_zeroSpace_mul hf (contDiff_const.sub hw)
  refine ⟨(Submodule.mem_orthogonal' _ _).1 hd _ (gradFeat_mem_gradClosure hg), ?_⟩
  have e : gradFeat QH f - gradFeat QH (f * fun z => 1 - w z) = gradFeat QH (f * w) := by
    have h1 : f = f * (fun z => 1 - w z) + f * w := by funext z; simp; ring
    have h2 := gradFeat_add (isDNSpace_zeroSpace QH) hgH hfw
    rw [← h1] at h2
    rw [h2]; abel
  rw [e]
  exact inner_bound hS d hf hfw hloc (Real.sqrt_nonneg _)
    (norm_gradFeat_mul_le hf hfw (hw.of_le (by simp)) hS ha hw1 hwS hdw hdwA hAS hz)

/-! ### The trace of the path -/

open IGBlueprint IGBlueprint.Lib.PathMeasurable

theorem mem_finiteTrace {a : Stage} (h : a.generated) (s : ℝ≥0) :
    a.η s ∈ a.path.finiteTrace := by
  have hg := good_of_generated h
  change pt (a.η s) ∈ a.path.trace
  rw [path_eq_raw hg, IGBlueprint.Lib.N4_7Dim.trace_ofRaw]
  have hu0 : (0 : ℝ) ≤ s / (1 + s) := by positivity
  have hu1 : (s : ℝ) / (1 + s) < 1 := by rw [div_lt_one (by positivity)]; linarith
  refine ⟨⟨(s : ℝ) / (1 + s), hu0, hu1.le⟩, ?_⟩
  rw [raw_apply, ite_eq_left hg]
  simp only [Stage.fromTime, ite_eq_left hu1]
  congr 2
  have e : (s : ℝ) / (1 + s) / (1 - s / (1 + s)) = s := by
    field_simp
    ring
  rw [e, Real.toNNReal_coe]

/-! ### Test functions of a domain at a late time -/

open IGBlueprint.Lib.N4_5K IGBlueprint.Lib.N4_5L

theorem zero_off {a : Stage} {u : ℝ≥0∞} {f : ℂ → ℝ} (hf : f ∈ zeroSpace (offAt a u)) {z : ℂ}
    (hz : z ∉ offAt a u) : f z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (hf.2.2 h)

theorem zero_track {a : Stage} {u : ℝ≥0∞} {f : ℂ → ℝ} (hf : f ∈ zeroSpace (offAt a u)) {z : ℂ}
    (hz : z ∈ a.track u.toNNReal) : f z = 0 :=
  zero_off hf fun h => h.2 ⟨h.1, hz⟩

theorem zero_low {a : Stage} {u : ℝ≥0∞} {f : ℂ → ℝ} (hf : f ∈ zeroSpace (offAt a u)) {z : ℂ}
    (hz : z.im ≤ 0) : f z = 0 :=
  zero_off hf fun h => (not_lt.2 hz) h.1

theorem mem_zeroSpace_H {a : Stage} {u : ℝ≥0∞} {f : ℂ → ℝ} (hf : f ∈ zeroSpace (offAt a u)) :
    f ∈ zeroSpace QH :=
  ⟨hf.1, hf.2.1, hf.2.2.trans fun _ hz => hz.1⟩

/-- The cut function vanishes off the whole trace if `1 - w` vanishes near the late part. -/
theorem g_mem {a : Stage} (ha : a.generated) {u : ℝ≥0∞} {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace (offAt a u)) {w : ℂ → ℝ} (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w)
    (hfar : ∀ s : ℝ≥0, u.toNNReal < s → (s : ℝ≥0∞) ≤ a.life →
      a.η s ∉ tsupport fun z => 1 - w z) :
    f * (fun z => 1 - w z) ∈ zeroSpace (offTr a.path : Set ℂ) := by
  refine ⟨hf.1.mul (contDiff_const.sub hw), hf.2.1.mul_right, fun z hz => ?_⟩
  have h1 : z ∈ offAt a u := hf.2.2 (tsupport_mul_subset_left hz)
  have h2 : z ∈ tsupport fun z => 1 - w z := tsupport_mul_subset_right hz
  refine ⟨h1.1, fun hzt => ?_⟩
  obtain ⟨⟨s, hs, rfl⟩, -⟩ := IGBlueprint.Lib.N4_7Dim.finiteTrace_subset ha ⟨h1.1, hzt⟩
  rcases le_or_gt s u.toNNReal with hsu | hsu
  · exact h1.2 ⟨h1.1, s, ⟨zero_le, hsu⟩, rfl⟩
  · exact hfar s hsu hs h2

theorem fderiv_mul_eq_zero {f w : ℂ → ℝ} {z : ℂ} (h : w =ᶠ[𝓝 z] 0) :
    fderiv ℝ (f * w) z = 0 := by
  have e : f * w =ᶠ[𝓝 z] fun _ => (0 : ℝ) := h.mono fun y hy => by simp [hy]
  rw [e.fderiv_eq, fderiv_const_apply]

/-! ### The synthesis -/

theorem bound_arith {r e δ ε C : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (he0 : 0 ≤ e) (hr : r ≤ δ)
    (he : e ≤ δ) (hδ : δ ≤ min ε (min 1 (ε / (2 * C + 1)))) (hε : 0 < ε) :
    r * (C * (r + e)) ≤ ε := by
  have h1 : δ ≤ 1 := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h2 : δ ≤ ε / (2 * C + 1) := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ0 : 0 ≤ δ := hr0.trans hr
  calc r * (C * (r + e)) ≤ δ * (C * (δ + δ)) := by gcongr
    _ = 2 * C * δ * δ := by ring
    _ ≤ 2 * C * δ * 1 := by gcongr
    _ ≤ (2 * C + 1) * (ε / (2 * C + 1)) := by nlinarith
    _ = ε := by field_simp

theorem const_eq {M b : ℝ} (hb : 0 < b) :
    √(2 + 8 * π ^ 2 * (2 * M / b) ^ 2 * b ^ 2) = √(2 + 32 * π ^ 2 * M ^ 2) := by
  congr 1
  field_simp
  ring

/-- **Synthesis**: a gradient vector in the closure of every domain at a time before the lifetime
and orthogonal to the closure of the domain off the whole trace is zero. -/
theorem synth {a : Stage} (ha : a.generated) {t : ℕ → ℝ≥0∞} (hlt : ∀ n, t n < a.life)
    (hlim : Tendsto t atTop (𝓝 a.life)) (d : GradSpace QH)
    (hd : ∀ n, d ∈ KV (offAt a (t n))) (hdW : d ∈ (KV (offTr a.path : Set ℂ))ᗮ) : d = 0 := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_cut
  set C := √(2 + 32 * π ^ 2 * M ^ 2)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hη := IGBlueprint.Lib.N4_3Start.eta_continuous ha
  refine eq_zero_of_approx fun ε hε => ?_
  set δ := min ε (min 1 (ε / (2 * C + 1)))
  have hδ : 0 < δ := lt_min hε (lt_min one_pos (by positivity))
  -- a test function of a late domain close to `d`
  have happrox : ∀ m, ∃ f ∈ zeroSpace (offAt a (t m)), ‖d - gradFeat QH f‖ ≤ δ := fun m => by
    obtain ⟨y, ⟨f, hf, rfl⟩, hy⟩ := Metric.mem_closure_iff.1 (mem_closure_of_KV (hd m)) δ hδ
    exact ⟨f, hf, by rw [← dist_eq_norm]; exact hy.le⟩
  have htop : ∀ m, t m ≠ ⊤ := fun m => ne_top_of_lt (hlt m)
  by_cases hfin : a.life = ⊤
  · -- infinite lifetime: cut near infinity
    have hT : ∀ k : ℕ, MeasurableSet {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖} := fun k =>
      (isOpen_lt continuous_const continuous_norm).measurableSet
    have hanti : Antitone fun k : ℕ => {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖} := fun i j hij z hz => by
      simp only [mem_ofPred_eq] at hz ⊢
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith
    have hnull : volume (⋂ k : ℕ, {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖}) = 0 := by
      have : (⋂ k : ℕ, {z : ℂ | ((k : ℝ) + 1) / 4 < ‖z‖}) = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz => ?_
        simp only [mem_iInter, mem_ofPred_eq] at hz
        obtain ⟨k, hk⟩ := exists_nat_gt (4 * ‖z‖)
        have := hz k
        linarith
      rw [this, measure_empty]
    obtain ⟨k, hk⟩ := small_restr hT hanti hnull d hδ
    set R : ℝ := (k : ℝ) + 1
    have hR : 0 < R := by positivity
    -- the trace leaves the ball of radius `R`
    have hinf : Tendsto (fun s => ‖a.η s‖) atTop atTop := by
      have h1 := ha.2.2.2 hfin
      have h2 : Tendsto a.η atTop (Filter.comap ((↑) : ℂ → OnePoint ℂ) (𝓝 (OnePoint.infty : OnePoint ℂ))) :=
        tendsto_comap_iff.2 h1
      rw [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact] at h2
      exact tendsto_norm_cocompact_atTop.comp h2
    obtain ⟨T0, hT0⟩ := eventually_atTop.1 (hinf.eventually_gt_atTop R)
    rw [hfin] at hlim
    obtain ⟨m, hm⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_top_iff_nnreal.1 hlim T0)
    have hTm : T0 < (t m).toNNReal := by
      have := hm m le_rfl
      rwa [← ENNReal.coe_toNNReal (htop m), ENNReal.coe_lt_coe] at this
    obtain ⟨f, hf, hfd⟩ := happrox m
    set w : ℂ → ℝ := fun z => 1 - bump 0 R z
    have hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w := contDiff_const.sub (contDiff_bump 0 R)
    have hdw' : ∀ z, fderiv ℝ w z = -fderiv ℝ (bump 0 R) z := fun z => by
      rw [fderiv_const_sub]
    have hst := step d (hT k) (mem_zeroSpace_H hf) hw (p := 0) (a := R / 2) (b := R)
      (K := 2 * M / R) (by positivity)
      (fun z => by
        have h0 := bump_nonneg 0 R z; have h1 := bump_le_one 0 R z
        rw [abs_le]; constructor <;> simp only [w] <;> linarith)
      (fun z hz => by
        simp only [mem_ofPred_eq]
        by_contra hc
        rw [not_lt] at hc
        refine hz ?_
        simp only [w, bump_of_le hR (show ‖z - 0‖ ≤ R / 2 by rw [sub_zero]; linarith), sub_self])
      (fun z => by rw [hdw', norm_neg]; exact norm_fderiv_bump_le hR hM z)
      (fun z hz => by
        rw [hdw', neg_ne_zero] at hz
        by_contra hc
        simp only [ann, mem_ofPred_eq, not_and_or, not_le] at hc
        exact hz (fderiv_bump_eq_zero hR hc))
      (fun z hz => by
        simp only [ann, mem_ofPred_eq, sub_zero] at hz
        simp only [mem_ofPred_eq]
        linarith [hz.1])
      (fun r hr => ⟨-(r * Complex.I), by
          rw [sub_zero, norm_neg, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_of_nonneg (by linarith [hr.1])],
        zero_low hf (by simp; linarith [hr.1])⟩)
      (fun z hz => by
        simp only [mem_ofPred_eq, not_lt] at hz
        refine fderiv_mul_eq_zero ?_
        have hop : IsOpen {y : ℂ | ‖y‖ < R / 2} := isOpen_lt continuous_norm continuous_const
        filter_upwards [hop.mem_nhds (show ‖z‖ < R / 2 by linarith)] with y hy
        simp only [w, Pi.zero_apply,
          bump_of_le hR (show ‖y - 0‖ ≤ R / 2 by rw [sub_zero]; exact hy.le), sub_self])
      (g_mem ha hf hw fun s hs _ => by
        rw [notMem_tsupport_iff_eventuallyEq]
        have hop : IsOpen {y : ℂ | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hop.mem_nhds (hT0 s (hTm.trans hs).le)] with y hy
        simp only [w, Pi.zero_apply, sub_sub_cancel,
          bump_of_ge hR (show R ≤ ‖y - 0‖ by rw [sub_zero]; exact hy.le)])
      hdW
    rw [const_eq hR] at hst
    exact ⟨_, _, hfd.trans (min_le_left _ _), hst.1, hst.2.trans (bound_arith hC (norm_nonneg _)
      (norm_nonneg _) hk hfd le_rfl hε)⟩
  · -- finite lifetime: cut near the end point
    set ζ := a.life.toNNReal
    set p := a.η ζ
    have hT : ∀ k : ℕ, MeasurableSet (Metric.ball p (2 * (1 / ((k : ℝ) + 1)))) := fun k =>
      Metric.isOpen_ball.measurableSet
    have hanti : Antitone fun k : ℕ => Metric.ball p (2 * (1 / ((k : ℝ) + 1))) := fun i j hij =>
      Metric.ball_subset_ball (by
        have : (i : ℝ) ≤ j := by exact_mod_cast hij
        gcongr)
    have hnull : volume (⋂ k : ℕ, Metric.ball p (2 * (1 / ((k : ℝ) + 1)))) = 0 := by
      refine measure_mono_null (fun z hz => ?_) (measure_singleton p)
      simp only [mem_iInter, Metric.mem_ball] at hz
      rw [mem_singleton_iff, ← dist_le_zero]
      refine le_of_forall_pos_le_add fun e he => ?_
      obtain ⟨k, hk⟩ := exists_nat_gt (2 / e)
      have := hz k
      have h2 : 2 * (1 / ((k : ℝ) + 1)) < e := by
        rw [div_lt_iff₀ he] at hk
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    obtain ⟨k, hk⟩ := small_restr hT hanti hnull d hδ
    set b : ℝ := 1 / ((k : ℝ) + 1)
    have hb : 0 < b := by positivity
    -- the late trace stays near the end point
    obtain ⟨ρ, hρ, hcont⟩ := Metric.continuousAt_iff.1 (hη.continuousAt (x := ζ)) (b / 2)
      (by positivity)
    have hlim' : Tendsto (fun n => (t n).toNNReal) atTop (𝓝 ζ) :=
      (ENNReal.tendsto_toNNReal hfin).comp hlim
    obtain ⟨m, hm⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hlim') ρ hρ)
    have hmζ : (t m).toNNReal ≤ ζ := ENNReal.toNNReal_mono hfin (hlt m).le
    have hnear : ∀ s : ℝ≥0, (t m).toNNReal ≤ s → (s : ℝ≥0∞) ≤ a.life → ‖a.η s - p‖ < b / 2 := by
      intro s h1 h2
      have hsζ : s ≤ ζ := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]; exact h2
      refine (dist_eq_norm (a.η s) p) ▸ hcont ?_
      have := hm m le_rfl
      rw [NNReal.dist_eq] at this ⊢
      rw [abs_sub_comm] at this ⊢
      rw [abs_of_nonneg (by simp [hsζ])] at ⊢
      rw [abs_of_nonneg (by simp [hmζ])] at this
      have : (s : ℝ) ≥ (t m).toNNReal := by exact_mod_cast h1
      linarith
    obtain ⟨f, hf, hfd⟩ := happrox m
    set w : ℂ → ℝ := bump p b
    have hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w := contDiff_bump p b
    have hst := step d (hT k) (mem_zeroSpace_H hf) hw (p := p) (a := b / 2) (b := b)
      (K := 2 * M / b) (by positivity)
      (fun _ => by rw [abs_of_nonneg (bump_nonneg _ _ _)]; exact bump_le_one _ _ _)
      (fun z hz => by
        rw [Metric.mem_ball, dist_eq_norm]
        by_contra hc
        rw [not_lt] at hc
        exact hz (bump_of_ge hb (by linarith)))
      (fun z => norm_fderiv_bump_le hb hM z)
      (fun z hz => by
        by_contra hc
        simp only [ann, mem_ofPred_eq, not_and_or, not_le] at hc
        exact hz (fderiv_bump_eq_zero hb hc))
      (fun z hz => by
        simp only [ann, mem_ofPred_eq] at hz
        rw [Metric.mem_ball, dist_eq_norm]
        linarith [hz.2])
      (fun r hr => by
        rcases le_or_gt p.im r with hpr | hpr
        · refine ⟨p - r * Complex.I, ?_, zero_low hf (by simp; linarith)⟩
          rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_of_nonneg (by linarith [hr.1])]
        · have hg : Continuous fun s : ℝ≥0 => ‖a.η s - p‖ :=
            (hη.sub continuous_const).norm
          have h0 : r ≤ ‖a.η 0 - p‖ := by
            rw [ha.1.1, zero_sub, norm_neg]
            exact hpr.le.trans (Complex.abs_im_le_norm p |>.trans' (le_abs_self _))
          have h1 : ‖a.η (t m).toNNReal - p‖ ≤ r :=
            ((hnear _ le_rfl (ENNReal.coe_toNNReal_le_self.trans (hlt m).le)).le).trans
              (by linarith [hr.1])
          obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc' zero_le hg.continuousOn ⟨h1, h0⟩
          exact ⟨a.η s, hsr, zero_track hf ⟨s, hs, rfl⟩⟩)
      (fun z hz => by
        rw [Metric.mem_ball, dist_eq_norm, not_lt] at hz
        refine fderiv_mul_eq_zero ?_
        have hop : IsOpen {y : ℂ | b < ‖y - p‖} :=
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        filter_upwards [hop.mem_nhds (show b < ‖z - p‖ by linarith)] with y hy
        simp only [w, Pi.zero_apply, bump_of_ge hb hy.le])
      (g_mem ha hf hw fun s hs hsl => by
        rw [notMem_tsupport_iff_eventuallyEq]
        have hop : IsOpen {y : ℂ | ‖y - p‖ < b / 2} :=
          isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
        filter_upwards [hop.mem_nhds (hnear s hs.le hsl)] with y hy
        simp only [w, Pi.zero_apply, bump_of_le hb hy.le, sub_self])
      hdW
    rw [const_eq hb] at hst
    exact ⟨_, _, hfd.trans (min_le_left _ _), hst.1, hst.2.trans (bound_arith hC (norm_nonneg _)
      (norm_nonneg _) hk hfd le_rfl hε)⟩

/-! ### The covariance along the growing trace -/

/-- **`TraceCov`**: along times increasing to the lifetime, the variances off the trace converge
to the variance off the whole trace of the path. -/
theorem traceCov : IGBlueprint.Lib.N4_5M.TraceCov := by
  intro a ha t hmono hlt hlim Φ
  set U : ℕ → Set ℂ := fun n => offAt a (t n)
  set W : Set ℂ := (offTr a.path : Set ℂ)
  have hU : ∀ n, IsOpen (U n) ∧ U n ⊆ QH := fun n =>
    IGBlueprint.Lib.N4_5M.offAt_open ha.1 (hlt n)
  have hW : IsOpen W ∧ W ⊆ QH := ⟨(offTr a.path).isOpen, fun z hz => hz.1⟩
  have hanti : Antitone U := fun n m hnm z hz => by
    refine ⟨hz.1, fun h => hz.2 ⟨h.1, ?_⟩⟩
    obtain ⟨s, hs, hsz⟩ := h.2
    refine ⟨s, ⟨hs.1, hs.2.trans ?_⟩, hsz⟩
    exact ENNReal.toNNReal_mono (ne_top_of_lt (hlt m)) (hmono hnm)
  have hWU : ∀ n, W ⊆ U n := fun n z hz => by
    refine ⟨hz.1, fun h => hz.2 ?_⟩
    obtain ⟨s, -, rfl⟩ := h.2
    exact mem_finiteTrace ha s
  set c := QuantumZipper.Thm11Asm.covVec QH Φ
  have hproj := tendsto_starProjection_anti (fun n => KV (U n)) (fun n m h => KV_mono (hanti h))
    (fun n => isClosed_KV _) (KV W) (fun n => KV_mono (hWU n))
    (fun d hd hdW => synth ha hlt hlim d hd hdW) c
  have hn := ((continuous_norm.tendsto _).comp hproj).pow 2
  have e1 : ∀ n, IGBlueprint.greenCov (offAt a (t n)) Φ Φ =
      ‖(KV (U n)).starProjection c‖ ^ 2 := fun n => cov_eq_norm_proj (hU n).1 (hU n).2 Φ
  have e2 : QuantumZipper.zeroGFFTestCov (offTr a.path) Φ Φ = ‖(KV W).starProjection c‖ ^ 2 :=
    cov_eq_norm_proj hW.1 hW.2 Φ
  rw [e2]
  exact hn.congr fun n => (e1 n).symm

/-- **(C2) of node 4.5** from a measurable mean pairing, the conditional mean at the end and the
pocket means. -/
theorem C2_of_meanAtEnd {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready)
    (h : ∃ M : Curve → ℂ → ℝ,
      (∀ Φ : HTest, Measurable fun c => ∫ z, M c z * Φ z) ∧ IGBlueprint.Lib.N4_5N.MeanAtEnd k w M ∧
      ∀ᵐ c ∂(paired k w).map Prod.fst, LocallyIntegrableOn (M c) (points hWin) ∧
        ∀ p : Pocket, p.eligible w c → IGBlueprint.Lib.N4_5J.PointMean k w p (M c)) :
    Conditional (paired k w) Prod.fst Prod.snd (PocketFields k w) :=
  IGBlueprint.Lib.N4_5N.C2_of_mean hk hw traceCov h

end IGBlueprint.Lib.N4_5Q
