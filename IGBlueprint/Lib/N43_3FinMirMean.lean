import IGBlueprint.Lib.N43_3FinMirGen
import IGBlueprint.Lib.N24_4Represent
import IGBlueprint.Lib.N24_4Exterior

/-!
# Node 43.3: the mean of the mirrored plane ray

For a seed with `b = 0` and `r = 2π σ`: `rv_mean`: the mean of `rv e` at `σ z` is minus the mean of `e` at `z`, up to one multiple
of the period for all times. `rv_banks`: the banks are carried along.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N43_3Fin.Mir

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N24_5Scale IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N29_2
open InnerProductSpace (HarmonicAt HarmonicOnNhd)

variable {e : PlaneRay} {p : Seed}

/-! ### The logarithms -/

theorem rv_chart (hg : e.generated) (s : ℝ) (w : ℂ) : chart ((rv e).inv s) w = sigma (chart (e.inv s) (sigma w)) := by
  rw [rv_inv hg]; exact value_mirror _

theorem rv_recip (hg : e.generated) (s : ℝ) (w : ℂ) :
    recipChart ((rv e).inv s) w = sigma (recipChart (e.inv s) (sigma w)) := by
  rw [rv_inv hg]; exact inv_mir _ w

theorem rec_of (hg : e.generated) (s : ℝ) : reciprocalDisk (e.trace s) s (e.inv s) := (N24_5Ray.atTip_of_generated hg s).1

theorem sig_pd {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) : sigma w ∈ (puncDisc : Set ℂ) := ⟨sig_D.2 hw.1, sig_ne.2 hw.2⟩

theorem rv_denQ (hg : e.generated) (s : ℝ) {w : ℂ} (hw : w ∈ D) : denQ (rv e) s w = star (denQ e s (sigma w)) := by
  have h0 := rec_of hg s
  have h1 := rec_of (rv_generated hg) s
  by_cases hz : w = 0
  · subst hz; rw [sig_zero, (denQ_props h1).2.2, (denQ_props h0).2.2, star_one]
  unfold denQ
  rw [dslope_of_ne _ hz, dslope_of_ne _ (sig_ne.2 hz), slope_def_field, slope_def_field, recipChart_zero h1, recipChart_zero h0,
    rv_recip hg]
  simp only [sub_zero, star_mul', star_div₀]
  rw [show star (sigma w) = -w by rw [sigma_apply, star_neg, star_star], sigma_apply (recipChart _ _), neg_div, div_neg]
  simp only [Complex.star_def, Complex.conj_ofReal]

theorem rv_denL (hg : e.generated) (s : ℝ) {w : ℂ} (hw : w ∈ D) : denL (rv e) s w = star (denL e s (sigma w)) := by
  have hR := differentiableOn_recipChart (rec_of hg s) (N21_3.zero_mem_trace e s)
  have h1 := (hR.differentiableAt (isOpen_ball.mem_nhds (sig_D.2 hw))).hasDerivAt
  have h2 := (deriv_sig h1).congr_of_eventuallyEq (.of_forall fun x => rv_recip hg s x)
  unfold denL
  rw [h2.deriv, star_mul']
  simp only [Complex.star_def, Complex.conj_ofReal]

theorem rv_logs (hg : e.generated) (s : ℝ) :
    (∀ w ∈ D, extQ (rv e) s w = star (extQ e s (sigma w))) ∧ ∀ w ∈ D, extL (rv e) s w = star (extL e s (sigma w)) := by
  have h0 := rec_of hg s
  have h1 := rec_of (rv_generated hg) s
  have cs : ∀ {f : ℂ → ℂ}, ContinuousOn f D → ContinuousOn (fun w => star (f (sigma w))) D := fun hf =>
    continuous_star.comp_continuousOn (hf.comp sigma.continuous.continuousOn fun w hw => sig_D.2 hw)
  have he : ∀ x : ℂ, Complex.exp (star x) = star (Complex.exp x) := fun x => Complex.exp_conj x
  refine ⟨eq_of_exp_eq_on_D (differentiableOn_extDisc h1 (extLog_Q_spec h1).1 (extLog_Q_spec h1).2.1).continuousOn
    (cs (differentiableOn_extDisc h0 (extLog_Q_spec h0).1 (extLog_Q_spec h0).2.1).continuousOn) (fun w hw => ?_)
    (by simp [extQ, extDisc_zero]), eq_of_exp_eq_on_D (differentiableOn_extDisc h1 (extLog_L_spec h1).1 (extLog_L_spec h1).2.1).continuousOn
    (cs (differentiableOn_extDisc h0 (extLog_L_spec h0).1 (extLog_L_spec h0).2.1).continuousOn) (fun w hw => ?_)
    (by simp [extL, extDisc_zero])⟩
  · refine (exp_extQ_eq h1 hw).trans ?_
    rw [he]
    refine Eq.trans ?_ (congrArg star (exp_extQ_eq h0 (sig_D.2 hw))).symm
    rw [rv_denQ hg s hw, star_inv₀]
  · refine (exp_extL_eq h1 hw).trans ?_
    rw [he]
    refine Eq.trans ?_ (congrArg star (exp_extL_eq h0 (sig_D.2 hw))).symm
    rw [rv_denL hg s hw, star_inv₀]

theorem rv_jCoord (hg : e.generated) {s : ℝ} {z : ℂ} (hz : z ∈ e.exterior s) : (rv e).jCoord s (sigma z) = sigma (e.jCoord s z) := by
  have hf := rec_of hg s
  rw [← exterior_eq hf] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [jCoord_chart hf hw]
  have h2 := rv_chart hg s (sigma w)
  rw [sigma_sigma] at h2
  rw [← h2, jCoord_chart (rec_of (rv_generated hg) s) (sig_pd hw)]

theorem rv_chartTerm (hg : e.generated) (hb : p.b = 0) {s : ℝ} {z : ℂ} (hz : z ∈ e.exterior s) :
    (rv e).chartTerm p s (sigma z) = -e.chartTerm p s z - 2 * π * p.σ := by
  have hf := rec_of hg s
  rw [← exterior_eq hf] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hw' := sig_pd hw
  have h2 := rv_chart hg s (sigma w)
  rw [sigma_sigma] at h2
  have hq := (rv_logs hg s).1 _ hw'.1
  have hl := (rv_logs hg s).2 _ hw'.1
  rw [sigma_sigma] at hq hl
  have hq' : ∀ (u : PlaneRay) {x : ℂ}, x ≠ 0 → extQ u s x =
      u.extLog s (fun x => x * u.jCoord s x / Real.exp s) (chart (u.inv s) x) := fun u _ hx => extDisc_of_ne _ hx
  have hl' : ∀ (u : PlaneRay) {x : ℂ}, x ≠ 0 → extL u s x =
      u.extLog s (fun x => -x ^ 2 * deriv (u.jCoord s) x / Real.exp s) (chart (u.inv s) x) := fun u _ hx => extDisc_of_ne _ hx
  rw [← h2]
  simp only [PlaneRay.chartTerm]
  rw [← hq' _ hw'.2, ← hl' _ hw'.2, ← hq' _ hw.2, ← hl' _ hw.2, hq, hl, hb]
  simp only [Complex.star_def, Complex.conj_im]
  ring

/-! ### The harmonic term -/

theorem arg_sig {w c : ℂ} (hw : ‖w‖ < 1) (hc : ‖c‖ = 1) : (1 - sigma w * sigma c).arg = -(1 - w * c).arg := by
  have h1 : 1 - sigma w * sigma c = (starRingEnd ℂ) (1 - w * c) := by
    simp only [sigma_apply, map_sub, map_one, map_mul, Complex.star_def]; ring
  have h2 : (1 - w * c).arg ≠ π := fun h => by
    have h3 := (Complex.arg_eq_pi_iff.1 h).1
    have h4 := Complex.re_le_norm (w * c)
    rw [norm_mul, hc, mul_one] at h4
    simp only [Complex.sub_re, Complex.one_re] at h3
    linarith
  rw [h1, Complex.arg_conj, ite_eq_right h2]

theorem cis_flip (u : ℝ) (m : ℤ) : cis (-u - π + 2 * π * m) = sigma (cis u) := by
  have h : cis (-(2 * π)) = 1 := by simpa using N21_2.cis_int (-1)
  rw [N21_2.cis_add, N21_2.cis_int, mul_one, sig_cis, show -u - π = (π - u) + -(2 * π) by ring, N21_2.cis_add, h, mul_one]

theorem harm_flip (hp : p.good) (hr : p.r = 2 * π * p.σ) (u v : ℝ) (m : ℤ) {w : ℂ} (hw : ‖w‖ < 1) :
    (CircleWord.reciprocal (-(-u - π + 2 * π * m)) (-(-v - π + 2 * π * (m + 1 : ℤ))) p.ρ).harmonic p.q p.C (sigma w) =
      -(CircleWord.reciprocal (-u) (-v) p.ρ).harmonic p.q p.C w + m * p.r := by
  rw [N24_4.turn_harmonic, N24_4.turn_harmonic, cis_flip, cis_flip, arg_sig hw (ArcNonconstancy.norm_cis _),
    arg_sig hw (ArcNonconstancy.norm_cis _)]
  have hs : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hp.1).ne'
  have h1 : p.σ = (p.ρ + 2) * (1 / Real.sqrt p.q) / 2 := by
    have h2 : (p.ρ + 2) * (π / Real.sqrt p.q) = 2 * π * p.σ := hr
    have := Real.pi_ne_zero
    field_simp at h2 ⊢
    linarith
  unfold Seed.r Seed.C
  rw [h1, show lam p.q = π / Real.sqrt p.q from rfl]
  push_cast
  field_simp
  ring

/-! ### The mean -/

theorem rv_ext (hp : p.good) (hb : p.b = 0) (hr : p.r = 2 * π * p.σ) (hg : e.generated) :
    ∃ n : ℤ, ∀ s, ∀ z ∈ e.exterior s, (rv e).extMean p s (sigma z) = -e.extMean p s z + n * p.r := by
  obtain ⟨m, hm⟩ := rv_U e
  refine ⟨m - 1, fun s z hz => ?_⟩
  have hV : (rv e).V s = -e.V s - π + 2 * π * (m + 1 : ℤ) := by
    show (rv e).U s + (fullTurn - e.X s) = -(e.U s + e.X s) - π + 2 * π * (m + 1 : ℤ)
    rw [hm]; unfold fullTurn; push_cast; ring
  have hw : ‖e.jCoord s z‖ < 1 := mem_ball_zero_iff.1 (jCoord_mem (rec_of hg s) hz).1
  have h1 := harm_flip hp hr (e.U s) (e.V s) m hw
  unfold PlaneRay.extMean PlaneRay.lifted
  rw [rv_jCoord hg hz, rv_chartTerm hg hb hz, hm, hV, h1]
  push_cast
  rw [hr]; ring

theorem harm_sig {m : ℂ → ℝ} {z : ℂ} (hm : HarmonicAt m (sigma z)) : HarmonicAt (fun x => m (sigma x)) z := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 (InnerProductSpace.isOpen_setOfPred_harmonicAt (f := m)) _ hm
  have hmR : HarmonicOnNhd m (ball (sigma z) R) := fun x hx => hball hx
  obtain ⟨F, hF, hFre⟩ := hmR.exists_analyticOnNhd_ball_re_eq
  have hev : ∀ᶠ x in 𝓝 z, sigma x ∈ ball (sigma z) R :=
    sigma.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hR))
  have hG : AnalyticAt ℂ (fun x => sigma (F (sigma x))) z := by
    refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
    filter_upwards [hev] with x hx
    exact (deriv_sig (hF _ hx).differentiableAt.hasDerivAt).differentiableAt
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 hG.harmonicAt_re.neg
  filter_upwards [hev] with x hx
  have h1 := hFre hx
  have h2 : (F (sigma x)).re = m (sigma x) := h1
  show -(sigma (F (sigma x))).re = m (sigma x)
  rw [← h2, sigma_apply]; simp

theorem rv_mean (hp : p.good) (hb : p.b = 0) (hr : p.r = 2 * π * p.σ) (hg : e.generated) {s : ℝ} (hB : e.hasBanks p s) :
    ∃ n : ℤ, ∀ z ∈ e.outside s, (rv e).mean p s (sigma z) = -e.mean p s z + n * p.r ∧
      (z ∉ e.exterior s → Tendsto (fun t => (rv e).extMean p t (sigma z)) (𝓝[<] ((rv e).loss (sigma z)))
        (𝓝 ((rv e).mean p s (sigma z)))) := by
  obtain ⟨n, h⟩ := rv_ext hp hb hr hg
  refine ⟨n, fun z hz => ?_⟩
  by_cases hx : z ∈ e.exterior s
  · refine ⟨?_, fun H => (H hx).elim⟩
    simp only [PlaneRay.mean, ite_eq_left hx, ite_eq_left ((rv_exterior e).2 hx)]
    exact h s z hx
  have hz0 : z ≠ 0 := fun h0 => hz (h0.symm ▸ N21_3.zero_mem_trace _ _)
  have ht := hB.2 _ ⟨hz, hx⟩
  have hlim : Tendsto (fun t => (rv e).extMean p t (sigma z)) (𝓝[<] ((rv e).loss (sigma z))) (𝓝 (-e.mean p s z + n * p.r)) := by
    rw [rv_loss]
    refine (ht.neg.add tendsto_const_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t hlt
    exact (h t z (N24_4.exterior_before hg hlt hz0)).symm
  have heq : (rv e).mean p s (sigma z) = -e.mean p s z + n * p.r := by
    rw [PlaneRay.mean, ite_eq_right (mt (rv_exterior e).1 hx)]
    exact hlim.limUnder_eq
  exact ⟨heq, fun _ => by rw [heq]; exact hlim⟩

/-- **The banks and the mean of the mirrored ray.** -/
theorem rv_banks (hp : p.good) (hb : p.b = 0) (hr : p.r = 2 * π * p.σ) (hg : e.generated) {s : ℝ} (hB : e.hasBanks p s) :
    (rv e).hasBanks p s ∧ ∃ n : ℤ, ∀ z ∈ (rv e).outside s, (rv e).mean p s z = -e.mean p s (sigma z) + n * p.r := by
  obtain ⟨n, h⟩ := rv_mean hp hb hr hg hB
  have hout : ∀ {z}, z ∈ (rv e).outside s → sigma z ∈ e.outside s := fun {z} hz => by
    rw [← rv_outside, sigma_sigma]; exact hz
  have h' : ∀ z ∈ (rv e).outside s, (rv e).mean p s z = -e.mean p s (sigma z) + n * p.r := fun z hz => by
    have := (h _ (hout hz)).1
    rwa [sigma_sigma] at this
  refine ⟨⟨fun z hz => ?_, fun z hz => ?_⟩, n, h'⟩
  · have hgen := rv_generated hg s
    have ho := (isClosed_trace _ s hgen.1 hgen.2.2.1).isOpen_compl
    have hloc : (fun x => -e.mean p s (sigma x) + n * p.r) =ᶠ[𝓝 z] (rv e).mean p s :=
      (ho.eventually_mem hz).mono fun w hw => (h' w hw).symm
    refine (InnerProductSpace.harmonicAt_congr_nhds hloc).1 ?_
    exact (harm_sig (hB.1 _ (hout hz))).neg.add (InnerProductSpace.harmonicAt_const _)
  · have h1 := (h _ (hout hz.1)).2 fun h2 => hz.2 (by rwa [← rv_exterior, sigma_sigma] at h2)
    rwa [sigma_sigma] at h1

end IGBlueprint.Lib.N43_3Fin.Mir
