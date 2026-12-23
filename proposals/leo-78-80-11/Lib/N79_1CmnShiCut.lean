import IGBlueprint.Lib.N79_1CmnShiTot
import IGBlueprint.Lib.N79_1CmnInnRel
import IGBlueprint.Lib.N79_1CmnOutTrn

/-!
# Node 79.1, `ShiftStep`: the two charts of one cut and their turning

`theta_turn`: the lifted exterior chart of the stub turns by `π / 2` over one full turn. `zeta_turn`: the lifted disk chart of the outer
region does not turn.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.QMarkov IGBlueprint.QLines
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1CmnShi

open N79_1Cmn N79_1CmnInn
open N80_3Fin.Grw (StripC)

variable {I : AnnularCut} {e : PlaneRay} {Θ : ℂ → ℂ} {θ : ℝ → ℝ}

/-- one full turn of the strip -/
def full : ℂ := (2 * π : ℝ) * Complex.I

theorem full_ne : full ≠ 0 := by
  unfold full
  exact mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') Complex.I_ne_zero

theorem strip_open (m : ℝ) : IsOpen (N79_2.strip m) := open_strip m
theorem strip_conv (m : ℝ) : Convex ℝ (N79_2.strip m) := N79_2.convex_strip m
theorem strip_ne {m : ℝ} (hm : 0 < m) : (N79_2.strip m).Nonempty := ⟨((m / 2 : ℝ) : ℂ), by
  show (((m / 2 : ℝ)) : ℂ).re ∈ Ioo 0 m
  rw [Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩⟩
theorem strip_full {m : ℝ} {w : ℂ} (hw : w ∈ N79_2.strip m) (v : ℝ) : w + v * full ∈ N79_2.strip m := by
  have h : w.re ∈ Ioo 0 m := hw
  show (w + v * full).re ∈ Ioo 0 m
  have e : (w + v * full).re = w.re := by simp [full]
  rwa [e]
theorem strip_full1 {m : ℝ} {w : ℂ} (hw : w ∈ N79_2.strip m) : w + full ∈ N79_2.strip m := by
  simpa using strip_full hw 1

theorem argOf_quarter : ArgOf (π / 2) ((-(2 * π) : ℂ) / full) := by
  have e : (-(2 * π) : ℂ) / full = Complex.I := by
    unfold full
    have h : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [div_eq_iff (mul_ne_zero (by push_cast; exact mul_ne_zero two_ne_zero h) Complex.I_ne_zero)]
    push_cast
    linear_combination -(2 * (π : ℂ)) * Complex.I_mul_I
  rw [e]
  refine ⟨Complex.I_ne_zero, ?_⟩
  rw [Complex.norm_I, Complex.ofReal_one, one_mul]
  unfold cis; push_cast; rw [Complex.exp_pi_div_two_mul_I]

theorem argOf_one {z : ℂ} (hz : z ≠ 0) : ArgOf 0 (z / z) := by
  rw [div_self hz]
  exact ⟨one_ne_zero, by simp [cis]⟩

/-- The lifted exterior chart, its exponential and its real part. -/
theorem theta_exp (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (S : StripC I e Θ θ) :
    ∀ w ∈ N79_2.strip I.modulus, Complex.exp (Complex.I * Θ w) = stubMap I w := fun w hw => by
  rw [S.exp w hw]
  show _ = value ((refRay I).j I.time (I.logPoint w))
  rw [(N80_3Fin.Grw.same_end (ray_spec hI).1 he ((ray_spec hI).2.symm.trans hst)).2.1]

theorem theta_diff (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (S : StripC I e Θ θ) :
    DifferentiableOn ℂ Θ (N79_2.strip I.modulus) := by
  obtain ⟨hr1, -⟩ := ref_read I hI (tipRead hI)
  have hc : ContinuousOn (fun w => Complex.I * Θ w) (N79_2.strip I.modulus) :=
    continuousOn_const.mul (S.cont.mono fun w hw => Ioo_subset_Ico_self hw)
  intro w hw
  have h := differentiableAt_of_exp_eq (strip_open _) (q := stubMap I) hr1 hc (theta_exp hI he hst S) hw
  have h2 : DifferentiableAt ℂ (fun w => -Complex.I * (Complex.I * Θ w)) w := h.const_mul _
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)).differentiableWithinAt
  show Θ z = -Complex.I * (Complex.I * Θ z)
  linear_combination Θ z * Complex.I_mul_I

/-- The real part of the lift is `refArg` up to a constant. -/
theorem theta_re (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (S : StripC I e Θ θ) :
    ∀ w ∈ N79_2.strip I.modulus, (Θ w).re = refArg I w + (θ I.driver - (refRay I).w I.time) := by
  have hm := hI.2.2.2.1
  obtain ⟨α, -, -, -, hαd, -, -, ⟨hac, haa, -, -, hal⟩, -⟩ := ref_data hI (tipRead hI)
  have hc : ContinuousOn (fun w => (Θ w).re - refArg I w) (N79_2.strip I.modulus) :=
    (Complex.continuous_re.comp_continuousOn (S.cont.mono fun w hw => Ioo_subset_Ico_self hw)).sub hac
  have hn : ∀ w ∈ N79_2.strip I.modulus, ∃ n : ℤ, (Θ w).re - refArg I w = n * (2 * π) := fun w hw => by
    have h1 : ArgOf (Complex.I * Θ w).im (stubMap I w) := by
      rw [← theta_exp hI he hst S w hw]
      refine ⟨Complex.exp_ne_zero _, ?_⟩
      rw [Complex.norm_exp, Complex.ofReal_exp, cis, ← Complex.exp_add, Complex.re_add_im]
    have h2 : (Complex.I * Θ w).im = (Θ w).re := by simp
    rw [h2] at h1
    exact N79_2.argOf_sub h1 (haa w hw)
  intro w hw
  have hl1 : Tendsto (fun w => (Θ w).re) (𝓝[I.openStrip] ((I.driver : ℂ) * Complex.I)) (𝓝 (θ I.driver)) := by
    have b2 : ((I.driver : ℂ) * Complex.I).re ∈ Ico 0 I.modulus := by simpa using hm
    have b3 := ((S.cont _ b2).mono (fun w (hw : w ∈ I.openStrip) => Ioo_subset_Ico_self hw)).tendsto
    rw [S.edge] at b3
    have b4 := (Complex.continuous_re.tendsto _).comp b3
    rw [Complex.ofReal_re] at b4
    exact b4
  have hl2 := hal I.driver
  rw [hαd] at hl2
  have h3 := hl1.sub hl2
  have : (𝓝[N79_2.strip I.modulus] ((I.driver : ℂ) * Complex.I)).NeBot := N80_3Fin.Clk.near_edge' hm _
  have h4 : (Θ w).re - refArg I w = θ I.driver - (refRay I).w I.time :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun w' hw' =>
      N79_Arms.const_turns (strip_conv _).isPreconnected hc hn hw hw')) h3
  linarith

/-- **The turning of the exterior chart.** -/
theorem theta_turn (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (S : StripC I e Θ θ) :
    Turn (N79_2.strip I.modulus) Θ (fun w => refTurn I w - refArg I w - π / 2) full (-(2 * π)) (π / 2) := by
  have hm := hI.2.2.2.1
  obtain ⟨α, -, -, -, -, -, -, ⟨hac, haa, -, hap, -⟩, hbl, -, hbp, hbπ⟩ := ref_data hI (tipRead hI)
  have hd := theta_diff hI he hst S
  refine turn_of (strip_open _) (strip_conv _) (strip_ne hm) hd (S.inj.mono fun w (hw : w.re ∈ Ioo 0 I.modulus) => (Ioo_subset_Ico_self hw : w.re ∈ Ico 0 I.modulus))
    ((hbl.1.sub hac).sub continuousOn_const) (fun w hw => ?_) full_ne (fun w hw => strip_full1 hw) (fun w hw => ?_) argOf_quarter ?_
  · -- the derivative
    have h1 : HasDerivAt (fun w => Complex.exp (Complex.I * Θ w)) (Complex.exp (Complex.I * Θ w) * (Complex.I * deriv Θ w)) w :=
      (((hd.differentiableAt ((strip_open _).mem_nhds hw)).hasDerivAt).const_mul Complex.I).cexp
    have h2 : deriv (stubMap I) w = stubMap I w * (Complex.I * deriv Θ w) := by
      rw [← theta_exp hI he hst S w hw, ← h1.deriv]
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [(strip_open _).mem_nhds hw] with y hy using (theta_exp hI he hst S y hy).symm
    have a1 := hbl.2 w hw
    have a2 := haa w hw
    have h3 : ArgOf (refTurn I w - refArg I w - π / 2 + (refArg I w + π / 2)) (deriv Θ w * (stubMap I w * Complex.I)) := by
      have e1 : refTurn I w - refArg I w - π / 2 + (refArg I w + π / 2) = refTurn I w := by ring
      have e2 : deriv Θ w * (stubMap I w * Complex.I) = deriv (stubMap I) w := by rw [h2]; ring
      rw [e1, e2]; exact a1
    have a3 : ArgOf (refArg I w + π / 2) (stubMap I w * Complex.I) := argOf_mul a2 ⟨Complex.I_ne_zero, by
      rw [Complex.norm_I, Complex.ofReal_one, one_mul]
      unfold cis; push_cast; rw [Complex.exp_pi_div_two_mul_I]⟩
    have hne : deriv Θ w ≠ 0 := (mul_ne_zero_iff.1 h3.1).1
    refine ⟨hne, mul_right_cancel₀ a3.1 ?_⟩
    have h4 := h3.2
    rw [norm_mul] at h4
    rw [h4]
    conv_rhs => rw [a3.2]
    have e3 : cis (refTurn I w - refArg I w - π / 2 + (refArg I w + π / 2)) =
        cis (refTurn I w - refArg I w - π / 2) * cis (refArg I w + π / 2) := by
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e3]; push_cast
    show _ = (‖deriv Θ w‖ : ℂ) * cis (refTurn I w - refArg I w - π / 2) * _
    ring
  · have h := S.per w (Ioo_subset_Ico_self hw)
    have e1 : w + full = w + 2 * π * Complex.I := by unfold full; push_cast; ring
    rw [e1, h]; ring
  · obtain ⟨δ, hδ, h⟩ := collar_uniform hm (u := fun w => refTurn I w - refArg I w - π)
      (collar_periodic (m := I.modulus) (u := fun w => refTurn I w - refArg I w - π) fun w hw => by
        show refTurn I _ - refArg I _ - π = _
        rw [hbp w hw, hap w hw]; ring)
      (fun y => by simpa using (hbπ y).sub_const π) 1 one_pos
    set c : ℝ := min δ I.modulus / 2 with hc
    have hc0 : 0 < min δ I.modulus := lt_min hδ hm
    have hcs : (c : ℂ) ∈ N79_2.strip I.modulus := by
      show ((c : ℝ) : ℂ).re ∈ Ioo 0 I.modulus
      rw [Complex.ofReal_re]
      exact ⟨by positivity, by have := min_le_right δ I.modulus; linarith⟩
    refine ⟨c, hcs, fun v _ => ?_⟩
    have h2 := h _ (strip_full hcs v) (by
      have : ((c : ℂ) + v * full).re = c := by simp [full]
      rw [this]; have := min_le_left δ I.modulus; linarith)
    show |refTurn I (↑c + ↑v * full) - refArg I (↑c + ↑v * full) - π / 2 - π / 2| < 1
    rwa [show refTurn I (↑c + ↑v * full) - refArg I (↑c + ↑v * full) - π / 2 - π / 2 =
      refTurn I (↑c + ↑v * full) - refArg I (↑c + ↑v * full) - π by ring]

/-- The lifted disk chart is injective. -/
theorem zeta_inj (hI : I.marked) : InjOn I.diskLift (N79_2.strip I.modulus) := by
  have hm := hI.2.2.2.1
  obtain ⟨⟨hζd, hζe, -⟩, hζp, -, hτl, -, -, hτp⟩ := cut_lift hI
  intro w hw w' hw' h
  have h1 : I.diskLog w = I.diskLog w' := by rw [← hζe w hw, ← hζe w' hw', h]
  have hD : ∀ w ∈ N79_2.strip I.modulus, I.diskLog w = outChart I.outer (phys I w) := fun w hw => by
    show localCoord _ (value (I.logPoint w)) = _
    rw [← (phys_props hI).2.1 w hw]; rfl
  rw [hD w hw, hD w' hw'] at h1
  have hmem : ∀ w ∈ N79_2.strip I.modulus, phys I w ∈ points I.window := fun w hw => by
    rw [← (phys_props hI).2.2]; exact ⟨w, hw, rfl⟩
  obtain ⟨j, hj⟩ := (log_props hI).2 w hw w' hw' ((chart_out hI).inj (hmem w hw) (hmem w' hw') h1)
  have h2 : I.diskLift w' = I.diskLift w + (j * (2 * π) : ℝ) * Complex.I := by
    have hq := collar_periodic (m := I.modulus) (u := fun w => (I.diskLift w).im - w.im) (fun w hw => by
      rw [hζp w hw]; simp) j w hw
    have hq2 := collar_periodic (m := I.modulus) (u := fun w => (I.diskLift w).re) (fun w hw => by
      rw [hζp w hw]; simp) j w hw
    rw [hj]
    apply Complex.ext
    · simpa using hq2
    · simp at hq ⊢; linarith
  rw [← h] at h2
  have h3 : ((j * (2 * π) : ℝ) : ℂ) * Complex.I = 0 := by linear_combination -h2
  rw [hj, h3, add_zero]

/-- **The turning of the disk chart.** -/
theorem zeta_turn (hI : I.marked) : Turn (N79_2.strip I.modulus) I.diskLift I.diskTurn full full 0 := by
  have hm := hI.2.2.2.1
  obtain ⟨⟨hζd, hζe, -⟩, hζp, -, hτl, -, -, hτp⟩ := cut_lift hI
  have hper : ∀ w ∈ N79_2.strip I.modulus, I.diskLift (w + full) = I.diskLift w + full := fun w hw => hζp w hw
  have hinj := zeta_inj hI
  refine turn_of (strip_open _) (strip_conv _) (strip_ne hm) hζd hinj hτl.1 hτl.2 full_ne (fun w hw => strip_full1 hw) hper
    (argOf_one full_ne) ?_
  -- the outer edge
  have hre : ∀ w : ℂ, ((I.modulus : ℂ) - (starRingEnd ℂ) w).re = I.modulus - w.re := fun w => by simp
  have hrs : ∀ w ∈ N79_2.strip I.modulus, (I.modulus : ℂ) - (starRingEnd ℂ) w ∈ N79_2.strip I.modulus := fun w hw => by
    have h : w.re ∈ Ioo 0 I.modulus := hw
    show _ ∈ Ioo _ _
    rw [hre]; exact ⟨by linarith [h.2], by linarith [h.1]⟩
  obtain ⟨δ, hδ, h⟩ := collar_uniform hm (u := fun w => I.diskTurn ((I.modulus : ℂ) - (starRingEnd ℂ) w))
    (collar_periodic (m := I.modulus) (u := fun w => I.diskTurn ((I.modulus : ℂ) - (starRingEnd ℂ) w)) fun w hw => by
      have e1 : (I.modulus : ℂ) - (starRingEnd ℂ) (w + (2 * π : ℝ) * Complex.I) = (I.modulus : ℂ) - (starRingEnd ℂ) w + (2 * π : ℝ) * Complex.I := by
        rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
      show I.diskTurn _ = _
      rw [e1]; exact hτp _ (hrs w hw))
    (fun y => by
      refine (N79_1Cmn.Out.turn_edge hI y).comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hrs⟩)
      have h1 : Continuous fun w : ℂ => (I.modulus : ℂ) - (starRingEnd ℂ) w := continuous_const.sub Complex.continuous_conj
      have h2 := h1.tendsto ((y : ℂ) * Complex.I)
      have e1 : (I.modulus : ℂ) - (starRingEnd ℂ) ((y : ℂ) * Complex.I) = I.modulus + y * Complex.I := by
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [e1] at h2
      exact h2.mono_left nhdsWithin_le_nhds) 1 one_pos
  set c : ℝ := min δ I.modulus / 2 with hc
  have hc0 : 0 < min δ I.modulus := lt_min hδ hm
  have hcs : (c : ℂ) ∈ N79_2.strip I.modulus := by
    show ((c : ℝ) : ℂ).re ∈ Ioo 0 I.modulus
    rw [Complex.ofReal_re]
    exact ⟨by positivity, by have := min_le_right δ I.modulus; linarith⟩
  refine ⟨I.modulus - (starRingEnd ℂ) (c : ℂ), hrs _ hcs, fun v _ => ?_⟩
  have h2 := h _ (strip_full hcs v) (by
    have : ((c : ℂ) + v * full).re = c := by simp [full]
    rw [this]; have := min_le_left δ I.modulus; linarith)
  have e2 : (I.modulus : ℂ) - (starRingEnd ℂ) ((c : ℂ) + v * full) = I.modulus - (starRingEnd ℂ) (c : ℂ) + v * full := by
    unfold full
    rw [map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [sub_zero, ← e2]; exact h2

end IGBlueprint.Lib.N79_1CmnShi
