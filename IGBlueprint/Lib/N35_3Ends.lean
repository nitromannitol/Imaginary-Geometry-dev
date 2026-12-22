import IGBlueprint.S35TargetsData
import IGBlueprint.Lib.N35_3MenuDefs
import IGBlueprint.Lib.N35_3Transfer
import IGBlueprint.Lib.N35_3PolePush
import IGBlueprint.Lib.N35_2FusionGiven
import IGBlueprint.Lib.N59_2CoverNeighborhood
import IGBlueprint.Lib.N27_1CapTrap
import IGBlueprint.Lib.N27_1MapBack
import IGBlueprint.Lib.N34_3_ChordClear
import IGBlueprint.Lib.N6_3Keep
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N4_5ZT
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N2_9
import IGBlueprint.Lib.N6_4Pow
import IGBlueprint.Lib.N7_3Base
import IGBlueprint.Lib.N5_2

/-!
# Node 35.3: start, end and range of every target branch

* `radial_path_ends`: a radial path starts at its first tip, ends at zero and stays in the disk.
* `graph_ends`: the chordal graph starts at zero, ends at the pole and stays in the half-plane.
* `branch_ends`: almost surely every branch starts at zero, ends at its target and stays in the
  closed half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N35_3

/-- Start, end and range of a branch to `y`. -/
def Ends (c : Curve) (y : Sph) := c.start = pt 0 ∧ c.finish = y ∧ c.trace ⊆ closure half

theorem finish_ofFun' {g : ℝ → Sph} (hg : ContinuousOn g unitInterval) :
    (Curve.ofFun g).finish = g 1 := by
  show (Curve.ofRaw _).finish = g 1
  rw [N4_3Rep.finish_ofRaw]
  exact N1_2.ofFun_spec hg 1

theorem radial_path_rep {r : Radial} (hl : r.life = ⊤) (hv : r.valid)
    (ht : Tendsto r.tip atTop (𝓝 0)) :
    ∃ g : ℝ → Sph, r.path = Curve.ofFun g ∧ ContinuousOn g unitInterval ∧
      g 0 = pt (r.tip 0) ∧ g 1 = pt 0 ∧ ∀ u, g u ∈ pt '' Metric.closedBall (0 : ℂ) 1 := by
  have hc : Continuous r.tip := by
    rw [← continuousOn_univ]
    exact hv.1.mono fun t _ => by rw [mem_setOf_eq, hl]; exact ENNReal.coe_lt_top
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases hu.2.lt_or_eq with h1 | rfl
    · refine ContinuousAt.continuousWithinAt ?_
      have h2 : ContinuousAt (fun u : ℝ => pt (r.tip (u/(1-u)).toNNReal)) u := by
        have h3 : ContinuousAt (fun u : ℝ => u/(1-u)) u :=
          continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_pos.2 h1).ne'
        exact (OnePoint.continuous_coe.comp
          (hc.comp continuous_real_toNNReal)).continuousAt.comp h3
      refine h2.congr ?_
      filter_upwards [Iio_mem_nhds h1] with x hx
      exact (if_pos hx).symm
    · show Tendsto _ _ (𝓝 (if (1 : ℝ) < 1 then pt (r.tip ((1 : ℝ)/(1-1)).toNNReal) else pt 0))
      rw [if_neg (lt_irrefl (1 : ℝ))]
      refine Tendsto.if ?_ tendsto_const_nhds
      have h4 : Tendsto (fun u : ℝ => u/(1-u)) (𝓝[<] 1) atTop := by
        have h5 : Tendsto (fun u : ℝ => 1-u) (𝓝[<] 1) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have h6 : Tendsto (fun u : ℝ => 1-u) (𝓝 1) (𝓝 (1-1)) :=
              (continuous_const.sub continuous_id).tendsto 1
            rw [sub_self] at h6
            exact h6.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with x hx
            exact sub_pos.2 (mem_Iio.1 hx)
        have h7 : Tendsto (fun u : ℝ => u) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
        exact h7.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp h5)
      have h8 : Tendsto (fun u : ℝ => pt (r.tip (u/(1-u)).toNNReal)) (𝓝[<] 1) (𝓝 (pt 0)) :=
        (OnePoint.continuous_coe.tendsto (0 : ℂ)).comp
          (ht.comp (tendsto_real_toNNReal_atTop.comp h4))
      refine h8.mono_left ?_
      rw [nhdsWithin, nhdsWithin, inf_assoc]
      exact inf_le_inf_left _ inf_le_right
  · simp
  · simp
  · intro u
    have hz : pt (0 : ℂ) ∈ pt '' Metric.closedBall (0 : ℂ) 1 :=
      ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
    show ite _ _ _ ∈ _
    split_ifs
    · exact ⟨_, mem_closedBall_zero_iff.2 (N27_1.MapBack.tip_norm_le_one hv hl _), rfl⟩
    · exact hz

theorem radial_path_ends {r : Radial} (hl : r.life = ⊤) (hv : r.valid)
    (ht : Tendsto r.tip atTop (𝓝 0)) :
    r.path.start = pt (r.tip 0) ∧ r.path.finish = pt 0 ∧
      r.path.trace ⊆ pt '' Metric.closedBall (0 : ℂ) 1 := by
  obtain ⟨g, e, hg, h0, h1, hb⟩ := radial_path_rep hl hv ht
  rw [e]
  refine ⟨(N4_3Rep.start_ofFun hg).trans h0, (finish_ofFun' hg).trans h1, ?_⟩
  rw [N5_2.trace_ofFun hg]
  rintro _ ⟨u, -, rfl⟩
  exact hb u

theorem diskToHalf_pt (u z : ℂ) :
    diskToHalf u (pt z) = if z = 1 then pole else pt ((u-z*star u)/(1-z)) := rfl

theorem diskToHalf_closed {u : ℂ} (hu : u ∈ H) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    diskToHalf u (pt z) ∈ closure half := by
  rw [diskToHalf_pt]
  split_ifs with h
  · exact N1_1.pole_mem_closure_half
  · refine N14_1.mem_closure_half_of_im ?_
    have hn : 0 < Complex.normSq (1-z) := Complex.normSq_pos.2 (sub_ne_zero.2 (Ne.symm h))
    have hs : z.re^2+z.im^2 ≤ 1 := by
      have h1 : Complex.normSq z ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]; exact pow_le_one₀ (norm_nonneg _) hz
      rw [Complex.normSq_apply] at h1
      nlinarith
    have e : ((u-z*star u)/(1-z)).im = u.im*(1-(z.re^2+z.im^2))/Complex.normSq (1-z) := by
      rw [Complex.div_im, ← sub_div]
      congr 1
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
        Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [e]
    exact div_nonneg (mul_nonneg (le_of_lt hu) (by linarith)) hn.le

theorem cis_twice_arg (u : ℂ) : cis (2*u.arg) * star u = u := by
  have h := Complex.norm_mul_exp_arg_mul_I u
  have h2 : star u = (‖u‖ : ℂ) * Complex.exp (-(u.arg * Complex.I)) := by
    conv_lhs => rw [← h]
    rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [h2, mul_left_comm]
  unfold cis
  rw [← Complex.exp_add]
  conv_rhs => rw [← h]
  congr 2
  push_cast
  ring

theorem diskToHalf_start {u : ℂ} (hu : u ∈ H) : diskToHalf u (pt (cis (2*u.arg))) = pt 0 := by
  have h := cis_twice_arg u
  rw [diskToHalf_pt, if_neg, h, sub_self, zero_div]
  intro h1
  rw [h1, one_mul] at h
  have h2 : -u.im = u.im := congrArg Complex.im h
  have h3 : 0 < u.im := hu
  linarith

theorem ends_map {c : Curve} {g : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hg : ContinuousOn g K) (hc : c.trace ⊆ K) :
    (c.map g).start = g c.start ∧ (c.map g).finish = g c.finish ∧ (c.map g).trace = g '' c.trace :=
  ⟨N7_3Base.curve_start_map hK hg hc, N7_3Base.curve_finish_map hK hg hc,
    N7_3Base.curve_trace_map hK hg hc⟩

theorem interior_ends (K : ℝ) (hK : 0 < K) (w : Word) (u : ℂ) (hu : u ∈ H)
    (hi : interiorGraph K w u) :
    ∀ᵐ h ∂w.field K, Ends (interiorTarget K w u h) (pt u) := by
  obtain ⟨ha, -, -, -, hlaw, hr⟩ := hi
  have h1 : ∀ᵐ r ∂radial K (0/Real.sqrt K) (w.circular K u), r.W 0 = (w.circular K u).w :=
    N35_2.initial_angle_ae hK ha
  rw [← diskK_fst K hK _ ha (w.diskConstant K u), ← hlaw.2] at h1
  have h2 := ae_of_ae_map hlaw.1 (ae_of_ae_map measurable_fst.aemeasurable h1)
  filter_upwards [hr, h2] with h hh hW
  obtain ⟨hl, hv, ht⟩ := hh
  obtain ⟨h3, h4, h5⟩ := radial_path_ends hl hv ht
  obtain ⟨e1, e2, e3⟩ := ends_map (g := diskToHalf u) isCompact_univ
    (N59_2.diskToHalf_continuous hu).continuousOn (subset_univ (radialTarget K w u h).path.trace)
  refine ⟨?_, ?_, ?_⟩
  · refine e1.trans ?_
    rw [h3, N27_1.CapTrap.tip_zero hv hl]
    have h6 : (radialTarget K w u h).W 0 = 2*u.arg := by
      refine hW.trans ?_
      show 2*(u-((0 : ℝ) : ℂ)).arg = 2*u.arg
      rw [Complex.ofReal_zero, sub_zero]
    rw [h6]
    exact diskToHalf_start hu
  · refine e2.trans ?_
    rw [h4, diskToHalf_pt, if_neg zero_ne_one, zero_mul, sub_zero, sub_zero, div_one]
  · refine e3.subset.trans ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := h5 hx
    exact diskToHalf_closed hu (mem_closedBall_zero_iff.1 hz)

theorem graph_ends (K : ℝ) (hK : 0 < K) (a : Word) (ha : a.legal)
    (hG : FieldGraph K a (graphPath K a)) :
    ∀ᵐ g ∂a.field K, Ends (graphPath K a g) pole := by
  haveI : BorelSpace Sph := ⟨rfl⟩
  have hS : MeasurableSet {c : Curve | Ends c pole} :=
    (N1_1.measurable_run 0 (measurableSet_singleton (pt 0))).inter
      ((N1_1.measurable_run 1 (measurableSet_singleton pole)).inter
        (N17_2Chart.isClosed_traceIn (isClosed_closure (s := half))).measurableSet)
  have h1 : ∀ᵐ c ∂chordal K a, Ends c pole := by
    filter_upwards [N4_3Start.ae_start hK ha.1 (PathMeasurable.aemeasurable_path hK ha.1),
      N6_3.ae_finish_legal hK ha, N3_2.ae_trace hK ha.1] with c h2 h3 h4
    exact ⟨h2, h3, h4⟩
  rw [← N4_5ZT.paired_fst hK ha.1] at h1
  have h5 := ae_of_ae_map measurable_fst.aemeasurable h1
  rw [← N4_1.paired_snd' hK ha.1]
  refine (ae_map_iff (p := fun g => Ends (graphPath K a g) pole) measurable_snd.aemeasurable
    (hG.1 hS)).2 ?_
  filter_upwards [h5, hG.2] with p hp hq
  rw [hq]
  exact hp

theorem targetMap_pt (e : ℝ) (z : ℂ) :
    targetMap e (pt z) = if z = -e then pole else pt (e*z/(e+z)) := rfl

theorem targetMap_closed (e : ℝ) : MapsTo (targetMap e) (closure half) (closure half) := by
  intro x hx
  induction x using OnePoint.rec with
  | infty => exact N2_9.realPt_mem_closure_half e
  | coe z =>
    have hz : 0 ≤ z.im := N1_1.mem_closure_half hx
    change targetMap e (pt z) ∈ closure half
    rw [targetMap_pt]
    split_ifs with h
    · exact N1_1.pole_mem_closure_half
    · refine N14_1.mem_closure_half_of_im ?_
      have e1 : ((e : ℂ)*z/(e+z)).im = e^2*z.im/Complex.normSq (e+z) := by
        rw [Complex.div_im, ← sub_div]
        congr 1
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [e1]
      exact div_nonneg (mul_nonneg (sq_nonneg _) hz) (Complex.normSq_nonneg _)

theorem boundary_ends (K : ℝ) (hK : 0 < K) (w : Word) (e : ℝ) (he : e ≠ 0)
    (hb : boundaryGraph K w e) :
    ∀ᵐ h ∂w.field K, Ends (boundaryTarget K w e h) (realPt e) := by
  obtain ⟨ha, hG, hlaw⟩ := hb
  have h1 := graph_ends K hK _ ha hG
  rw [← N4_1.paired_snd' hK ha.1, ← hlaw.2] at h1
  have h2 := ae_of_ae_map hlaw.1 (ae_of_ae_map measurable_snd.aemeasurable h1)
  filter_upwards [h2] with h hh
  obtain ⟨h3, h4, h5⟩ := hh
  obtain ⟨e1, e2, e3⟩ := ends_map (g := targetMap e) isClosed_closure.isCompact
    (continuous_targetMap he).continuousOn h5
  refine ⟨?_, ?_, ?_⟩
  · refine e1.trans ?_
    change targetMap e (Curve.start (graphPath K (w.retarget K e) (targetField K e h))) = _
    rw [show Curve.start (graphPath K (w.retarget K e) (targetField K e h)) = pt 0 from h3,
      targetMap_pt, if_neg, mul_zero, zero_div]
    intro h6
    exact he (Complex.ofReal_eq_zero.1 (neg_eq_zero.1 h6.symm))
  · refine e2.trans ?_
    change targetMap e (Curve.finish (graphPath K (w.retarget K e) (targetField K e h))) = _
    rw [show Curve.finish (graphPath K (w.retarget K e) (targetField K e h)) = pole from h4]
    rfl
  · refine e3.subset.trans ?_
    rintro _ ⟨x, hx, rfl⟩
    exact targetMap_closed e (h5 hx)

theorem branch_ends (K : ℝ) (hK : 0 < K) (w : Word) (hw : w.legal)
    (hg : FieldGraph K w (graphPath K w))
    (hi : ∀ u ∈ H, interiorGraph K w u)
    (hb : ∀ e, e ≠ 0 → boundaryGraph K w e) (y : Sph) (hy : y ∈ closure half) :
    ∀ᵐ h ∂w.field K, Ends (targetBranch K w y h) y := by
  by_cases h0 : y = pt 0
  · refine Eventually.of_forall fun h => ?_
    have e : targetBranch K w y h = Curve.const (pt 0) := if_pos h0
    rw [e, h0]
    refine ⟨N7_3Base.curve_const_run _ _, N7_3Base.curve_const_run _ _, ?_⟩
    rw [N7_3Base.curve_trace_const, singleton_subset_iff, ← h0]
    exact hy
  by_cases h1 : y = pole
  · have e : targetBranch K w y = graphPath K w := by
      funext h
      exact (if_neg h0).trans (if_pos h1)
    rw [e, h1]
    exact graph_ends K hK w hw hg
  by_cases h2 : y ∈ half
  · obtain ⟨u, hu, rfl⟩ := h2
    have e : targetBranch K w (pt u) = interiorTarget K w u := by
      funext h
      exact (if_neg h0).trans ((if_neg h1).trans (if_pos ⟨u, hu, rfl⟩))
    rw [e]
    exact interior_ends K hK w u hu (hi u hu)
  · obtain ⟨x, rfl⟩ := N34_3.real_of_mem_closure_half hy h1 h2
    have e : targetBranch K w (realPt x) = boundaryTarget K w x := by
      funext h
      exact (if_neg h0).trans ((if_neg h1).trans (if_neg h2))
    rw [e]
    refine boundary_ends K hK w x (fun hx => h0 ?_) (hb x fun hx => h0 ?_) <;>
      rw [hx] <;> exact congrArg pt Complex.ofReal_zero

end IGBlueprint.Lib.N35_3
