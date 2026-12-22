import IGBlueprint.Lib.N8_4FarMirror
import IGBlueprint.Lib.N7_4ZipConj
import IGBlueprint.Lib.N7_4RootMarks
import IGBlueprint.Lib.N2_8Transfer

/-!
Deterministic facts for the walking step of a right pass with a far mark: the reworded word, the
good set of traces, closeness of paths which leave a large disc together, joining a short tail,
and the marks swallowed by a far landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.CurveBorel

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem reword_farRight (a : Stage) (w : Word) (L c : ℝ) (t : ℝ≥0) :
    a.reword (farRight w L c) t =
      farRight (a.reword w t) (a.V .right w.right.length t - a.W t) c := by
  unfold Stage.reword farRight
  refine congrArg₂ Word.mk rfl (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  rw [List.getElem_ofFn]
  rcases Nat.lt_or_ge i w.right.length with hi | hi
  · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn]
    simp [Word.ρR, Drive.right, List.getElem_append_left hi]
  · have : i = w.right.length := by simp at h1; omega
    subst this
    rw [List.getElem_append_right (by simp)]
    simp [Word.ρR, Drive.right]

theorem ae_G8 {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) :
    ∀ᵐ a ∂stageLaw k w, a ∈ N2_8Transfer.G8 := by
  obtain ⟨e, X, hR, -, hmap⟩ := N2_6.isStageLaw_stageLaw hk.1 hw.1
  rw [← hmap]
  have hinj : ∀ᵐ ω ∂e.law, InjOn (X ω).η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ (X ω).life} := by
    rcases lt_or_eq_of_le hk.2 with hlt | heq
    · exact N2_8.ae_inj_of_runs hk.1 hlt hw.1 hR
    · subst heq
      exact N2_8Four.injAtFour w e X hR
  have hXm : Measurable X := hR.1
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
  refine (ae_map_iff hXm.aemeasurable N2_8Transfer.measurableSet_G8).2 ?_
  filter_upwards [hae, hinj, hE.2.2.2.2] with ω hω hi hp
  exact N2_8Transfer.mem_G8 hω.1 hω.2 hp.1 hi

theorem exists_sdist_pole {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → sdist pole (pt z) ≤ ε := by
  have h : Tendsto (fun z : ℂ => pt z) (Bornology.cobounded ℂ) (𝓝 pole) := by
    rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  have h2 := h (Metric.ball_mem_nhds pole (show 0 < 2 * ε / π by positivity))
  obtain ⟨R, -, hR⟩ := (Filter.hasBasis_cobounded_norm.mem_iff).1 (Filter.mem_map.1 h2)
  refine ⟨R, fun z hz => ?_⟩
  have h3 : dist (pt z) pole < 2 * ε / π := hR hz
  rw [dist_comm] at h3
  refine (CurveBorel.sdist_le_dist _ _).trans ?_
  have h4 := mul_le_mul_of_nonneg_left h3.le (show 0 ≤ π / 2 by positivity)
  rwa [show π / 2 * (2 * ε / π) = ε by field_simp] at h4

theorem dist_path_le {b c : Stage} (hb : b.generated) (hc : c.generated) {r : ℝ}
    (h : ∀ u : unitInterval, sdist (b.fromTime u) (c.fromTime u) ≤ r) :
    dist b.path c.path ≤ r := by
  have hgb := PathMeasurable.good_of_generated hb
  have hgc := PathMeasurable.good_of_generated hc
  rw [PathMeasurable.path_eq_raw hgb, PathMeasurable.path_eq_raw hgc, CurveBorel.dist_ofRaw]
  refine (CurveBorel.matchCost_le_mc _ _ (OrderIso.refl _)).trans
    (CurveBorel.mc_le _ _ _ fun u => ?_)
  rw [PathMeasurable.raw_apply, if_pos hgb, PathMeasurable.raw_apply, if_pos hgc]
  exact h u

/-- Two generated curves which agree until both have left the disc of radius `B`, the second one
ending at the pole or beyond `L`, are close. -/
theorem tendsto_path_of_cut {a : Stage} (ha : a.generated) (hal : a.life = ⊤) {c : ℕ → Stage}
    {B L : ℕ → ℝ} (hc : ∀ᶠ n in atTop, (c n).generated) (hB : Tendsto B atTop atTop)
    (hL : Tendsto L atTop atTop) (h : ∀ᶠ n in atTop, CutR (B n) (L n) a (c n)) :
    Tendsto (fun n => (c n).path) atTop (𝓝 a.path) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR⟩ := exists_sdist_pole (show 0 < ε / 3 by positivity)
  filter_upwards [hc, h, hB.eventually_ge_atTop R, hL.eventually_ge_atTop R,
    hL.eventually_ge_atTop 0] with n hgc hcut hBn hLn hL0
  obtain ⟨t, -, htc, he, hfar, hend⟩ := hcut
  refine lt_of_le_of_lt (dist_path_le hgc ha (r := 2 * ε / 3) fun u => ?_) (by linarith)
  have pole2 : ∀ x y : Sph, sdist pole x ≤ ε / 3 → sdist pole y ≤ ε / 3 →
      sdist x y ≤ 2 * ε / 3 := fun x y hx hy => by
    have h1 := CurveBorel.sdist_triangle x pole y
    rw [CurveBorel.sdist_comm x pole] at h1
    linarith
  by_cases hu : (u : ℝ) < 1
  · have hfa : a.fromTime u = pt (a.η ((u : ℝ) / (1 - u)).toNNReal) := if_pos hu
    have hfc : (c n).fromTime u = pt ((c n).η ((u : ℝ) / (1 - u)).toNNReal) := if_pos hu
    rw [hfa, hfc]
    rcases le_or_gt ((u : ℝ) / (1 - u)).toNNReal t with hs | hs
    · rw [(he _ hs).1, CurveBorel.sdist_self]
      positivity
    · obtain ⟨h1, h2⟩ := hfar _ hs.le
      exact pole2 _ _ (hR _ (hBn.trans h2.le)) (hR _ (hBn.trans h1.le))
  · have hfa : a.fromTime u = pole := by
      rw [show a.fromTime u = a.endPoint from if_neg hu]
      exact if_pos hal
    have hfc : (c n).fromTime u = (c n).endPoint := if_neg hu
    rw [hfa, hfc]
    refine pole2 _ _ ?_ (by rw [CurveBorel.sdist_self]; positivity)
    by_cases hcl : (c n).life = ⊤
    · rw [show (c n).endPoint = pole from if_pos hcl, CurveBorel.sdist_self]
      positivity
    · obtain ⟨x, hx, hxe⟩ := hend (lt_top_iff_ne_top.2 hcl)
      rw [hxe]
      refine hR _ ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hL0.trans hx)]
      exact hLn.trans hx

theorem join_const_finish (X : Curve) : X.join (Curve.const X.finish) = X := by
  let ψ : ℝ → ℝ := fun t => min (2 * t) 1
  have hψc : ContinuousOn ψ unitInterval :=
    ((continuous_const.mul continuous_id).min continuous_const).continuousOn
  have hψm : MonotoneOn ψ unitInterval := fun x _ y _ hxy =>
    min_le_min (by linarith) le_rfl
  have hψmap : ∀ x ∈ unitInterval, ψ x ∈ unitInterval := fun x hx =>
    ⟨le_min (by linarith [hx.1]) zero_le_one, min_le_right _ _⟩
  have heq : X.join (Curve.const X.finish) = Curve.ofFun (X.run ∘ ψ) := by
    unfold Curve.join
    refine N5_2.ofFun_congr fun t ht => ?_
    dsimp only [Function.comp_apply, ψ, N1_1J.joinF]
    split_ifs with h
    · rw [min_eq_left (by linarith)]
    · rw [min_eq_right (by linarith), N7_3Base.curve_const_run]
      rfl
  rw [heq, N5_2.ofFun_comp (N1_2.continuousOn_run X) hψmap hψc hψm (by simp [ψ])
    (by norm_num [ψ])]
  exact N1_2.ofFun_run (N4_3Rep.hasRep X)

theorem dist_const_le (z : Sph) (y : Curve) {r : ℝ} (h : ∀ p ∈ y.trace, sdist z p ≤ r) :
    dist (Curve.const z) y ≤ r := by
  have hc : Curve.const z = Curve.ofRaw (ContinuousMap.const _ z) := by
    unfold Curve.const Curve.ofFun
    congr 1
    refine ContinuousMap.ext fun u => ?_
    exact (Classical.epsilon_spec (p := fun p : RawCurve => ∀ u : unitInterval, p u = z)
      ⟨ContinuousMap.const _ z, fun _ => rfl⟩) u
  obtain ⟨q, rfl⟩ := CurveBorel.ofRaw_surjective y
  rw [hc, CurveBorel.dist_ofRaw]
  refine (CurveBorel.matchCost_le_mc _ _ (OrderIso.refl _)).trans
    (CurveBorel.mc_le _ _ _ fun u => ?_)
  exact h _ (by rw [N19_2.trace_ofRaw]; exact ⟨u, rfl⟩)

/-- Joining a tail which stays near the endpoint of the limit changes nothing in the limit. -/
theorem tendsto_join_tail {x y : ℕ → Curve} {X : Curve} (hx : Tendsto x atTop (𝓝 X))
    (hxy : ∀ᶠ n in atTop, (x n).finish = (y n).start)
    (hy : ∀ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ (y n).trace, sdist X.finish p ≤ ε) :
    Tendsto (fun n => (x n).join (y n)) atTop (𝓝 X) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hx ε hε, hy (ε / 2) (by positivity), hxy] with n h1 h2 h0
  have h3 : dist (Curve.const X.finish) (y n) ≤ ε / 2 := dist_const_le _ _ h2
  have h4 := CurveMeas.dist_join_le (a := x n) (b := y n) (a' := X)
    (b' := Curve.const X.finish) h0
    (N4_3Rep.start_ofFun (f := fun _ => X.finish) continuousOn_const).symm
  rw [join_const_finish] at h4
  refine h4.trans_lt (max_lt h1 ?_)
  rw [dist_comm]
  linarith

/-- Every mark between the origin and a far landing point is swallowed. -/
theorem rightImg_eq_of_land {a : Stage} {T : ℝ≥0} (h : N7_4.ZipConj.RecStage a Side.right T)
    {x : ℝ} (hx : x ≤ N7_4.ZipConj.land a T) :
    MartChar.RealFlow.rightImg a.toDrive.realDriver x T = a.W T := by
  have hw : Continuous a.toDrive.realDriver := h.cont.comp continuous_real_toNNReal
  have hw0 : a.toDrive.realDriver 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]
    exact h.zero
  have hT : a.toDrive.realDriver (T : ℝ) = a.W T := by
    show a.W (T : ℝ).toNNReal = a.W T
    rw [Real.toNNReal_coe]
  rw [← hT]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (MartChar.RealFlow.le_rightImg hw x T.coe_nonneg)
  obtain ⟨y, -, hly, -, -, u, hu, huT⟩ := h.ray (x := ε)
    (show 0 < Side.right.sign * ε by simpa [Side.sign] using hε)
  have hly' : N7_4.ZipConj.land a T < y := by
    have := hly
    simpa [Side.sign] using this
  rcases Restart.FCAux79.isForwardSol_real_cases hw hw0 T.coe_nonneg hu with
    ⟨-, hA, he⟩ | ⟨hy0, -, -⟩
  · rw [huT] at he
    have he' := Complex.ofReal_injective he
    refine (MartChar.RealFlow.rightImg_le_gImg hw T.coe_nonneg (hx.trans_lt hly') hA).trans ?_
    linarith
  · exfalso
    have h0 : 0 < Side.right.sign * N7_4.ZipConj.land a T := h.land_mem
    have h1 : 0 < N7_4.ZipConj.land a T := by simpa [Side.sign] using h0
    linarith

end IGBlueprint.Lib.N8_4
