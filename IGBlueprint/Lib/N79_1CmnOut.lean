import IGBlueprint.Lib.N79_1CmnOutLim
import IGBlueprint.Lib.N79_1CmnTst

/-!
# Node 79.1, `CutMean`: the part `OuterEdge`

Two marked cuts with the same outer lines have physical means with the same boundary value at each disk angle outside a countable set
(`Out.read_lim`), and both are bounded near each disk angle (`Out.read_bdd`). `Out.local_zero`: a harmonic function of the window with limit 0 at
all but countably many angles of the circle, and bounded there, has limit 0 at each angle. `Out.edge_of_spots`: then it does so uniformly.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric IGBlueprint IGBlueprint.AnnularCut
open scoped Real

namespace IGBlueprint.Lib.N79_1Cmn

namespace Out

variable {W : Window} {d : ℂ → ℂ}

theorem local_zero (hc : Chart W d) {v : ℂ → ℝ} (hv : Harmonic (points W) v) {θ C : ℝ} (hC : ∀ᶠ z in spot W d θ, |v z| ≤ C)
    {E : Set ℝ} (hE : E.Countable) (hl : ∀ t ∉ E, Tendsto v (spot W d t) (𝓝 0)) : Tendsto v (spot W d θ) (𝓝 0) := by
  obtain ⟨r, hr0, hr1, hr⟩ := hc.ring
  set q : ℂ → ℂ := fun u => Complex.exp (θ * Complex.I - u) with hq
  have hqd : Differentiable ℂ q := ((differentiable_const _).sub differentiable_id).cexp
  have hq0 : q 0 = cis θ := by simp only [hq, sub_zero]; rfl
  have hqn (u : ℂ) : ‖q u‖ = Real.exp (-u.re) := by simp only [hq, Complex.norm_exp]; simp
  -- a neighbourhood of `0` whose right half is in the image of the chart, with the bound
  obtain ⟨N, hN, hNC⟩ : ∃ N ∈ 𝓝 (cis θ), ∀ z ∈ points W, d z ∈ N → |v z| ≤ C := by
    obtain ⟨N, hN, h⟩ := mem_comap.1 (mem_inf_principal.1 hC)
    exact ⟨N, hN, fun z hz hzN => h (show z ∈ d ⁻¹' N from hzN) hz⟩
  have hev : ∀ᶠ u in 𝓝 (0 : ℂ), q u ∈ N ∧ r < ‖q u‖ := by
    have h1 : Tendsto q (𝓝 0) (𝓝 (cis θ)) := hq0 ▸ hqd.continuous.tendsto 0
    have h2 := h1.norm
    rw [norm_cis] at h2
    exact (h1.eventually_mem hN).and (h2.eventually_const_lt hr1)
  obtain ⟨s, hs, hsN⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hmem {u : ℂ} (h0 : 0 < u.re) (hu : ‖u‖ < s) : q u ∈ d '' points W :=
    hr ⟨(hsN u (mem_ball_zero_iff.2 hu)).2, by rw [hqn, Real.exp_lt_one_iff]; linarith⟩
  set w : ℂ → ℝ := fun u => v (back W d (q u)) with hw
  have hwh : InnerProductSpace.HarmonicOnNhd w {u | 0 < u.re ∧ ‖u‖ < s} := fun u hu => by
    have h1 := hmem hu.1 hu.2
    have h2 : AnalyticAt ℂ (back W d) (q u) := (back_diff hc.diff hc.inj).analyticAt ((isOpen_img hc.diff hc.inj).mem_nhds h1)
    exact QLines.harmonicAt_comp_of_analyticAt W.isOpen hv (AnalyticAt.comp h2 (hqd.analyticAt u)) (back_mem h1)
  have hwC : ∀ u : ℂ, 0 < u.re → ‖u‖ < s → |w u| ≤ C := fun u h0 hu =>
    hNC _ (back_mem (hmem h0 hu)) (by rw [chart_back (hmem h0 hu)]; exact (hsN u (mem_ball_zero_iff.2 hu)).1)
  have hE' : ((fun y => θ - y) ⁻¹' E).Countable := hE.preimage sub_right_injective
  have hlim : ∀ y ∉ (fun y => θ - y) ⁻¹' E, |y| < s → Tendsto (fun x : ℝ => w (x + y * Complex.I)) (𝓝[>] 0) (𝓝 0) := by
    intro y hy hys
    have h1 : Tendsto (fun x : ℝ => (x : ℂ) + y * Complex.I) (𝓝[>] 0) (𝓝 ((y : ℂ) * Complex.I)) := by
      have h : Tendsto (fun x : ℝ => (x : ℂ) + y * Complex.I) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) + y * Complex.I)) :=
        (Complex.continuous_ofReal.add (continuous_const (y := (y : ℂ) * Complex.I))).tendsto 0
      rw [Complex.ofReal_zero, zero_add] at h
      exact h.mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ x : ℝ in 𝓝[>] 0, q (x + y * Complex.I) ∈ d '' points W := by
      have h3 := h1.norm
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h3
      filter_upwards [h3.eventually_lt_const hys, self_mem_nhdsWithin] with x hx hx0
      exact hmem (by simpa using hx0) hx
    have h3 : q ((y : ℂ) * Complex.I) = cis (θ - y) := by
      simp only [hq]; unfold cis; congr 1; push_cast; ring
    refine (hl _ hy).comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 (h2.mono fun x hx => back_mem hx)⟩)
    have h4 := (hqd.continuous.tendsto _).comp h1
    rw [h3] at h4
    exact h4.congr' (h2.mono fun x hx => (chart_back hx).symm)
  have h0 := N79_2.tendsto_zero_of_horizontal hs hwh hwC hE' hlim
  -- back to the points of the window
  set u : ℂ → ℂ := fun z => -Complex.log (d z * Complex.exp (-(θ * Complex.I))) with hu
  have hd : Tendsto d (spot W d θ) (𝓝 (cis θ)) := tendsto_comap.mono_left inf_le_left
  have hprod : cis θ * Complex.exp (-(θ * Complex.I)) = 1 := by
    unfold cis; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h1 : Tendsto (fun z => d z * Complex.exp (-(θ * Complex.I))) (spot W d θ) (𝓝 1) := hprod ▸ hd.mul_const _
  have hu0 : Tendsto u (spot W d θ) (𝓝 0) := by
    have h := (h1.clog Complex.one_mem_slitPlane).neg
    rwa [Complex.log_one, neg_zero] at h
  have hne : ∀ᶠ z in spot W d θ, d z * Complex.exp (-(θ * Complex.I)) ≠ 0 := h1.eventually_ne one_ne_zero
  have hW : ∀ᶠ z in spot W d θ, z ∈ points W := (inf_le_right : spot W d θ ≤ _) (mem_principal_self _)
  have hur : ∀ᶠ z in spot W d θ, u z ∈ {u : ℂ | 0 < u.re} := by
    filter_upwards [hne, hW] with z hz hzW
    have h2 : ‖d z * Complex.exp (-(θ * Complex.I))‖ = ‖d z‖ := by
      rw [norm_mul, Complex.norm_exp]; simp
    show 0 < (-Complex.log (d z * Complex.exp (-(θ * Complex.I)))).re
    rw [Complex.neg_re, Complex.log_re, h2, Left.neg_pos_iff]
    exact Real.log_neg (h2 ▸ norm_pos_iff.2 hz) (mem_ball_zero_iff.1 (hc.maps hzW))
  refine (h0.comp (tendsto_nhdsWithin_iff.2 ⟨hu0, hur⟩)).congr' ?_
  filter_upwards [hne, hW] with z hz hzW
  have h2 : q (u z) = d z := by
    simp only [hq, hu, sub_neg_eq_add]
    rw [Complex.exp_add, Complex.exp_log hz, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  simp only [Function.comp_apply, hw, h2, back_chart hc.inj hzW]

theorem edge_of_spots (hc : Chart W d) {v : ℂ → ℝ} (h : ∀ θ : ℝ, Tendsto v (spot W d θ) (𝓝 0)) : EdgeZero W d v := by
  intro ε hε
  have h1 : {z | |v z| < ε} ∈ comap (fun z => ‖d z‖) (𝓝 1) ⊓ 𝓟 (points W) := by
    refine mem_iff_ultrafilter.2 fun U hU => ?_
    have hUW : points W ∈ U := le_principal_iff.1 (hU.trans inf_le_right)
    have hUn : Tendsto (fun z => ‖d z‖) U (𝓝 1) := tendsto_iff_comap.2 (hU.trans inf_le_left)
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds' (U.map d)
      (Ultrafilter.mem_map.2 (mem_of_superset hUW fun z hz => ball_subset_closedBall (hc.maps hz)))
    have hx' : Tendsto d U (𝓝 x) := hx
    have hx1 : ‖x‖ = 1 := tendsto_nhds_unique hx'.norm hUn
    have hxc : x = cis x.arg := by
      have h2 := Complex.norm_mul_exp_arg_mul_I x
      rw [hx1, Complex.ofReal_one, one_mul] at h2
      exact h2.symm
    rw [hxc] at hx'
    have h2 := ((h x.arg).mono_left (le_inf (tendsto_iff_comap.1 hx') (le_principal_iff.2 hUW))).abs
    rw [abs_zero] at h2
    exact h2.eventually_lt_const hε
  obtain ⟨N, hN, hNe⟩ := mem_comap.1 (mem_inf_principal.1 h1)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨1 - δ, by linarith, fun z hz hρ => ?_⟩
  have h2 : ‖d z‖ < 1 := mem_ball_zero_iff.1 (hc.maps hz)
  refine hNe (show ‖d z‖ ∈ N from hb ?_) hz
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

end Out

open Out in
/-- **Part 5 of `CutMean`.** Two marked cuts with the same outer lines have the same boundary values at the outer edge. -/
theorem outerEdge (p : PairParameters) : OuterEdge p := by
  intro I J hI hJ hO hW
  have hc := chart_out hJ
  have hsub : points J.window ⊆ points I.window := hW
  have hle (θ : ℝ) : spot J.window (outChart J.outer) θ ≤ spot I.window (outChart I.outer) θ := by
    unfold spot; rw [hO]; exact inf_le_inf_left _ (principal_mono.2 hsub)
  have hv : Harmonic (points J.window) fun z => I.physicalMean p z - J.physicalMean p z := fun z hz =>
    (QLines.physicalMean_harmonic p hI z (hsub hz)).sub (QLines.physicalMean_harmonic p hJ z hz)
  refine edge_of_spots hc fun θ => ?_
  obtain ⟨C, hC⟩ := read_bdd p hI θ
  obtain ⟨C', hC'⟩ := read_bdd p hJ θ
  refine local_zero hc hv (C := C + C') ?_ ((bad_countable I).union (bad_countable J)) fun t ht => ?_
  · filter_upwards [hle θ hC, hC'] with z h1 h2 using (abs_sub _ _).trans (add_le_add h1 h2)
  · have h1 := (read_lim p hI fun h => ht (Or.inl h)).mono_left (hle t)
    have h2 := read_lim p hJ fun h => ht (Or.inr h)
    have h3 := h1.sub h2
    rwa [hO, sub_self, ← hO] at h3

end IGBlueprint.Lib.N79_1Cmn
