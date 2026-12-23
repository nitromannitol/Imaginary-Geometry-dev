import IGBlueprint.Lib.N44_2FinCut
import IGBlueprint.Lib.N29_8FinLog
import IGBlueprint.Lib.N59_2FinCurve
import IGBlueprint.Lib.ChordLaunchSeparation
import IGBlueprint.Lib.N48_2FinIvl

/-!
# Node 48.2: the chart of the exterior of a bounded cut

`Cut A`: the curve `A` starts at the origin, stays in the closed half-plane, is bounded, and is in the open half-plane at a dense set of times.
Then the hull data of `A.halfCut` at time one are those of a valid path, so the results of 29.4 and 29.8 apply. `out`: beyond the two
edges the chart goes to points of the line off the trace, and one argument of the derivative tends to zero. `mid`: between the two edges
the chart goes to the trace.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Real NNReal
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N44_2Fin (cut data_congr)
open IGBlueprint.Lib.N29_8Fin (Fi al)
open IGBlueprint.Lib.N29_4Fin (Kf Gf Lf Bv)

/-- **A bounded cut.** -/
structure Cut (A : Curve) : Prop where
  sub : A.trace ⊆ closure half \ {pole}
  start : A.start = pt 0
  dns : unitInterval ⊆ closure {t | t ∈ unitInterval ∧ A.run t ∈ half}

variable {A : Curve}

/-- The valid path. -/
abbrev vp (A : Curve) : HalfPath := cut A.halfCut 1

theorem Cut.valid (h : Cut A) : (vp A).valid := by
  have hc0 := N59_2Fin.continuous_eta h.sub
  have h3 : ∀ t : ℝ≥0, 0 ≤ (A.halfCut.η t).im := fun t => N59_2Fin.run_im h.sub t
  have hc : Continuous (vp A).η := by
    refine Continuous.if_le (hc0.comp (continuous_id.mul continuous_const)) (by fun_prop) continuous_id continuous_const fun x hx => ?_
    have hx' : x = 1 := hx
    simp [hx']
  refine ⟨hc, ?_, fun t => ?_, ?_, ?_⟩
  · have h1 : A.halfCut.η 0 = 0 := by
      show value (A.run ((0 : ℝ≥0) : ℝ)) = 0
      have : A.run ((0 : ℝ≥0) : ℝ) = A.start := rfl
      rw [this, h.start]; rfl
    simp [vp, cut, h1]
  · simp only [vp, cut]; split_ifs with h'
    · exact h3 _
    · have : (1 : ℝ) < t := by exact_mod_cast not_le.1 h'
      have := h3 1
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
      linarith
  · refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono' _ (f₁ := fun t : ℝ≥0 => (t : ℝ) - 1) ?_ (tendsto_atTop_add_const_right _ _ (NNReal.tendsto_coe_atTop.2 tendsto_id))
    filter_upwards [eventually_gt_atTop 1] with t ht
    have h6 : (vp A).η t = A.halfCut.η 1 + ((t : ℝ) - 1 : ℝ) * Complex.I := ite_eq_right (not_le.2 ht)
    rw [h6]
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have := h3 1
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
    linarith
  · refine dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ?_
    have big : ∀ y : ℝ≥0, 1 < y → (vp A).η y ∈ H := fun y hy => by
      have h6 : (vp A).η y = A.halfCut.η 1 + ((y : ℝ) - 1 : ℝ) * Complex.I := ite_eq_right (not_le.2 hy)
      show 0 < ((vp A).η y).im
      rw [h6]
      have := h3 1
      have : (1 : ℝ) < y := by exact_mod_cast hy
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
      linarith
    rcases lt_or_ge 1 x with hx1 | hx1
    · exact ⟨x, hx, big x hx1⟩
    · have h7 := h.dns (show (x : ℝ) ∈ unitInterval from ⟨x.2, by exact_mod_cast hx1⟩)
      have hO : ((↑) : ℝ≥0 → ℝ) x ∈ (Real.toNNReal ⁻¹' U) := by
        show Real.toNNReal x ∈ U
        rwa [Real.toNNReal_coe]
      obtain ⟨t, ht1, ht2, ht3⟩ := mem_closure_iff.1 h7 _ (hU.preimage continuous_real_toNNReal) hO
      refine ⟨t.toNNReal, ht1, ?_⟩
      have h8 : t.toNNReal ≤ 1 := by rw [← Real.toNNReal_one]; exact Real.toNNReal_le_toNNReal ht2.2
      have h6 : (vp A).η t.toNNReal = A.halfCut.η (t.toNNReal * 1) := ite_eq_left h8
      show (vp A).η t.toNNReal ∈ H
      rw [h6, mul_one]
      show value (A.run (t.toNNReal : ℝ)) ∈ H
      rw [Real.coe_toNNReal _ ht2.1]
      obtain ⟨w, hw, he⟩ := ht3
      rw [← he]; exact hw

theorem vp_track (A : Curve) : (vp A).track 1 = A.halfCut.track 1 := N44_2Fin.cut_track _ _

theorem vp_ext (A : Curve) : (vp A).exterior 1 = A.halfCut.exterior 1 := (data_congr (vp_track A)).1

theorem vp_data (A : Curve) : (vp A).data 1 = A.halfCut.data 1 := by unfold HalfPath.data HalfPath.hydro; rw [vp_ext]

theorem vp_f (A : Curve) : (vp A).f 1 = A.hydroChart := by unfold Curve.hydroChart HalfPath.f; rw [vp_data]

theorem vp_edge (A : Curve) (s : Side) : (vp A).edge s 1 = A.endImage s := (data_congr (vp_track A)).2.2.2.2.1 s

theorem vp_arg (A : Curve) : (vp A).argDeriv 1 = A.halfCut.argDeriv 1 := by
  unfold HalfPath.argDeriv; rw [vp_ext, (data_congr (vp_track A)).2.2.1]

/-- The chart of the exterior. -/
def Fc (A : Curve) : ℂ → ℂ := localCoord A.hydroChart

/-- The argument of its derivative. -/
def Ac (A : Curve) : ℂ → ℝ := fun z => -A.halfCut.argDeriv 1 (Fc A z)

/-- The exterior. -/
abbrev Ex (A : Curve) : Set ℂ := A.halfCut.exterior 1

theorem Fc_eq (A : Curve) : Fc A = Fi (vp A) 1 := by unfold Fc Fi; rw [vp_f]

theorem hydroField_eq (A : Curve) (K : ℝ) (g : HField) : A.hydroField K g = coordField hWin (Fc A) (Ac A) (chi K) g := rfl

section
variable (h : Cut A)
include h

theorem Cut.ex : Ex A = H \ Kf (vp A) 1 := by
  refine (vp_ext A).symm.trans ?_
  exact N29_4Fin.ext_eq h.valid 1

theorem Cut.conf : IsConformalBijection (Fc A) H (Ex A) := by
  rw [Fc_eq, h.ex]; exact N29_8Fin.Fi_conf h.valid 1

theorem Cut.hydroAt : N59_2Fin.HydroAt A.halfCut 1 := N59_2Fin.hydroAt_of h.sub (by rw [h.start]; rfl)

theorem Cut.al (z : ℂ) (hz : z ∈ H) : Ac A z = -al (vp A) 1 z := by
  unfold Ac N29_8Fin.al N29_8Fin.alc
  rw [← vp_arg, ← Fc_eq, N29_4Fin.argDeriv_eq h.valid]
  rw [vp_ext]; exact h.conf.2.mapsTo hz

theorem Cut.lim (y : ℝ) : Tendsto (Fc A) (𝓝[H] (y : ℂ)) (𝓝 (Fc A y)) := by
  rw [Fc_eq]; exact N29_8Fin.Fi_lim h.valid 1 y

theorem Cut.lift : Lift H (Fc A) (Ac A) := by
  have hv := h.valid
  have hc : ContinuousOn (fun z => -N29_8Fin.al (vp A) 1 z) H :=
    (Complex.continuous_im.comp_continuousOn (N29_8Fin.alc_diff hv 1).continuousOn).neg
  refine ⟨hc.congr fun z hz => h.al z hz, fun z hz => ?_⟩
  rw [h.al z hz, Fc_eq]
  have hK := N29_4Fin.hull hv 1
  have hw := (N29_8Fin.Fi_conf hv 1).2.mapsTo hz
  have h1 := (N29_4Fin.canon hv 1).1.2 _ hw
  have hF : HasDerivAt (Fi (vp A) 1) (deriv (Fi (vp A) 1) z) z :=
    ((N29_8Fin.Fi_conf hv 1).1.differentiableAt (isOpen_H.mem_nhds hz)).hasDerivAt
  have hG : HasDerivAt (Gf (vp A) 1) (deriv (Gf (vp A) 1) (Fi (vp A) 1 z)) (Fi (vp A) 1 z) :=
    ((N29_4Fin.mapOut hv 1).1.1.differentiableAt (hK.isOpen.mem_nhds hw)).hasDerivAt
  have h2 := hG.comp z hF
  have h3 : deriv (Gf (vp A) 1) (Fi (vp A) 1 z) * deriv (Fi (vp A) 1) z = 1 := by
    refine h2.unique ((hasDerivAt_id z).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_H.mem_nhds hz] with v hv' using N29_8Fin.Gf_Fi hv hv'
  have h4 : deriv (Fi (vp A) 1) z = (deriv (Gf (vp A) 1) (Fi (vp A) 1 z))⁻¹ := eq_inv_of_mul_eq_one_right h3
  rw [h4]
  refine N27_1Fin.argOf_inv' ⟨fun h0 => by rw [h0, zero_mul] at h3; exact zero_ne_one h3, ?_⟩
  have h5 : ‖deriv (Gf (vp A) 1) (Fi (vp A) 1 z)‖ = Real.exp (Lf (vp A) 1 (Fi (vp A) 1 z)).re := by rw [← h1, Complex.norm_exp]
  rw [h5]
  conv_lhs => rw [← h1, ← Complex.re_add_im (Lf (vp A) 1 (Fi (vp A) 1 z))]
  rw [Complex.exp_add, Complex.ofReal_exp]
  rfl

theorem Cut.arg_inf : Tendsto (Ac A) (cocompact ℂ ⊓ 𝓟 H) (𝓝 0) := by
  have h1 := (N29_8Fin.al_infty h.valid (s := 1)).neg
  rw [neg_zero] at h1
  exact h1.congr' (by filter_upwards [mem_inf_of_right (mem_principal_self H)] with z hz using (h.al z hz).symm)

theorem Cut.near : ∃ C, 0 < C ∧ ∀ z ∈ H, ‖Fc A z - z‖ ≤ C := by rw [Fc_eq]; exact N29_8Fin.Fi_near h.valid 1

theorem Cut.edges : A.endImage .left ≤ A.endImage .right := by
  by_contra hn
  obtain ⟨y, h1, h2⟩ := exists_between (not_le.1 hn)
  have e1 := N29_8Fin.Fi_out h.valid (d := .left) (t := 1) (y := y) (by rw [vp_edge]; simp only [Side.sign]; linarith)
  have e2 := N29_8Fin.Fi_out h.valid (d := .right) (t := 1) (y := y) (by rw [vp_edge]; simp only [Side.sign]; linarith)
  obtain ⟨x, hx, hxe, -⟩ := e1
  obtain ⟨x', hx', hxe', -⟩ := e2
  have : x = x' := Complex.ofReal_injective (hxe.symm.trans hxe')
  have e3 := N29_4Fin.extent_nonneg h.valid .left 1
  have e4 := N29_4Fin.extent_nonneg h.valid .right 1
  simp only [Side.sign] at hx hx'
  linarith

/-- Beyond the edges. -/
theorem Cut.out {d : Side} {y : ℝ} (hy : d.sign * A.endImage d < d.sign * y) :
    (∃ x : ℝ, Fc A y = x ∧ pt x ∉ A.trace) ∧ Tendsto (Ac A) (𝓝[H] (y : ℂ)) (𝓝 0) := by
  rw [← vp_edge] at hy
  obtain ⟨x, -, h2, h3⟩ := N29_8Fin.Fi_out h.valid hy
  refine ⟨⟨x, by rw [Fc_eq, h2], fun h4 => h3 ?_⟩, ?_⟩
  · rw [vp_track]
    have h5 := N59_2Fin.track_eq h.sub
    show (x : ℂ) ∈ A.halfCut.η '' Icc 0 1
    rw [h5]; exact h4
  · have h4 := (N29_8Fin.al_free h.valid hy).neg
    rw [neg_zero] at h4
    exact h4.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using (h.al z hz).symm)

theorem Cut.mem_track {z : ℂ} : z ∈ (vp A).track 1 ↔ pt z ∈ A.trace := by
  rw [vp_track]
  have h5 := N59_2Fin.track_eq h.sub
  show z ∈ A.halfCut.η '' Icc 0 1 ↔ _
  rw [h5]; rfl

/-- The largest point of the track on one side is in the track. -/
theorem Cut.ext_mem (d : Side) : ((d.sign * (vp A).extent d 1 : ℝ) : ℂ) ∈ (vp A).track 1 := by
  have hv := h.valid
  have hK : IsCompact ((vp A).track 1) := N29_3.isCompact_image hv.1 1
  have hc : IsClosed (N29_3M.S (vp A).η d.sign 1) := by
    refine isClosed_Ici.inter (hK.isClosed.preimage ?_)
    fun_prop
  exact (hc.csSup_mem ⟨0, N29_3M.zero_mem_S hv.2.1 1⟩ (N29_3M.bddAbove_S hv.1 (N29_4Fin.sign_or d) 1)).2

/-- **Between the edges the chart goes to the trace.** -/
theorem Cut.mid {y : ℝ} (hy : y ∈ Ioo (A.endImage .left) (A.endImage .right)) : pt (Fc A y) ∈ A.trace := by
  have hv := h.valid
  by_contra hn
  rw [← h.mem_track, Fc_eq] at hn
  obtain ⟨b1, -, b3⟩ := N29_8Fin.Fi_bdry (t := 1) hv y
  have him := b3.resolve_right hn
  set p : ℝ := (Fi (vp A) 1 y).re with hp
  have hpe : Fi (vp A) 1 y = p := Complex.ext rfl (by rw [him]; rfl)
  -- a point beyond an extent
  have far : ∀ d : Side, d.sign * p ≤ (vp A).extent d 1 := by
    intro d
    by_contra hd
    rw [not_le] at hd
    obtain ⟨ρ, hρ, hdis⟩ := N29_4Fin.free hv hd
    have h1 := N29_3R.tendsto_bv (N29_4Fin.hull hv 1) (N29_4Fin.mapOut hv 1) hρ hdis
    have h2 := N29_8Fin.Fi_lim hv 1 y
    rw [hpe] at h2
    have h3 : Tendsto (Fi (vp A) 1) (𝓝[H] (y : ℂ)) (𝓝[H] (p : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨h2, by
      filter_upwards [self_mem_nhdsWithin] with z hz using ((N29_8Fin.Fi_conf hv 1).2.mapsTo hz).1⟩
    have := N29_3R.neBot y
    have h4 : (y : ℂ) = N29_3R.bv (Gf (vp A) 1) p := by
      refine tendsto_nhds_unique (Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)) (h1.comp h3)
      filter_upwards [self_mem_nhdsWithin] with z hz using (N29_8Fin.Gf_Fi hv hz).symm
    have h5 : y = Bv (vp A) 1 p := by
      show y = (N29_3R.bv (Gf (vp A) 1) p).re
      rw [← h4]; rfl
    have h6 : d.sign * (vp A).edge d 1 ≤ d.sign * y := by
      obtain ⟨hmono, hbdd, h7⟩ := N29_3M.tendsto_edge (N29_4Fin.hull hv 1) (N29_4Fin.mapOut hv 1) (N29_4Fin.sign_or d)
        (fun y hy => N29_4Fin.free hv (s := d) (t := 1) hy)
      have h8 := tendsto_nhds_unique (N29_4Fin.tendsto_edge hv (s := d) (t := 1)) h7
      have e : d.sign * d.sign = 1 := by cases d <;> simp [Side.sign]
      rw [h8, ← mul_assoc, e, one_mul, h5]
      refine (csInf_le hbdd ⟨d.sign * p, hd, rfl⟩).trans_eq ?_
      show d.sign * (N29_3R.bv (Gf (vp A) 1) (d.sign * (d.sign * p))).re = _
      rw [← mul_assoc, e, one_mul]; rfl
    rw [vp_edge] at h6
    cases d
    · have : A.endImage .left < y := hy.1
      simp only [Side.sign] at h6
      linarith
    · have : y < A.endImage .right := hy.2
      simp only [Side.sign] at h6
      linarith
  have ne : ∀ d : Side, d.sign * p ≠ (vp A).extent d 1 := fun d hd => hn (by
    have := h.ext_mem d
    rw [← hd, ← mul_assoc] at this
    rw [hpe]
    have e : d.sign * d.sign = 1 := by cases d <;> simp [Side.sign]
    rwa [e, one_mul] at this)
  have hK : IsCompact ((vp A).track 1) := N29_3.isCompact_image hv.1 1
  have hKc : IsPreconnected ((vp A).track 1) := isPreconnected_Icc.image _ hv.1.continuousOn
  have hKi : ∀ z ∈ (vp A).track 1, 0 ≤ z.im := by rintro _ ⟨t, -, rfl⟩; exact hv.2.2.1 t
  rw [hpe] at hn b1
  -- the track, seen from `p`
  set J : Set ℂ := (fun z => z - p) '' (vp A).track 1 with hJ
  have hJc : IsCompact J := hK.image (continuous_id.sub continuous_const)
  have m1 : ((-(vp A).extent .left 1 - p : ℝ) : ℂ) ∈ J := by
    refine ⟨_, h.ext_mem .left, ?_⟩
    simp only [Side.sign]; push_cast; ring
  have m2 : (((vp A).extent .right 1 - p : ℝ) : ℂ) ∈ J := by
    refine ⟨_, h.ext_mem .right, ?_⟩
    simp only [Side.sign]; push_cast; ring
  have l1 : -(vp A).extent .left 1 - p < 0 := by
    have := lt_of_le_of_ne (far .left) (ne .left)
    simp only [Side.sign] at this
    linarith
  have l2 : 0 < (vp A).extent .right 1 - p := by
    have := lt_of_le_of_ne (far .right) (ne .right)
    simp only [Side.sign] at this
    linarith
  -- a disk around `p` off the track
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl (p : ℂ) hn
  obtain ⟨w, hw, hwb⟩ := Metric.mem_closure_iff.1 b1 ρ hρ
  -- a far point
  obtain ⟨M, hM0, hM⟩ := hJc.isBounded.exists_pos_norm_lt
  obtain ⟨M', hM'⟩ := (N29_4Fin.hull hv 1).2.1.exists_norm_le
  set b : ℂ := ((max M M' + |p| + 1 : ℝ) : ℂ) * Complex.I with hb
  have hbig : 0 < max M M' + |p| + 1 := by have := le_max_left M M'; have := abs_nonneg p; linarith
  have hbn : ‖b‖ = max M M' + |p| + 1 := by rw [hb, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hbig.le]
  have hbE : b ∈ H \ Kf (vp A) 1 := by
    refine ⟨by show 0 < b.im; rw [hb]; simpa using hbig, fun hk => ?_⟩
    have := hM' b hk
    rw [hbn] at this
    linarith [le_max_right M M', abs_nonneg p]
  have hbp : ∀ z ∈ J, ‖z‖ < ‖b - p‖ := fun z hz => by
    refine (hM z hz).trans_le ?_
    have h1 := norm_sub_norm_le b (p : ℂ)
    rw [hbn, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [le_max_left M M']
  refine N15_1.separates hJc (hKc.image _ (continuous_id.sub continuous_const).continuousOn) ?_ ?_ l1 l2 m1 m2 hbp ?_
  · rintro _ ⟨z, hz, rfl⟩
    simpa using hKi z hz
  · rintro ⟨z, hz, h0⟩
    exact hn (by rw [← sub_eq_zero.1 h0]; exact hz)
  -- the exterior and the disk are connected off the doubled track
  have c1 : IsPreconnected (ball (p : ℂ) ρ ∪ (H \ Kf (vp A) 1)) :=
    (convex_ball _ _).isPreconnected.union w (by rw [mem_ball, dist_comm]; exact hwb) hw (N29_4Fin.hull hv 1).isConnected.isPreconnected
  have c2 : IsPreconnected ((fun z => z - (p : ℂ)) '' (ball (p : ℂ) ρ ∪ (H \ Kf (vp A) 1))) :=
    c1.image _ (continuous_id.sub continuous_const).continuousOn
  refine c2.subset_connectedComponentIn (x := 0) ⟨p, Or.inl (mem_ball_self hρ), sub_self _⟩ ?_ ⟨b, Or.inr hbE, rfl⟩
  have hoff : ∀ z ∈ ball (p : ℂ) ρ ∪ (H \ Kf (vp A) 1), z ∉ (vp A).track 1 := by
    rintro z (hz | hz) hk
    · exact hball hz hk
    · exact hz.2 ⟨hz.1, Or.inl (subset_closure hk)⟩
  rintro _ ⟨z, hz, rfl⟩ (⟨x, hx, he⟩ | ⟨_, ⟨x, hx, rfl⟩, he⟩)
  · have : x = z := sub_left_injective he
    exact hoff z hz (this ▸ hx)
  · have hxz : z = (starRingEnd ℂ) x := by
      have h1 : (starRingEnd ℂ) (x - p) = z - p := he
      rw [map_sub, Complex.conj_ofReal] at h1
      exact (sub_left_injective h1).symm
    rcases hz with hz | hz
    · have h1 : x ∈ ball (p : ℂ) ρ := by
        rw [mem_ball_iff_norm] at hz ⊢
        rw [hxz, ← Complex.conj_ofReal p, ← map_sub, Complex.norm_conj] at hz
        exact hz
      exact hball h1 hx
    · have h1 : 0 < z.im := hz.1
      rw [hxz, Complex.conj_im] at h1
      linarith [hKi x hx]

end

end IGBlueprint.Lib.N48_2Fin
