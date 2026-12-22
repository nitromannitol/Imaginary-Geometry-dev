import IGBlueprint.Lib.N27_5BankValue
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N21_3Fixed
import IGBlueprint.Lib.N25_6ExteriorAnchorSew
import IGBlueprint.Lib.N29_1MeanPersistence
import IGBlueprint.Lib.N21_2SequenceExterior

/-! The mean at the time of a chart and the mean at an earlier time have the
same boundary values at a point of an arc which is not revisited. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3 N29_1 N25_6

variable {e : PlaneRay}

theorem nhds_halfDisk_one {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    𝓝[halfDisk 1] (x : ℂ) = 𝓝[IGBlueprint.H] (x : ℂ) := by
  have h1 : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]; exact hx
  change 𝓝[IGBlueprint.H ∩ ball (0 : ℂ) 1] (x : ℂ) = _
  exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h1))

theorem neBot_halfDisk_one {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (𝓝[halfDisk 1] (x : ℂ)).NeBot := by
  rw [nhds_halfDisk_one hx]; exact neBot_upper x

/-- A filter of exterior points which tends to a point outside the exterior has
disc coordinates which can only accumulate on the circle, at a preimage of
that point. -/
theorem coord_cluster {u : ℝ} (hu : reciprocalDisk (e.trace u) u (e.inv u))
    {α : Type*} {l : Filter α} [NeBot l] {F : α → ℂ} {z : α → ℂ} {y ζ : ℂ}
    (hz : ∀ᶠ a in l, z a ∈ e.exterior u) (hFz : ∀ᶠ a in l, F a = e.jCoord u (z a))
    (hF : Tendsto F l (𝓝 ζ)) (hy : Tendsto z l (𝓝 y)) (hyu : y ∉ e.exterior u) :
    ‖ζ‖ = 1 ∧ e.inv u (pt ζ) = pt y := by
  have hmem : ∀ᶠ a in l, F a ∈ (puncDisc : Set ℂ) ∧ chart (e.inv u) (F a) = z a := by
    filter_upwards [hz, hFz] with a ha hFa
    rw [hFa]; exact ⟨jCoord_mem hu ha, chart_jCoord hu ha⟩
  have hFb : ∀ᶠ a in l, F a ∈ ball (0 : ℂ) 1 := hmem.mono fun a ha => ha.1.1
  have hζ : ζ ∈ closedBall (0 : ℂ) 1 :=
    isClosed_closedBall.mem_of_tendsto hF (hFb.mono fun a ha => ball_subset_closedBall ha)
  have hcl : ∀ w ∈ closedBall (0 : ℂ) 1, pt w ∈ closure disc := fun w hw =>
    ArcNonconstancy.image_closedBall_subset (mem_image_of_mem pt hw)
  have hpt : Continuous pt := OnePoint.continuous_coe
  have h1 : Tendsto (fun a => pt (F a)) l (𝓝[closure disc] (pt ζ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hpt.tendsto ζ).comp hF,
      hFb.mono fun a ha => hcl _ (ball_subset_closedBall ha)⟩
  have h2 : Tendsto (fun a => e.inv u (pt (F a))) l (𝓝 (e.inv u (pt ζ))) :=
    (hu.1.2 (pt ζ) (hcl ζ hζ)).tendsto.comp h1
  have h3 : Tendsto (fun a => e.inv u (pt (F a))) l (𝓝 (pt y)) := by
    refine ((hpt.tendsto y).comp hy).congr' ?_
    filter_upwards [hmem] with a ha
    rw [Function.comp_apply, chart_spec hu ha.1, ha.2]
  have h4 : e.inv u (pt ζ) = pt y := tendsto_nhds_unique h2 h3
  refine ⟨?_, h4⟩
  have hle : ‖ζ‖ ≤ 1 := by simpa using hζ
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  by_cases h0 : ζ = 0
  · rw [h0, hu.2.1] at h4
    exact OnePoint.coe_ne_infty y h4.symm
  · have hm : ζ ∈ (puncDisc : Set ℂ) := ⟨by simpa using hlt, h0⟩
    rw [chart_spec hu hm] at h4
    exact hyu (pt_injective h4 ▸ exterior_eq hu ▸ mem_image_of_mem _ hm)

/-- The disc coordinate of a chart at one time has a limit on the circle at
every point of a boundary interval which runs along the old trace. -/
theorem coord_limit {u : ℝ} (hu : reciprocalDisk (e.trace u) u (e.inv u))
    {f : ℂ → ℂ} {z0 y0 : ℂ} (hfd : DifferentiableOn ℂ f (halfDisk 1))
    (hfm : ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior u)
    {x0 δ : ℝ} (hδ : 0 < δ) (hsub : ball (x0 : ℂ) δ ∩ IGBlueprint.H ⊆ halfDisk 1)
    (hI : Ioo (x0 - δ) (x0 + δ) ⊆ Ioo (-1 : ℝ) 1)
    (hnear : ∀ x ∈ Ioo (x0 - δ) (x0 + δ), ∃ y, y ∉ e.exterior u ∧
      Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 y))
    (hy0 : Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 y0)) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ e.inv u (pt ζ) = pt y0 ∧
      Tendsto (fun w => e.jCoord u (f w - z0)) (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝[D] ζ) := by
  have hH : IsOpen IGBlueprint.H := isOpen_lt continuous_const continuous_im
  have hx0 : x0 ∈ Ioo (-1 : ℝ) 1 := hI ⟨by linarith, by linarith⟩
  set S := ball (x0 : ℂ) δ ∩ IGBlueprint.H with hS
  have hSo : IsOpen S := isOpen_ball.inter hH
  set F : ℂ → ℂ := fun w => e.jCoord u (f w - z0) with hFdef
  have hFd : DifferentiableOn ℂ F S := by
    intro w hw
    have h1 : DifferentiableAt ℂ (fun w => f w - z0) w :=
      (hfd.differentiableAt ((isOpen_halfDisk_face 1).mem_nhds (hsub hw))).sub_const _
    exact ((hasDerivAt_jCoord hu (hfm w (hsub hw))).differentiableAt.comp w
      h1).differentiableWithinAt
  have hF0 : ∀ w ∈ S, F w ≠ 0 := fun w hw => (jCoord_mem hu (hfm w (hsub hw))).2
  have hSc : Convex ℝ S := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hmid : (x0 : ℂ) + (δ / 2 : ℝ) * I ∈ S := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, norm_I, mul_one,
        norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · change 0 < ((x0 : ℂ) + (δ / 2 : ℝ) * I).im
      simpa using hδ
  haveI : ContractibleSpace S := hSc.contractibleSpace ⟨_, hmid⟩
  haveI : LocallyPathConnectedSpace S := hSo.locallyPathConnectedSpace
  obtain ⟨l, hlc, hle⟩ := exists_continuous_log (fun w : S => F w)
    hFd.continuousOn.restrict (fun w => hF0 w w.2)
  set h : ℂ → ℂ := fun w => if hw : w ∈ S then l ⟨w, hw⟩ else 0 with hh
  have hhe : ∀ w ∈ S, exp (h w) = F w := fun w hw => by
    rw [hh]; simp only [dif_pos hw]; exact hle ⟨w, hw⟩
  have hhc : ContinuousOn h S := by
    rw [continuousOn_iff_continuous_restrict]
    refine hlc.congr fun w => ?_
    simp only [restrict_apply, hh, dif_pos w.2, Subtype.coe_eta]
  have hhd : DifferentiableOn ℂ h S := by
    intro w hw
    have hN := hSo.mem_nhds hw
    have hcont : ContinuousAt h w := hhc.continuousAt hN
    have hFat : DifferentiableAt ℂ F w := hFd.differentiableAt hN
    have hw0 : F w ≠ 0 := hF0 w hw
    set k : ℂ → ℂ := fun v => h w + log (F v / F w) with hk
    have hkd : DifferentiableAt ℂ k w := by
      refine ((hFat.div_const _).clog ?_).const_add _
      rw [div_self hw0]; exact one_mem_slitPlane
    have heq : h =ᶠ[𝓝 w] k := by
      have him : ∀ᶠ v in 𝓝 w, (h v - h w).im ∈ Ioo (-π) π := by
        have h1 : Tendsto (fun v => (h v - h w).im) (𝓝 w) (𝓝 0) := by
          have h2 := continuous_im.continuousAt.tendsto.comp
            (hcont.tendsto.sub (tendsto_const_nhds (x := h w)))
          rw [sub_self, zero_im] at h2
          exact h2
        exact h1.eventually (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
      filter_upwards [hN, him] with v hv hvi
      have h3 : F v / F w = exp (h v - h w) := by
        rw [exp_sub, hhe v hv, hhe w hw]
      rw [hk]; dsimp only
      rw [h3, log_exp hvi.1 hvi.2.le, add_sub_cancel]
    exact (hkd.congr_of_eventuallyEq heq).differentiableWithinAt
  set P : ℂ → ℂ := fun w => -I * h w with hP
  have hPd : DifferentiableOn ℂ P S := hhd.const_mul _
  have hmemS : ∀ y : ℝ, (y : ℂ) ∈ ball (x0 : ℂ) δ → y ∈ Ioo (x0 - δ) (x0 + δ) := by
    intro y hy
    rw [mem_ball, Complex.dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt] at hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨G, hGd, hGP, hGr⟩ := N62_4.reflection_of_im_limit hδ hPd (fun y hy => by
    haveI : (𝓝[IGBlueprint.H] (y : ℂ)).NeBot := neBot_upper y
    have hyI := hmemS y hy
    have hy1 : y ∈ Ioo (-1 : ℝ) 1 := hI hyI
    obtain ⟨y', hy', hlim⟩ := hnear y hyI
    rw [nhds_halfDisk_one hy1] at hlim
    have hev : ∀ᶠ w in 𝓝[IGBlueprint.H] (y : ℂ), w ∈ S := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hy),
        self_mem_nhdsWithin] with w h1 h2 using ⟨h1, h2⟩
    have hn : Tendsto (fun w => ‖F w‖) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 1) := by
      rw [tendsto_iff_ultrafilter]
      intro v hv
      have h1 : ∀ᶠ w in (v : Filter ℂ), F w ∈ closedBall (0 : ℂ) 1 := by
        filter_upwards [hev.filter_mono hv] with w hw
        exact ball_subset_closedBall (jCoord_mem hu (hfm w (hsub hw))).1
      obtain ⟨ζ, -, hζ⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
        (v.map F) (le_principal_iff.2 (mem_map.2 h1))
      have h2 := coord_cluster hu (l := (v : Filter ℂ)) (F := F) (z := fun w => f w - z0)
        ((hev.filter_mono hv).mono fun w hw => hfm w (hsub hw)) (Eventually.of_forall fun _ => rfl)
        hζ (hlim.mono_left hv) hy'
      have h3 := (continuous_norm.tendsto ζ).comp (show Tendsto F v (𝓝 ζ) from hζ)
      rwa [h2.1] at h3
    have h1 : Tendsto (fun w => -Real.log ‖F w‖) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) := by
      have := ((Real.continuousAt_log one_ne_zero).tendsto.comp hn).neg
      simpa [Function.comp_def] using this
    refine h1.congr' ?_
    filter_upwards [hev] with w hw
    have h2 : Real.log ‖F w‖ = (h w).re := by
      rw [← hhe w hw, norm_exp, Real.log_exp]
    rw [h2, hP]; simp)
  have hxS : (x0 : ℂ) ∈ ball (x0 : ℂ) δ := mem_ball_self hδ
  have hGx : (G x0).im = 0 := hGr _ hxS (ofReal_im _)
  set ζ : ℂ := exp (I * G x0) with hζ
  have hζ1 : ‖ζ‖ = 1 := by
    rw [hζ, norm_exp]; simp [hGx]
  have hev : ∀ᶠ w in 𝓝[halfDisk 1] (x0 : ℂ), w ∈ S := by
    rw [nhds_halfDisk_one hx0]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxS),
      self_mem_nhdsWithin] with w h1 h2 using ⟨h1, h2⟩
  have hlim : Tendsto F (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 ζ) := by
    have h1 : ContinuousAt (fun w => exp (I * G w)) x0 :=
      ((hGd.continuousOn.continuousAt (isOpen_ball.mem_nhds hxS)).const_mul I).cexp
    refine (h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hev] with w hw
    rw [hGP ⟨hw.1, hw.2⟩, hP]; dsimp only
    rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul, hhe w hw]
  haveI := neBot_halfDisk_one hx0
  have hc := coord_cluster hu (l := 𝓝[halfDisk 1] (x0 : ℂ)) (F := F) (z := fun w => f w - z0)
    (hev.mono fun w hw => hfm w (hsub hw)) (Eventually.of_forall fun _ => rfl)
    hlim hy0 (by
      obtain ⟨y', hy', h'⟩ := hnear x0 ⟨by linarith, by linarith⟩
      rwa [tendsto_nhds_unique hy0 h'])
  refine ⟨ζ, hζ1, hc.2, tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩⟩
  filter_upwards [hev] with w hw
  exact (jCoord_mem hu (hfm w (hsub hw))).1

theorem mean_eq_meanDisc {p : Seed} {t : ℝ} {z : ℂ}
    (ht : reciprocalDisk (e.trace t) t (e.inv t)) (hz : z ∈ e.exterior t) :
    e.mean p t z = meanDisc e p t (e.jCoord t z) := by
  have h0 := (jCoord_mem ht hz).2
  have hc := chart_jCoord ht hz
  rw [PlaneRay.mean, if_pos hz]
  simp only [PlaneRay.extMean, PlaneRay.chartTerm, meanDisc, extQ, extL]
  rw [extDisc_of_ne _ h0, extDisc_of_ne _ h0, hc]

/-- Coordinates of an old point of a flat side at all times between two
chart times. -/
theorem old_coord (he : e.generated) {s t : ℝ} (hst : s < t)
    {f : ℂ → ℂ} {z0 : ℂ} (hfd : DifferentiableOn ℂ f (halfDisk 1))
    (hfm : ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior t)
    {x0 δ : ℝ} (hδ : 0 < δ) (hsub : ball (x0 : ℂ) δ ∩ IGBlueprint.H ⊆ halfDisk 1)
    (hI : Ioo (x0 - δ) (x0 + δ) ⊆ Ioo (-1 : ℝ) 1) {τ : ℝ → ℝ} (hτ : ∀ x ∈ Ioo (x0 - δ) (x0 + δ), τ x ≤ s)
    (hlim : ∀ x ∈ Ioo (x0 - δ) (x0 + δ),
      Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (e.η (τ x))))
    (hne : ∀ u ∈ Icc s t, e.η (τ x0) ≠ e.η u) :
    ∃ g : ℝ → ℝ, (∀ u ∈ Icc s t, g u + e.U u ∈ Ioo 0 fullTurn) ∧
      (∀ u ∈ Icc s t, e.inv u (pt (cis (g u))) = pt (e.η (τ x0)) ∧
        Tendsto (fun w => e.jCoord u (f w - z0)) (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝[D] (cis (g u)))) ∧
      e.oldPoint s t (g s + e.U s) (g t + e.U t) := by
  have htip : ∀ u, e.atTip u := fun u => ((he u).2.2.2 u le_rfl).2.1
  have hx0I : x0 ∈ Ioo (x0 - δ) (x0 + δ) := ⟨by linarith, by linarith⟩
  have hx0 : x0 ∈ Ioo (-1 : ℝ) 1 := hI hx0I
  have hext : ∀ u ≤ t, ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior u := fun u hu w hw =>
    N21_2.plane_exterior_antitone e hu (hfm w hw)
  have hold : ∀ x ∈ Ioo (x0 - δ) (x0 + δ), ∀ u, s ≤ u → e.η (τ x) ∉ e.exterior u := by
    intro x hx u hu h
    exact exterior_subset_outside (e := e) (s := u) (htip u).1 h
      (mem_insert_of_mem _ (mem_image_of_mem _ (show τ x ∈ Iic u from (hτ x hx).trans hu)))
  have hcoord : ∀ u ∈ Icc s t, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ e.inv u (pt ζ) = pt (e.η (τ x0)) ∧
      Tendsto (fun w => e.jCoord u (f w - z0)) (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝[D] ζ) := by
    intro u hu
    exact coord_limit (htip u).1 hfd (hext u hu.2) hδ hsub hI
      (fun x hx => ⟨_, hold x hx u hu.1, hlim x hx⟩) (hlim x0 hx0I)
  choose ζ hζ1 hζi hζt using hcoord
  have hang : ∀ u (hu : u ∈ Icc s t), ∃ g : ℝ, cis g = ζ u hu ∧ g + e.U u ∈ Ioo 0 fullTurn := by
    intro u hu
    set θ := toIcoMod Real.two_pi_pos 0 ((ζ u hu).arg + e.U u) with hθ
    have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 ((ζ u hu).arg + e.U u)
    rw [← hθ, zero_add] at h1
    have h2 : cis (θ - e.U u) = ζ u hu := by
      have h3 : θ = (ζ u hu).arg + e.U u
          - (toIcoDiv Real.two_pi_pos 0 ((ζ u hu).arg + e.U u) : ℝ) * (2 * π) := by
        rw [hθ, toIcoMod, zsmul_eq_mul]
      have h4 : θ - e.U u = (ζ u hu).arg
          + ((-(toIcoDiv Real.two_pi_pos 0 ((ζ u hu).arg + e.U u)) : ℤ) : ℝ) * fullTurn := by
        rw [h3]; unfold fullTurn; push_cast; ring
      rw [h4, N26_1.cis_add_int_fullTurn]
      have h5 := norm_mul_exp_arg_mul_I (ζ u hu)
      rw [hζ1 u hu, ofReal_one, one_mul] at h5
      exact h5
    refine ⟨θ - e.U u, h2, ?_⟩
    rw [sub_add_cancel]
    refine ⟨lt_of_le_of_ne h1.1 fun h0 => ?_, h1.2⟩
    -- the coordinate of an old point is not the tip
    have h6 : ζ u hu = cis (e.w u) := by
      rw [← h2, ← h0, zero_sub]
      unfold PlaneRay.w fracTurn cis
      have h7 := norm_mul_exp_arg_mul_I (Complex.exp ((e.U u : ℂ) * I))
      rw [norm_exp_ofReal_mul_I, ofReal_one, one_mul] at h7
      push_cast
      rw [neg_mul, neg_mul, exp_neg, exp_neg, h7]
    have h8 := hζi u hu
    rw [h6] at h8
    have h9 : e.inv u (pt (cis (e.w u))) = pt (e.η u) := (htip u).2
    exact hne u hu (pt_injective (h8.symm.trans h9))
  choose! g hgc hgg using hang
  haveI := neBot_halfDisk_one hx0
  have hsI : s ∈ Icc s t := left_mem_Icc.2 hst.le
  have htI : t ∈ Icc s t := right_mem_Icc.2 hst.le
  have hOld : e.oldPoint s t (g s + e.U s) (g t + e.U t) := by
    refine physical_old_anchor he hst hgg (L := 𝓝[halfDisk 1] (x0 : ℂ))
      (f := fun w => f w - z0) (fun u hu => ?_) (fun u hu => ?_)
    · filter_upwards [self_mem_nhdsWithin] with w hw using hext u hu.2 w hw
    · rw [hgc u hu]; exact hζt u hu
  refine ⟨g, hgg, fun u hu => ?_, hOld⟩
  rw [hgc u hu]; exact ⟨hζi u hu, hζt u hu⟩

theorem abs_harmonic_le (a : CircleWord) (q C : ℝ) :
    ∃ M : ℝ, ∀ z : ℂ, |a.harmonic q C z| ≤ M := by
  refine ⟨|C - (a.w + (∑ i, a.ρ i * a.v i) / 2) / Real.sqrt q| + |2 / Real.sqrt q| * π
    + ∑ i, |a.ρ i / Real.sqrt q| * π, fun z => ?_⟩
  unfold CircleWord.harmonic
  have h1 : ∀ (c : ℝ) (y : ℂ), |c * y.arg| ≤ |c| * π := fun c y => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_arg_le_pi y) (abs_nonneg _)
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add le_rfl (h1 _ _))) ?_)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h1 _ _)

/-- Between two chart times the mean at an old point of a flat side stays
bounded, whatever the force point does. -/
theorem mean_step_bounded (p : Seed) (he : e.generated) {s t : ℝ} (hst : s < t)
    {f : ℂ → ℂ} {z0 : ℂ} (hfd : DifferentiableOn ℂ f (halfDisk 1))
    (hfm : ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior t)
    {x0 δ : ℝ} (hδ : 0 < δ) (hsub : ball (x0 : ℂ) δ ∩ IGBlueprint.H ⊆ halfDisk 1)
    (hI : Ioo (x0 - δ) (x0 + δ) ⊆ Ioo (-1 : ℝ) 1) {τ : ℝ → ℝ} (hτ : ∀ x ∈ Ioo (x0 - δ) (x0 + δ), τ x ≤ s)
    (hlim : ∀ x ∈ Ioo (x0 - δ) (x0 + δ),
      Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (e.η (τ x))))
    (hne : ∀ u ∈ Icc s t, e.η (τ x0) ≠ e.η u) :
    ∃ M : ℝ, ∀ᶠ w in 𝓝[halfDisk 1] (x0 : ℂ),
      |e.mean p t (f w - z0) - e.mean p s (f w - z0)| ≤ M := by
  have htip : ∀ u, e.atTip u := fun u => ((he u).2.2.2 u le_rfl).2.1
  have hx0 : x0 ∈ Ioo (-1 : ℝ) 1 := hI ⟨by linarith, by linarith⟩
  have hext : ∀ u ≤ t, ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior u := fun u hu w hw =>
    N21_2.plane_exterior_antitone e hu (hfm w hw)
  obtain ⟨g, -, hg, hOld⟩ := old_coord he hst hfd hfm hδ hsub hI hτ hlim hne
  obtain ⟨hQ, hL, -⟩ := old_point_log_limits he hst hOld
  have htI : t ∈ Icc s t := right_mem_Icc.2 hst.le
  have h1 : Tendsto (fun w => e.jCoord t (f w - z0)) (𝓝[halfDisk 1] (x0 : ℂ))
      (𝓝[D] (cis (g t + e.U t - e.U t))) := by
    rw [add_sub_cancel_right]; exact (hg t htI).2
  have bdd : ∀ {F : ℂ → ℝ} {c : ℝ}, Tendsto F (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 c) →
      ∃ M : ℝ, ∀ᶠ w in 𝓝[halfDisk 1] (x0 : ℂ), |F w| ≤ M := fun {F c} hF =>
    ⟨|c| + 1, (hF.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun w hw => hw.le⟩
  have hQ' := hQ.comp h1
  have hL' := hL.comp h1
  obtain ⟨M1, hM1⟩ := bdd (((Complex.continuous_im.tendsto _).comp hQ').const_mul p.a)
  obtain ⟨M2, hM2⟩ := bdd (hL'.const_mul p.σ)
  obtain ⟨M3, hM3⟩ := bdd (((Complex.continuous_re.tendsto _).comp hQ').const_mul p.b)
  obtain ⟨Mt, hMt⟩ := abs_harmonic_le (e.lifted p.ρ t) p.q p.C
  obtain ⟨Ms, hMs⟩ := abs_harmonic_le (e.lifted p.ρ s) p.q p.C
  refine ⟨Mt + Ms + M1 + M2 + M3, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hM1, hM2, hM3] with w hw h1w h2w h3w
  have hzt := hfm w hw
  have hzs := hext s hst.le w hw
  have h2 := (exterior_anchor_sew he hst hzt).1
  have hD : e.jCoord t (f w - z0) ∈ D := by
    have h4 := jCoord_mem (e := e) (htip t).1 hzt
    exact h4.1
  have hTs : s + ((t - s).toNNReal : ℝ) = t := by
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hst.le)]; ring
  obtain ⟨hq, hl⟩ := extLogs_step he s (t - s).toNNReal (e.jCoord t (f w - z0)) hD
  rw [hTs, ← h2] at hq hl
  rw [mean_eq_meanDisc (htip t).1 hzt, mean_eq_meanDisc (htip s).1 hzs]
  unfold meanDisc
  rw [hq, hl]
  set z' := e.jCoord t (f w - z0) with hz'
  have hT' : ((t - s).toNNReal : ℝ) = t - s := Real.coe_toNNReal _ (sub_nonneg.2 hst.le)
  simp only [Function.comp_apply, ← hz'] at h1w h2w h3w
  simp only [Complex.sub_im, Complex.sub_re, Complex.ofReal_im, Complex.ofReal_re, hT']
  rw [hT'] at h1w h3w
  have ht1 := abs_le.1 (hMt z')
  have hs1 := abs_le.1 (hMs (e.jCoord s (f w - z0)))
  have a1 := abs_le.1 h1w
  have a2 := abs_le.1 h2w
  have a3 := abs_le.1 h3w
  rw [abs_le]
  constructor <;> nlinarith [ht1.1, ht1.2, hs1.1, hs1.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- **The mean does not change on an old arc.** -/
theorem mean_persist {p : Seed} (hp : p.good) (he : e.generated) {s t : ℝ} (hst : s < t)
    (hco : e.coherentTo t) {f : ℂ → ℂ} {z0 : ℂ} (hfd : DifferentiableOn ℂ f (halfDisk 1))
    (hfm : ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior t)
    {x0 δ : ℝ} (hδ : 0 < δ) (hsub : ball (x0 : ℂ) δ ∩ IGBlueprint.H ⊆ halfDisk 1)
    (hI : Ioo (x0 - δ) (x0 + δ) ⊆ Ioo (-1 : ℝ) 1) {τ : ℝ → ℝ} (hτ : ∀ x ∈ Ioo (x0 - δ) (x0 + δ), τ x ≤ s)
    (hlim : ∀ x ∈ Ioo (x0 - δ) (x0 + δ),
      Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (e.η (τ x))))
    (hne : ∀ u ∈ Icc s t, e.η (τ x0) ≠ e.η u)
    (hforce_s : e.inv s (cpt (-(e.V s))) ≠ pt (e.η (τ x0)))
    (hforce_t : e.inv t (cpt (-(e.V t))) ≠ pt (e.η (τ x0))) :
    Tendsto (fun w => e.mean p t (f w - z0) - e.mean p s (f w - z0))
      (𝓝[halfDisk 1] (x0 : ℂ)) (𝓝 0) := by
  have htip : ∀ u, e.atTip u := fun u => ((he u).2.2.2 u le_rfl).2.1
  have hx0 : x0 ∈ Ioo (-1 : ℝ) 1 := hI ⟨by linarith, by linarith⟩
  have hext : ∀ u ≤ t, ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior u := fun u hu w hw =>
    N21_2.plane_exterior_antitone e hu (hfm w hw)
  obtain ⟨g, hgg, hg, hOld⟩ := old_coord he hst hfd hfm hδ hsub hI hτ hlim hne
  haveI := neBot_halfDisk_one hx0
  have hsI : s ∈ Icc s t := left_mem_Icc.2 hst.le
  have htI : t ∈ Icc s t := right_mem_Icc.2 hst.le
  have hζi : ∀ u (hu : u ∈ Icc s t), e.inv u (pt (cis (g u))) = pt (e.η (τ x0)) :=
    fun u hu => (hg u hu).1
  have hmark : ∀ u (hu : u ∈ Icc s t), e.inv u (cpt (-(e.V u))) ≠ pt (e.η (τ x0)) →
      cis (g u) ≠ cis (-(e.U u)) ∧ cis (g u) ≠ cis (-(e.V u)) := by
    intro u hu hf
    have hg := hgg u hu
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : cis (g u + e.U u) = 1 := by
        have : cis (g u + e.U u) = cis (g u) * cis (e.U u) := by
          unfold cis; push_cast; rw [add_mul, Complex.exp_add]
        rw [this, h]; unfold cis; rw [← Complex.exp_add]; simp
      unfold cis at h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
      have h2 : g u + e.U u = (n : ℝ) * (2 * π) := by
        have := congrArg Complex.im hn
        simpa using this
      unfold fullTurn at hg
      rw [h2] at hg
      have h3 : (0 : ℝ) < n := by nlinarith [hg.1, Real.pi_pos]
      have h4 : (n : ℝ) < 1 := by nlinarith [hg.2, Real.pi_pos]
      have h5 : (0 : ℤ) < n := by exact_mod_cast h3
      have h6 : n < 1 := by exact_mod_cast h4
      omega
    · apply hf
      change e.inv u (pt (cis (-(e.V u)))) = _
      rw [← h]; exact hζi u hu
  have hcut : ∀ u (hu : u ∈ Icc s t), e.inv u (cpt (-(e.V u))) ≠ pt (e.η (τ x0)) →
      g u + e.U u ≠ e.cut u := by
    intro u hu hf h
    refine (hmark u hu hf).2 ?_
    have h1 : g u = -(e.V u) + ((1 : ℤ) : ℝ) * fullTurn := by
      unfold PlaneRay.cut at h
      unfold PlaneRay.V
      push_cast; linarith
    rw [h1, N26_1.cis_add_int_fullTurn]
  have hper := old_bank_mean_persistence hp he hst hco hOld (hcut s hsI hforce_s)
    (hcut t htI hforce_t)
    (by rw [add_sub_cancel_right]; exact hmark s hsI hforce_s)
    (by rw [add_sub_cancel_right]; exact hmark t htI hforce_t)
  have h1 : Tendsto (fun w => e.jCoord t (f w - z0)) (𝓝[halfDisk 1] (x0 : ℂ))
      (𝓝[D] (cis (g t + e.U t - e.U t))) := by
    rw [add_sub_cancel_right]; exact (hg t htI).2
  refine (hper.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hzt := hfm w hw
  have hzs := hext s hst.le w hw
  have h2 := (exterior_anchor_sew he hst hzt).1
  rw [Function.comp_apply, mean_eq_meanDisc (htip t).1 hzt,
    mean_eq_meanDisc (htip s).1 hzs, h2]

end IGBlueprint.Lib.N27_5
